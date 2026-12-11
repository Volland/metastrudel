import Metastrudel.Datalog.Route
import Metastrudel.PresentProof
import Elpi.Host.Ast

/-!
# The lean-elpi encoding of a rule base

Design D7 of `add-reasoning` ([[tg.md/adr/0079-lean-elpi-program-encoding]]):
`toRunnable` compiles the clauses of a rule base that do not run on Datalog
to lean-elpi's public clause AST (`Elpi.Host.Ast`, the only lean-elpi module
imported here). Every rule-defined predicate takes the current scope as an
extra first argument and every Call passes it; `M |- G` compiles G with M in
that argument and never uses `=>`; a Match becomes the host predicate
`metastrudel.scan` with the scope as its `member_of`; a Call routed to
`datalog`, and every Call of `of`, becomes `metastrudel.call` with its scope;
`<` and `=<` become `metastrudel.lt` and `metastrudel.le`; `=` stays
unification and `!=` its negation.

Values reach lean-elpi in normal form through `termOfValue`, the codec's
canonical printed form (`Query.valueTerm`) of the normalised Value, and come
back through `valueOfTerm`.

A spec module: every function is total.
-/
namespace Metastrudel.Elpi

open Metastrudel.Query (ATerm AGoal refTerm idHex)

/-! ## Values -/

/-- The normal form of a Value: a Dec without trailing zeros. -/
def normValue : Value → Value
  | .dec m s => Value.mkDec m s
  | v => v

/-- A Value as a lean-elpi term, in normal form: Int and Str literals, the
other Primitives tagged ([[constraints#Constraints#lean-elpi literal set]]). -/
-- @tg: implements:: [[openspec:reasoning#Values reach lean-elpi in normal form]]
def termOfValue (v : Value) : ATerm := Query.valueTerm (normValue v)

/-- The tags of `metastrudel.<tag> payload`. -/
def valueTags : List String := ["int", "bool", "dec", "bytes", "iri", "time", "duration"]

/-- A lean-elpi term back as a Value, if it spells one. -/
def valueOfTerm : ATerm → Option Value
  | .int i => some (.int i)
  | .str s => some (Query.strV s)
  | .app (.const f) [p] => (valueTags.find? fun t => f == "metastrudel." ++ t).bind fun t => Query.taggedValue t p
  | _ => none

theorem valueOfTerm_app (f : String) (p : ATerm) :
    valueOfTerm (.app (.const f) [p]) =
      (valueTags.find? fun t => f == "metastrudel." ++ t).bind fun t => Query.taggedValue t p := by
  simp [valueOfTerm]

/-- Values survive the trip to lean-elpi terms and back, in normal form. -/
-- @tg: verifies:: [[openspec:reasoning#Values reach lean-elpi in normal form]] {level: proof}
theorem valueOfTerm_termOfValue (v : Value) (h : v.inBounds = true) : valueOfTerm (termOfValue v) = some v := by
  cases v with
  | int i =>
    by_cases h0 : 0 ≤ i
    · simp [termOfValue, normValue, Query.valueTerm, h0, valueOfTerm]
    · simp only [termOfValue, normValue, Query.valueTerm, h0, ite_false]
      rw [valueOfTerm_app]
      simp [valueTags, Query.taggedValue]
      exact Query.PresentProof.parseIntText_toString i
  | bool b => cases b <;> rfl
  | dec m s =>
    have hm := Query.PresentProof.mkDec_ok (m := m) (s := s) (by simpa [Value.inBounds] using h)
    simp only [termOfValue, normValue, hm, Query.valueTerm]
    rw [valueOfTerm_app]
    simp [valueTags, Query.taggedValue, Query.PresentProof.parseDecText_decText, hm]
  | str b =>
    simp only [Value.inBounds, Bool.and_eq_true] at h
    simp [termOfValue, normValue, Query.valueTerm, valueOfTerm, Query.strV]
    exact Query.PresentProof.utf8Text_bytes h.2
  | bytes b =>
    simp only [termOfValue, normValue, Query.valueTerm]
    rw [valueOfTerm_app]
    simp [valueTags, Query.taggedValue, Query.PresentProof.parseHexBytes_bytesHex]
  | iri b =>
    simp only [Value.inBounds, Bool.and_eq_true] at h
    simp only [termOfValue, normValue, Query.valueTerm]
    rw [valueOfTerm_app]
    simp [valueTags, Query.taggedValue, Value.iriOf]
    exact Query.PresentProof.utf8Text_bytes h.1.2
  | time t =>
    simp only [termOfValue, normValue, Query.valueTerm]
    rw [valueOfTerm_app]
    by_cases h0 : 0 ≤ t
    · simp [valueTags, Query.taggedValue, h0]
    · simp [valueTags, Query.taggedValue, h0]
      exact Query.PresentProof.parseIntText_toString t
  | duration t =>
    simp only [termOfValue, normValue, Query.valueTerm]
    rw [valueOfTerm_app]
    by_cases h0 : 0 ≤ t
    · simp [valueTags, Query.taggedValue, h0]
    · simp [valueTags, Query.taggedValue, h0]
      exact Query.PresentProof.parseIntText_toString t

/-! ## Rule bases -/

/-- The lean-elpi name of a rule-defined predicate. -/
def predName (p : Id) : String := "p" ++ idHex p

def varName (i : Nat) : String := "X" ++ toString i

/-- The scope argument of a compiled clause. -/
def scopeVar : ATerm := .var "S"

/-- The scope All as a lean-elpi term. -/
def allTerm : ATerm := .const "metastrudel.all"

def scopeTerm : Scope → ATerm
  | .ctx m => refTerm m
  | .all => allTerm

def listTerm : List ATerm → ATerm
  | [] => .const "[]"
  | t :: ts => .app (.const "::") [t, listTerm ts]

/-- The spelling of an arithmetic function symbol or `is`. -/
def arithName (f : Id) : Option String :=
  [(32909, "is"), (32910, "+"), (32911, "-"), (32912, "*"), (32913, "div"), (32914, "mod")].lookup f

mutual
/-- A term in the current scope `cur`: `q.here` is `cur`. -/
def cTerm (cur : ATerm) : Query.Term → ATerm
  | .var i => .var (varName i)
  | .const x => if x = Eval.Builtin.here then cur else refTerm x
  | .val v => termOfValue v
  | .app f args => .app (match arithName f with | some n => .const n | none => refTerm f) (cTerms cur args)
  | .lam b t => .lam (varName b) (cTerm cur t)
def cTerms (cur : ATerm) : List Query.Term → List ATerm
  | [] => []
  | t :: ts => cTerm cur t :: cTerms cur ts
end

def cSlot (cur : ATerm) : Option Query.Slot → ATerm
  | none => .var "_"
  | some (.var i) => .var (varName i)
  | some (.const x) => if x = Eval.Builtin.here then cur else refTerm x
  | some (.val v) => termOfValue v

/-- A Match: `metastrudel.scan (metastrudel.pat Scope Shape Isa) (metastrudel.el Id Home Type Subject Object)`,
the scope as `member_of`; a closure type slot goes in `Isa`. -/
def cMatch (cur : ATerm) (m : Query.MatchPat) : AGoal :=
  let shape : ATerm := match m.shape with
    | some .atom => .const "metastrudel.atom"
    | some .link => .const "metastrudel.link"
    | none => .var "_"
  let isa : ATerm := if m.withSubtypes then .app (.const "metastrudel.isa") [cSlot cur m.ty]
    else .const "metastrudel.exact"
  .builtin "metastrudel.scan"
    [.app (.const "metastrudel.pat") [cur, shape, isa],
     .app (.const "metastrudel.el")
       [cSlot cur m.id, cSlot cur m.home, (if m.withSubtypes then .var "_" else cSlot cur m.ty),
        cSlot cur m.subject, cSlot cur m.object]]

/-- A Call: comparisons, cut and `fail` as lean-elpi spells them; `of` and
the predicates that run on Datalog through `metastrudel.call`; any other
predicate with the scope as its first argument. -/
def cCall (datalog : Id → Bool) (cur : ATerm) (p : Id) (args : List ATerm) : AGoal :=
  let two (k : ATerm → ATerm → AGoal) : AGoal := match args with
    | [a, b] => k a b
    | _ => .fail
  if p = Eval.Builtin.eq then two fun a b => .builtin "=" [a, b]
  else if p = Eval.Builtin.ne then two fun a b => .not (.builtin "=" [a, b])
  else if p = Eval.Builtin.lt then two fun a b => .builtin "metastrudel.lt" [a, b]
  else if p = Eval.Builtin.le then two fun a b => .builtin "metastrudel.le" [a, b]
  else if p = Eval.Builtin.gt then two fun a b => .builtin "metastrudel.lt" [b, a]
  else if p = Eval.Builtin.ge then two fun a b => .builtin "metastrudel.le" [b, a]
  else if p = Eval.Builtin.cut && args.isEmpty then .cut
  else if p = Eval.Builtin.fail && args.isEmpty then .fail
  else if p = 32909 then .builtin "is" args
  else if p = Eval.Builtin.of then match args with
    | sc :: rest => .builtin "metastrudel.call" [refTerm p, sc, listTerm rest]
    | [] => .fail
  else if datalog p then .builtin "metastrudel.call" [refTerm p, cur, listTerm args]
  else .call (predName p) (cur :: args)

mutual
/-- A goal in the current scope `cur`. -/
def cGoal (datalog : Id → Bool) (cur : ATerm) : Query.Goal → AGoal
  | .match_ m => cMatch cur m
  | .call p args => cCall datalog cur p (cTerms cur args)
  | .or l r => .disj (cGoals datalog cur l) (cGoals datalog cur r)
  | .not b => .not (cGoals datalog cur b)
  | .pi x b => .pi (varName x) (cGoals datalog cur b)
  | .sigma x b => .sigma (varName x) (cGoals datalog cur b)
  | .hyp as b => .impl (cHyps datalog cur as) (cGoals datalog cur b)
  | .within s b => cGoals datalog (cSlot cur (some s)) b
def cGoalList (datalog : Id → Bool) (cur : ATerm) : List Query.Goal → List AGoal
  | [] => []
  | g :: gs => cGoal datalog cur g :: cGoalList datalog cur gs
/-- A conjunction as one goal. -/
def cGoals (datalog : Id → Bool) (cur : ATerm) : List Query.Goal → AGoal
  | [] => .true
  | [g] => cGoal datalog cur g
  | g :: g' :: gs => .conj (cGoalList datalog cur (g :: g' :: gs))
/-- Assumed clauses hold in the scope of the `=>` goal. -/
def cHyps (datalog : Id → Bool) (cur : ATerm) : List Query.Clause → List Elpi.Host.Ast.Hyp
  | [] => []
  | .mk p args body :: cs =>
    .mk (.app (.const (predName p)) (cur :: cTerms cur args)) (cGoals datalog cur body) :: cHyps datalog cur cs
end

/-- One clause: the scope variable `S` first, the body compiled in it. -/
def cClause (datalog : Id → Bool) (c : Query.Clause) : Elpi.Host.Ast.Clause :=
  { pred := predName c.pred,
    head := .app (.const (predName c.pred)) (scopeVar :: cTerms scopeVar c.args),
    body := cGoals datalog scopeVar c.body,
    pos := {} }

/-- The clauses of the predicates `datalog` rejects, compiled. -/
def toRunnableWith (datalog : Id → Bool) (rb : Datalog.RuleBase) : Elpi.Host.Ast.Program :=
  { clauses := ((rb.clauses.filter fun rc => !datalog rc.clause.pred).map fun rc => cClause datalog rc.clause).toArray }

/-- The lean-elpi program of a rule base: the clauses of its `lean-elpi` SCCs;
the `datalog` ones are reached through `metastrudel.call`. -/
-- @tg: implements:: [[openspec:reasoning#lean-elpi program encoding]]
-- @tg: implements:: [[openspec:reasoning#Host predicates in the lean-elpi encoding]]
def toRunnable (rb : Datalog.RuleBase) : Elpi.Host.Ast.Program :=
  let r := Datalog.route rb
  toRunnableWith (fun p => r.any fun (c, k) => c.contains p && k == .datalog) rb

end Metastrudel.Elpi
