import Metastrudel.Datalog.Semantics
import Metastrudel.Codec

/-!
# Rule bases, routing and the External-under-negation check

Design D3 and D4 of `add-reasoning`. `ruleBase` collects the clauses of every
`q:Pred` a goal reaches through Calls, each from its predicate's home and only
through the codec's `clausesOf` ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]],
[[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]). The head of every
stored clause of a home is read first (the codec's `clauseHeads`): a clause
whose head Calls `of` or a predicate that is not the one being collected is
never decoded, so only a clause of a collected predicate (or one whose head
does not read) can fail; the first `CodecError` ends it. `route` gives every SCC of the rule base's dependency graph one of
two engines, and `notes` the router's findings. `extUnderNeg` finds a `not`
that reaches an `of` whose type has an External refinement in the view
([[tg.md/adr/0071-of-is-fail-closed-after-m6]]).
-/
namespace Metastrudel.Datalog

/-! ## Rule bases (design D3) -/

/-- A decoded clause with the home `clausesOf` read it from. -/
structure RClause where
  home : Id
  clause : Query.Clause
  deriving DecidableEq, Inhabited

/-- A stored clause the rule base leaves out without decoding it, named by its
`q:Clause` id: its home and the predicate its head Calls. -/
structure Skipped where
  home : Id
  pred : Id
  clause : Id
  deriving DecidableEq, Inhabited

/-- The root goal (a decoded clause), the clauses of every predicate it
reaches, and what the router reports about clauses it did not collect. -/
structure RuleBase where
  goal : Query.Clause
  clauses : List RClause
  /-- Clauses whose head Calls a collected predicate but that are homed elsewhere. -/
  foreign : List Skipped := []
  /-- Clauses whose head Calls `of`, in a home the rule base reads. -/
  typing : List Skipped := []
  deriving Inhabited

/-- `p` is a rule-defined predicate in `V`: a `q:Pred` atom. -/
def isRulePred (V : List Element) (p : Id) : Bool := PS.typeOf V p == some Q.Pred

mutual
/-- The predicates a goal Calls, assumed clauses' bodies included. -/
def goalCalls : Query.Goal → List Id
  | .match_ _ => []
  | .call p _ => [p]
  | .or l r => goalsCalls l ++ goalsCalls r
  | .not b | .pi _ b | .sigma _ b | .within _ b => goalsCalls b
  | .hyp as b => clausesCalls as ++ goalsCalls b
def goalsCalls : List Query.Goal → List Id
  | [] => []
  | g :: gs => goalCalls g ++ goalsCalls gs
def clausesCalls : List Query.Clause → List Id
  | [] => []
  | .mk _ _ b :: cs => goalsCalls b ++ clausesCalls cs
end

def clauseCalls (c : Query.Clause) : List Id := goalsCalls c.body

/-- The clauses of `p` in its home `h`, read by `clausesOf` after the head of
every stored clause of `h` is read (`clauseHeads`): a clause whose head Calls
anything but `p` (`of`, a predicate of another home, another predicate of `h`)
is taken out of the Elements first, so it is never decoded and cannot fail.
A clause whose head does not read stays in, and its decode error ends the
collection. -/
def clausesOfPred (V : List Element) (h p : Id) : Except Query.CodecError (List Query.Clause) :=
  let others := ((Query.clauseHeads blake3 h V).filter (·.2 != p)).map (·.1)
  Query.clausesOf blake3 h p (V.filter fun e => !others.contains e.id)

/-- A predicate a rule base collects: a stored `q:Pred`, or, for a
predicate that is none, one that heads a supplied clause (never `of`). -/
def isRulePredWith (V : List Element) (sup : List RClause) (p : Id) : Bool :=
  p != Eval.Builtin.of && (isRulePred V p || sup.any (·.clause.pred == p))

/-- The home of a collected predicate: a stored `q:Pred`'s home, else the
home of its first supplied clause. -/
def predHome (V : List Element) (sup : List RClause) (p : Id) : Option Id :=
  if isRulePred V p then (PS.find V p).map (·.home)
  else (sup.find? (·.clause.pred == p)).map (·.home)

/-- The clauses of `todo`, each read by `clausesOfPred` from its predicate's
home when it is stored, then its supplied clauses homed with it, in order. -/
def collectRound (V : List Element) (sup : List RClause) (todo : List Id) :
    Except Query.CodecError (List RClause) :=
  todo.foldlM (fun acc p => match predHome V sup p with
    | some h => do
      let cs ← if isRulePred V p then clausesOfPred V h p else pure []
      let ss := sup.filter fun rc => rc.clause.pred == p && rc.home == h
      pure (acc ++ cs.map (⟨h, ·⟩) ++ ss)
    | none => pure acc) []

/-- Rounds of `collectRound` over the predicates not yet read. -/
def collect (V : List Element) (sup : List RClause) : Nat → List Id → List Id → List RClause →
    Except Query.CodecError (List RClause × List Id)
  | 0, _, done, acc => .ok (acc, done)
  | n + 1, todo, done, acc =>
    let todo := (todo.filter fun p => isRulePredWith V sup p && !done.contains p).eraseDups
    if todo.isEmpty then .ok (acc, done) else do
      let cs ← collectRound V sup todo
      collect V sup n (cs.flatMap (clauseCalls ·.clause)) (done ++ todo) (acc ++ cs)

/-- The homes holding a `q:Clause` in `V`. -/
def clauseHomes (V : List Element) : List Id :=
  ((V.filter (·.type == Q.Clause)).map (·.home)).eraseDups

/-- A supplied clause has no stored id: its notes name `Id 0`. -/
def supplied : Id := 0

/-- The rule base of `goal` over the present set `V` together with `sup`,
decoded clauses that are in no view (ADR 0089). The foreign and typing
clauses are found by their heads alone (`clauseHeads`) and never decoded;
the supplied ones among them are named `supplied`. -/
-- @tg: implements:: [[openspec:reasoning#Solves over supplied clauses]]
def ruleBaseVWith (V : List Element) (sup : List RClause) (goal : Query.Clause) :
    Except Query.CodecError RuleBase := do
  let fuel := (V.filter fun e => e.type == Q.Pred).length + sup.length + 1
  let (cs, preds) ← collect V sup fuel (clauseCalls goal) [] []
  let homeOf := predHome V sup
  let heads (h : Id) := Query.clauseHeads blake3 h V
  let foreign := preds.flatMap fun p => (clauseHomes V).flatMap fun h' =>
    if homeOf p == some h' then [] else
      ((heads h').filter (·.2 == p)).map fun (x, _) => ⟨h', p, x⟩
  let foreignSup := preds.flatMap fun p =>
    (sup.filter fun rc => rc.clause.pred == p && homeOf p != some rc.home).map fun rc => ⟨rc.home, p, supplied⟩
  let predHomes := (preds.filterMap homeOf).eraseDups
  let typing := predHomes.flatMap fun h =>
    ((heads h).filter (·.2 == Eval.Builtin.of)).map fun (x, _) => ⟨h, Eval.Builtin.of, x⟩
  let typingSup := (sup.filter fun rc => rc.clause.pred == Eval.Builtin.of && predHomes.contains rc.home).map
    fun rc => ⟨rc.home, Eval.Builtin.of, supplied⟩
  pure { goal, clauses := cs, foreign := foreign ++ foreignSup, typing := typing ++ typingSup }

/-- The rule base of `goal` over the present set `V`: `ruleBaseVWith` with no
supplied clauses. -/
def ruleBaseV (V : List Element) (goal : Query.Clause) : Except Query.CodecError RuleBase :=
  ruleBaseVWith V [] goal

/-- The rule base of `goal` in the view `a` of `g`: rules and facts are read
from one view. The codec reads the view as a query does (`Eval.View`, every
visible version live), so a view as of the past reads the clauses visible
then. -/
-- @tg: implements:: [[openspec:reasoning#Predicate definitions are homed with their predicate]]
-- @tg: implements:: [[openspec:reasoning#Hypothetical clauses are not rules]]
-- @tg: implements:: [[openspec:reasoning#Undecodable clauses fail the solve]]
-- @tg: implements:: [[openspec:reasoning#Typing clauses do not extend the typing predicate]]
def ruleBase (g : Graph) (a : AsOf) (goal : Query.Clause) : Except Query.CodecError RuleBase :=
  ruleBaseV (Eval.View g a) goal

/-- The clauses of the rule base that lower, for the Datalog semantics. -/
def RuleBase.program (rb : RuleBase) : List DClause :=
  rb.clauses.filterMap fun rc => (lower rc.home rc.clause).toOption

/-- A monadic left fold in `Except` preserves an invariant that each step preserves. -/
theorem foldlM_inv {α β ε : Type} (f : β → α → Except ε β) (I : β → Prop)
    (hf : ∀ b a b', I b → f b a = .ok b' → I b') :
    ∀ (l : List α) (b b' : β), I b → l.foldlM f b = .ok b' → I b' := by
  intro l
  induction l with
  | nil =>
    intro b b' hb h
    have h' : (Except.ok b : Except ε β) = Except.ok b' := h
    cases h'
    exact hb
  | cons a rest ih =>
    intro b b' hb h
    simp only [List.foldlM] at h
    cases hfa : f b a with
    | error e => simp [hfa, bind, Except.bind] at h
    | ok b1 =>
      simp only [hfa, bind, Except.bind] at h
      exact ih b1 b' (hf b a b1 hb hfa) h

/-- The property of an `RClause` the home theorem states. -/
def HomedWith (V : List Element) (c : RClause) : Prop :=
  (PS.find V c.clause.pred).map (·.home) = some c.home

/-- What a rule-base clause satisfies when read by `clausesOfPred` from a stored
predicate, whatever the property. -/
def StepGood (V : List Element) (Good : RClause → Prop) : Prop :=
  ∀ (p hm : Id) (cs : List Query.Clause) (c0 : Query.Clause),
    predHome V [] p = some hm → isRulePred V p = true → clausesOfPred V hm p = .ok cs →
    c0 ∈ cs → Good ⟨hm, c0⟩

/-- Every clause `collectRound` reads over no supplied clauses satisfies `Good`. -/
theorem collectRound_good (V : List Element) (Good : RClause → Prop) (hG : StepGood V Good)
    (todo : List Id) (rs : List RClause)
    (h : collectRound V [] todo = .ok rs) : ∀ c ∈ rs, Good c := by
  unfold collectRound at h
  refine foldlM_inv _ (fun acc => ∀ c ∈ acc, Good c) ?_ todo [] rs (by simp) h
  intro acc p acc' hacc hstep c hc
  cases hp : predHome V [] p with
  | none =>
    simp only [hp] at hstep
    cases hstep
    exact hacc c hc
  | some hm =>
    simp only [hp] at hstep
    by_cases hrp : isRulePred V p = true
    · simp only [hrp, ite_true] at hstep
      cases hco : clausesOfPred V hm p with
      | error e => simp [hco, bind, Except.bind] at hstep
      | ok cs =>
        simp only [hco, bind, Except.bind, pure, Except.pure, List.filter_nil] at hstep
        cases hstep
        rcases List.mem_append.mp hc with hc | hc
        · rcases List.mem_append.mp hc with hc | hc
          · exact hacc c hc
          · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
            exact hG p hm cs c0 hp hrp hco hc0
        · simp at hc
    · simp only [hrp, Bool.false_eq_true, if_false] at hstep
      simp only [Bool.not_eq_true] at hrp
      simp only [hrp, Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure,
        List.filter_nil, List.append_nil, List.map_nil] at hstep
      cases hstep
      exact hacc c hc

theorem collect_good (V : List Element) (Good : RClause → Prop) (hG : StepGood V Good) (n : Nat) :
    ∀ (todo done : List Id) (acc acc' : List RClause) (done' : List Id),
      (∀ c ∈ acc, Good c) → collect V [] n todo done acc = .ok (acc', done') →
      ∀ c ∈ acc', Good c := by
  induction n with
  | zero =>
    intro todo done acc acc' done' hacc hc
    simp only [collect, Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, _⟩ := hc; exact hacc
  | succ n ih =>
    intro todo done acc acc' done' hacc hc
    simp only [collect] at hc
    split at hc
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, _⟩ := hc; exact hacc
    · simp only [bind, Except.bind] at hc
      split at hc
      · cases hc
      · next cs hr =>
        refine ih _ _ _ _ _ ?_ hc
        intro c hc'
        rcases List.mem_append.mp hc' with hc' | hc'
        · exact hacc c hc'
        · exact collectRound_good V Good hG _ cs hr c hc'

/-- Every clause of a rule base (over no supplied clauses) satisfies `Good`,
when each clause `clausesOfPred` reads does. -/
theorem ruleBase_good (g : Graph) (a : AsOf) (goal : Query.Clause) (R : RuleBase) (c : RClause)
    (Good : RClause → Prop) (hG : StepGood (Eval.View g a) Good) :
    ruleBase g a goal = .ok R → c ∈ R.clauses → Good c := by
  intro hr hc
  unfold ruleBase ruleBaseV ruleBaseVWith at hr
  simp only [bind, Except.bind, pure, Except.pure] at hr
  split at hr
  · cases hr
  · next r hcol =>
    obtain ⟨cs, preds⟩ := r
    cases hr
    exact collect_good _ Good hG _ _ _ _ _ _ (by simp) hcol c hc

-- @tg: verifies:: [[openspec:reasoning#Predicate definitions are homed with their predicate]] {level: proof}
/-- Every clause in a rule base has its predicate's home. -/
theorem ruleBase_home (g : Graph) (a : AsOf) (goal : Query.Clause) (R : RuleBase) (c : RClause) :
    ruleBase g a goal = .ok R → c ∈ R.clauses →
      (PS.find (Eval.View g a) c.clause.pred).map (·.home) = some c.home := by
  refine ruleBase_good g a goal R c (HomedWith _) ?_
  intro p hm cs c0 hp hrp hco hc0
  have hpred : c0.pred = p := (Query.clausesOf_sound (H := blake3) (h := hm) hco hc0).1
  unfold HomedWith
  simp only [hpred]
  simpa [predHome, hrp] using hp

-- @tg: verifies:: [[openspec:reasoning#Hypothetical clauses are not rules]] {level: proof}
/-- No clause in a rule base is a `q:HypClause`: each is a live `q:Clause` of
its home, and it decodes to the clause in a sub-view of the view, the one
`clausesOfPred` reads (the view without the stored clauses of other predicates;
design.md states only the type `q:Clause`). From the codec's `clausesOf_sound`. -/
theorem ruleBase_noHyp (g : Graph) (a : AsOf) (goal : Query.Clause) (R : RuleBase) (c : RClause) :
    ruleBase g a goal = .ok R → c ∈ R.clauses →
      ∃ e ∈ Eval.View g a, e.live = true ∧ e.home = c.home ∧ e.type = Q.Clause ∧
        ∃ V' : List Element, (∀ x ∈ V', x ∈ Eval.View g a) ∧
          Query.decodeClause blake3 c.home e.id V' = .ok c.clause := by
  refine ruleBase_good g a goal R c (fun c => ∃ e ∈ Eval.View g a, e.live = true ∧ e.home = c.home ∧
    e.type = Q.Clause ∧ ∃ V' : List Element, (∀ x ∈ V', x ∈ Eval.View g a) ∧
      Query.decodeClause blake3 c.home e.id V' = .ok c.clause) ?_
  intro p hm cs c0 hp hrp hco hc0
  unfold clausesOfPred at hco
  obtain ⟨_, e, he, hl, hh, ht, hd⟩ := Query.clausesOf_sound (H := blake3) (h := hm) hco hc0
  have hsub : ∀ x ∈ (Eval.View g a).filter (fun e => !(((Query.clauseHeads blake3 hm (Eval.View g a)).filter
      (·.2 != p)).map (·.1)).contains e.id), x ∈ Eval.View g a := fun x hx => (List.mem_filter.mp hx).1
  exact ⟨e, hsub e he, hl, hh, ht, _, hsub, hd⟩

/-! ## The dependency graph of a rule base -/

/-- Builtins that are not predicates of the graph (`of` is: a leaf). -/
def nonPredBuiltin (p : Id) : Bool :=
  [Eval.Builtin.cut, Eval.Builtin.fail, Eval.Builtin.eq, Eval.Builtin.ne, Eval.Builtin.lt,
   Eval.Builtin.le, Eval.Builtin.gt, Eval.Builtin.ge].contains p || Eval.Builtin.arithmetic.contains p

mutual
/-- The predicates a goal Calls, with whether under a `not`, through every
goal form (the fragment's and the others'). -/
def goalDeps (neg : Bool) : Query.Goal → List (Id × Bool)
  | .match_ _ => []
  | .call p _ => if nonPredBuiltin p then [] else [(p, neg)]
  | .or l r => goalsDeps neg l ++ goalsDeps neg r
  | .not b => goalsDeps true b
  | .pi _ b | .sigma _ b | .within _ b => goalsDeps neg b
  | .hyp as b => clausesDeps neg as ++ goalsDeps neg b
def goalsDeps (neg : Bool) : List Query.Goal → List (Id × Bool)
  | [] => []
  | g :: gs => goalDeps neg g ++ goalsDeps neg gs
def clausesDeps (neg : Bool) : List Query.Clause → List (Id × Bool)
  | [] => []
  | .mk _ _ b :: cs => goalsDeps neg b ++ clausesDeps neg cs
end

/-- The dependency edges `(p, q, negative)` of the rule base's clauses. -/
def rbEdges (rb : RuleBase) : List (Id × Id × Bool) :=
  rb.clauses.flatMap fun rc => (goalsDeps false rc.clause.body).map fun (q, n) => (rc.clause.pred, q, n)

def rbNodes (rb : RuleBase) : List Id :=
  sortIds (rb.clauses.map (·.clause.pred) ++ (rbEdges rb).map (·.2.1))

/-- The SCCs of the rule base in dependency order (an SCC after every SCC it
depends on). -/
def rbSCCs (rb : RuleBase) : List (List Id) :=
  let E := rbEdges rb
  let N := rbNodes rb
  let tbl := N.map fun p => (p, reachable E (N.length + 1) p)
  let R := fun p => (tbl.lookup p).getD []
  (strataOf (sccs N R) E).flatten

/-! ## Routing (design D4) -/

/-- The two engines. -/
inductive Route
  | datalog
  | leanElpi
  deriving DecidableEq, Repr, Inhabited

def Route.name : Route → String
  | .datalog => "datalog"
  | .leanElpi => "lean-elpi"

/-- An SCC on its own may run on Datalog: every clause of it is in the
fragment and no negated edge stays inside it. -/
def sccLocalOk (rb : RuleBase) (E : List (Id × Id × Bool)) (comp : List Id) : Bool :=
  (rb.clauses.filter fun rc => comp.contains rc.clause.pred).all (fun rc => inFragment.check rc.home rc.clause) &&
  !E.any fun (a, b, n) => n && comp.contains a && comp.contains b

/-- Each SCC with its route, in dependency order: `datalog` exactly when the
SCC and every SCC it depends on are in the fragment and stratified. The route
reads the rule base alone. -/
-- @tg: implements:: [[openspec:reasoning#Static routing per SCC]]
-- @tg: implements:: [[openspec:reasoning#Exactly two engines]]
def route (rb : RuleBase) : List (List Id × Route) :=
  let E := rbEdges rb
  (rbSCCs rb).foldl (fun acc comp =>
    let below := E.filter fun (a, b, _) => comp.contains a && !comp.contains b
    let ok := sccLocalOk rb E comp &&
      below.all fun (_, b, _) => acc.any fun (c, r) => c.contains b && r == .datalog
    acc ++ [(comp, if ok then .datalog else .leanElpi)]) []

/-- A `datalog` SCC depends only on `datalog` SCCs. -/
theorem route_downward_closed (rb : RuleBase) (S S' : List Id) (p q : Id) (n : Bool) (r : Route) :
    (S, Route.datalog) ∈ route rb → p ∈ S → (p, q, n) ∈ rbEdges rb → q ∈ S' → (S', r) ∈ route rb →
      r = .datalog := sorry

/-! ## Router notes -/

/-- The closed list of router findings: never errors. -/
inductive Note
  /-- A clause outside the fragment, with the first reason in precedence. -/
  | fragment (home pred : Id) (reason : FragmentReason)
  /-- A variable used by a `not`, a comparison or a scope before it is bound. -/
  | flounderingRisk (home pred : Id) (vars : List Nat)
  /-- A negative cycle, in cycle order. -/
  | notStratified (cycle : List Id)
  /-- A clause of a collected predicate homed outside its predicate's home:
  its home, the predicate and the clause's `q:Clause` id. -/
  | foreignClause (home pred clause : Id)
  /-- A clause whose head Calls `of`, not collected: its home and `q:Clause` id. -/
  | typingClauseIgnored (home clause : Id)
  deriving DecidableEq

def Note.name : Note → String
  | .fragment _ _ r => r.name
  | .flounderingRisk .. => "floundering-risk"
  | .notStratified _ => "not-stratified"
  | .foreignClause .. => "foreign-clause"
  | .typingClauseIgnored .. => "typing-clause-ignored"

/-- The router's notes on a rule base. -/
-- @tg: implements:: [[openspec:reasoning#Router notes]]
def notes (rb : RuleBase) : List Note :=
  let E := rbEdges rb
  let N := rbNodes rb
  let fuel := N.length + 1
  let tbl := N.map fun p => (p, reachable E fuel p)
  let R := fun p => (tbl.lookup p).getD []
  (rb.clauses.flatMap fun rc => match reason rc.home rc.clause with
    | some r =>
      .fragment rc.home rc.clause.pred r ::
        match r, lower rc.home rc.clause with
        | .unsafeVariable, .ok d => [.flounderingRisk rc.home rc.clause.pred (unsafeVariables d)]
        | _, _ => []
    | none => []) ++
  (match E.find? (fun (a, b, n) => n && (a == b || (R b).contains a)) with
    | some (a, b, _) => [.notStratified (negCycle E fuel a b)]
    | none => []) ++
  rb.foreign.map (fun x => .foreignClause x.home x.pred x.clause) ++
  rb.typing.map (fun x => .typingClauseIgnored x.home x.clause)

/-! ## External refinements under negation (design D4, D13) -/

/-- `T` has, in `V`, an External refinement on itself or on a type it refines. -/
def hasExternalB (V : List Element) (T : Id) : Bool :=
  (Typing.reachRefines V T).any fun r => (Typing.preds V r).any fun
    | .external _ _ => true
    | _ => false

def HasExternal (V : List Element) (T : Id) : Prop :=
  ∃ r ∈ Typing.reachRefines V T, ∃ q m, Typing.Pred.external q m ∈ Typing.preds V r

/-- The type of a Call of `of`: a constant, or `none` (any type) for a variable. -/
def ofType : List Query.Term → Option (Option Id)
  | [_, _, .const t] => some (some t)
  | [_, _, .var _] => some none
  | _ => none

mutual
/-- The types of the Calls of `of` in a goal, and the other predicates it
Calls, each with whether under a `not`. -/
def goalOfs (neg : Bool) : Query.Goal → List (Option Id × Bool) × List (Id × Bool)
  | .match_ _ => ([], [])
  | .call p args =>
    if p = Eval.Builtin.of then ((ofType args).toList.map (·, neg), [])
    else if nonPredBuiltin p then ([], []) else ([], [(p, neg)])
  | .or l r => let x := goalsOfs neg l; let y := goalsOfs neg r; (x.1 ++ y.1, x.2 ++ y.2)
  | .not b => goalsOfs true b
  | .pi _ b | .sigma _ b | .within _ b => goalsOfs neg b
  | .hyp _ b => goalsOfs neg b
def goalsOfs (neg : Bool) : List Query.Goal → List (Option Id × Bool) × List (Id × Bool)
  | [] => ([], [])
  | g :: gs => let x := goalOfs neg g; let y := goalsOfs neg gs; (x.1 ++ y.1, x.2 ++ y.2)
end

/-- The predicates reached from `ps` through Calls, `ps` included. -/
def reachPreds (rb : RuleBase) (ps : List Id) : List Id :=
  let E := rbEdges rb
  let fuel := (rbNodes rb).length + 1
  (ps ++ ps.flatMap (reachable E fuel)).eraseDups

/-- The types of the Calls of `of` that a `not` reaches, directly or through
Calls, each with the predicate whose clause (or the goal) holds the `not`. -/
def negOfTypes (rb : RuleBase) : List (Id × Option Id) :=
  (RClause.mk 0 rb.goal :: rb.clauses).flatMap fun rc =>
    let (ofs, calls) := goalsOfs false rc.clause.body
    let direct := (ofs.filter (·.2)).map (·.1)
    let reached := reachPreds rb ((calls.filter (·.2)).map (·.1))
    let viaCalls := (rb.clauses.filter fun c => reached.contains c.clause.pred).flatMap fun c =>
      (goalsOfs false c.clause.body).1.map (·.1)
    (direct ++ viaCalls).map (rc.clause.pred, ·)

/-- The type an `of` type hits: a constant with an External refinement, or
for a variable the first such type of the view. -/
def typeHit (V : List Element) : Option Id → Option Id
  | some T => if hasExternalB V T then some T else none
  | none => (V.map (·.id)).find? (hasExternalB V)

/-- The first `not` reaching an `of` whose type has an External refinement:
the predicate holding the `not` and the type. A variable type stands for any
type of the view. -/
def extUnderNegHit (rb : RuleBase) (V : List Element) : Option (Id × Id) :=
  (negOfTypes rb).findSome? fun (p, t) => (typeHit V t).map (p, ·)

/-- `solve` refuses the rule base with `external-under-negation`. -/
-- @tg: implements:: [[openspec:reasoning#External refinements under negation are refused]]
def extUnderNeg (rb : RuleBase) (V : List Element) : Bool :=
  (negOfTypes rb).any fun (_, t) => (typeHit V t).isSome

/-- A `not` reaches an `of` whose type (any type of the view, for a variable)
has an External refinement. -/
def ExtUnderNeg (rb : RuleBase) (V : List Element) : Prop :=
  ∃ p t, (p, t) ∈ negOfTypes rb ∧ ∃ T, (t = some T ∨ (t = none ∧ ∃ e ∈ V, e.id = T)) ∧ HasExternal V T

theorem hasExternalB_iff (V : List Element) (T : Id) : hasExternalB V T = true ↔ HasExternal V T := by
  simp only [hasExternalB, HasExternal, List.any_eq_true]
  constructor
  · rintro ⟨r, hr, x, hx, h⟩
    cases x <;> simp at h
    exact ⟨r, hr, _, _, hx⟩
  · rintro ⟨r, hr, q, m, hx⟩
    exact ⟨r, hr, _, hx, rfl⟩

theorem typeHit_isSome (V : List Element) (t : Option Id) :
    (typeHit V t).isSome = true ↔ ∃ T, (t = some T ∨ (t = none ∧ ∃ e ∈ V, e.id = T)) ∧ HasExternal V T := by
  cases t with
  | some T =>
    simp only [typeHit]
    split
    · rename_i h; exact ⟨fun _ => ⟨T, .inl rfl, (hasExternalB_iff V T).1 h⟩, fun _ => rfl⟩
    · rename_i h
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨T', h1 | ⟨h1, _⟩, h2⟩
      · cases h1; exact h ((hasExternalB_iff V T).2 h2)
      · cases h1
  | none =>
    simp only [typeHit, List.find?_isSome, List.mem_map]
    constructor
    · rintro ⟨x, ⟨e, he, rfl⟩, h⟩
      exact ⟨e.id, .inr ⟨trivial, e, he, rfl⟩, (hasExternalB_iff V _).1 h⟩
    · rintro ⟨T, h1 | ⟨_, e, he, rfl⟩, h2⟩
      · cases h1
      · exact ⟨e.id, ⟨e, he, rfl⟩, (hasExternalB_iff V _).2 h2⟩

theorem extUnderNeg_check_iff (rb : RuleBase) (V : List Element) :
    extUnderNeg rb V = true ↔ ExtUnderNeg rb V := by
  simp only [extUnderNeg, ExtUnderNeg, List.any_eq_true, typeHit_isSome]
  constructor
  · rintro ⟨⟨p, t⟩, hm, h⟩; exact ⟨p, t, hm, h⟩
  · rintro ⟨p, t, hm, h⟩; exact ⟨(p, t), hm, h⟩

end Metastrudel.Datalog
