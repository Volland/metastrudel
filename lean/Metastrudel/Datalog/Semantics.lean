import Metastrudel.Datalog
import Metastrudel.Plan
import Metastrudel.Typing
import Metastrudel.Codec
import Metastrudel.Datalog.Strata

/-!
# Datalog semantics: `of`, the scope-indexed perfect model and `answers`

Design D2 and D13 of `add-reasoning`. A fact set maps (scope, predicate) to
tuples; `tp` is the scope-indexed immediate-consequence operator, `IsPerfect`
the perfect model (stratum by stratum, the least set closed under `tp` with
lower strata fixed), `naive` the demand-driven reference evaluator with the
fuel bound of D2, and `answers` the answer set of a goal in a scope.

The builtin `of` is M1's `Typed` under `holdsNone` in the scope's Context
(Root for All, [[tg.md/adr/0091-typing-in-scope-all-is-typing-in-root]]); no
typing case is restated here.

Every function is total: structural recursion on the IR, or fuel.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

/-! ## `of` (design D13) -/

/-- The Context a scope judges typing in: Root for All (Root has no
`conforms_to` Link, ADR 0091). -/
-- @tg: implements:: [[openspec:reasoning#Typing in scope All is typing in Root]]
def scopeCtx : Scope → Id
  | .ctx m => m
  | .all => P.Root

/-- A scope that has members: All, or the id of a Context in `V`. -/
def isContextB (V : List Element) : Scope → Bool
  | .all => true
  | .ctx m => PS.isContext V m

def IsContext (V : List Element) (s : Scope) : Prop := isContextB V s = true

/-- `of` over a present set: M1's `typedB` under `holdsNone`, with the
scope's Context as the carrier. -/
def ofBV (V : List Element) (s : Scope) (x : Term) (t : Id) : Bool :=
  isContextB V s && Typing.typedB Typing.holdsNone V (scopeCtx s) (scopeCtx s) x t

/-- `of s x t` holds in the view `a` of `g` (design D13). -/
def OfHolds (g : Graph) (a : AsOf) (s : Scope) (x : Term) (t : Id) : Prop :=
  IsContext (view g a) s ∧ Typing.Typed Typing.holdsNone (view g a) (scopeCtx s) (scopeCtx s) x t

-- @tg: implements:: [[openspec:reasoning#Derived typing predicate]]
-- @tg: implements:: [[openspec:reasoning#External refinements in the typing predicate fail closed]]
-- @tg: implements:: [[openspec:reasoning#Typing predicate scope and domain]]
def ofB (g : Graph) (a : AsOf) (s : Scope) (x : Term) (t : Id) : Bool := ofBV (view g a) s x t

-- @tg: verifies:: [[openspec:reasoning#Derived typing predicate]] {level: proof}
-- @tg: verifies:: [[openspec:reasoning#Typing predicate scope and domain]] {level: proof}
-- @tg: verifies:: [[openspec:reasoning#Typing in scope All is typing in Root]] {level: proof}
-- @tg: verifies:: [[openspec:reasoning#Typing clauses do not extend the typing predicate]] {level: proof}
theorem of_iff {g : Graph} {a : AsOf} {s : Scope} {x : Term} {t : Id} :
    ofB g a s x t = true ↔ OfHolds g a s x t := by
  simp [ofB, ofBV, OfHolds, IsContext, Typing.typed_check_iff]

/-- A positive `of` holds under every External judgment: `holdsNone` is the
least one (M1's `typed_ext_mono`). -/
-- @tg: verifies:: [[openspec:reasoning#External refinements in the typing predicate fail closed]] {level: proof}
theorem of_ext_sound {g : Graph} {a : AsOf} {s : Scope} {x : Term} {t : Id} (h : OfHolds g a s x t)
    (ext : Typing.ExtJudge) : Typing.Typed ext (view g a) (scopeCtx s) (scopeCtx s) x t :=
  Typing.typed_ext_mono (fun _ ho => by simp [Typing.holdsNone] at ho) h.2

/-! ## Fact sets -/

/-- Derived facts: (scope, predicate, tuple), duplicate-free and sorted by
`factKey` once normalised. -/
abbrev FactSet := List (Scope × Id × List Term)

def scopeK : Scope → List Int
  | .all => [0]
  | .ctx m => [1, m.raw]

/-- A prefix-free key: `termK` is self-delimiting and the tuple carries its length. -/
def tupleK (ts : List Term) : List Int := (ts.length : Int) :: ts.flatMap termK

def factKey (f : Scope × Id × List Term) : List Int := scopeK f.1 ++ (f.2.1.raw : Int) :: tupleK f.2.2

/-- Sorted by key, each fact once: equal sets are equal lists. -/
def normFacts (F : FactSet) : FactSet :=
  (F.mergeSort fun a b => decide (factKey a ≤ factKey b)).eraseDups

def normTuples (L : List (List Term)) : List (List Term) :=
  (L.mergeSort fun a b => decide (tupleK a ≤ tupleK b)).eraseDups

/-- A scope-indexed interpretation of Calls, the form the `query` delta gives
M3's `Interp` (design D14). -/
abbrev ScopedInterp := Scope → Id → List Term → Prop

def toInterp (F : FactSet) : ScopedInterp := fun s p ts => (s, p, ts) ∈ F

/-! ## The active domain -/

def DTerm.consts : DTerm → List Term
  | .ref x => [.ref x]
  | .val v => [.val v]
  | _ => []

def optConsts : Option DTerm → List Term
  | some t => t.consts
  | none => []

def DMatch.consts (m : DMatch) : List Term :=
  optConsts m.id ++ optConsts m.home ++ optConsts m.ty ++ optConsts m.subject ++ optConsts m.object

mutual
def Lit.consts : Lit → List Term
  | .match_ m => m.consts
  | .call _ as => as.flatMap DTerm.consts
  | .neg b => Lit.constsL b
  | .or l r => Lit.constsL l ++ Lit.constsL r
  | .cmp _ a b => a.consts ++ b.consts
  | .scoped m b => m.consts ++ Lit.constsL b
def Lit.constsL : List Lit → List Term
  | [] => []
  | l :: ls => Lit.consts l ++ Lit.constsL ls
end

def DClause.consts (c : DClause) : List Term := c.args.flatMap DTerm.consts ++ Lit.constsL c.body

/-- The Terms of an Element: its id, home, type, and its subject and object. -/
def elTerms (e : Element) : List Term :=
  [.ref e.id, .ref e.home, .ref e.type] ++
    match e.link with
    | some (s, o) => [.ref s, o]
    | none => []

/-- The active domain: the Terms of the visible Elements (ids and stored
Values) and the constants of the rule base, each once. -/
def adom (P : List DClause) (V : List Element) : List Term :=
  (V.flatMap elTerms ++ P.flatMap DClause.consts).eraseDups

/-- The scopes facts are indexed by: All and every Context of `V`. -/
def scopeUniverse (V : List Element) : List Scope :=
  .all :: (((V.filter fun e => PS.isContext V e.id).map (·.id)).eraseDups.map .ctx)

/-- Every (scope, predicate) pair of the rule base in `V`. -/
def allPairs (P : List DClause) (V : List Element) : List (Scope × Id) :=
  (scopeUniverse V).flatMap fun s => (nodes P).map (s, ·)

/-! ## Evaluating a body -/

/-- The Term an argument stands for in scope `s` under `σ`: `here` is the
scope's id, and has none in All. -/
def DTerm.get (s : Scope) (σ : Subst) : DTerm → Option Term
  | .var i => σ i
  | .ref x => some (.ref x)
  | .val v => some (.val v)
  | .here => match s with
    | .ctx m => some (.ref m)
    | .all => none

/-- Bind an argument to a Term: a free variable takes it, anything else must
equal it; `here` in All equals nothing. -/
def DTerm.bindTo (s : Scope) (σ : Subst) (x : DTerm) (t : Term) : Option Subst :=
  match x with
  | .var i => match σ i with
    | none => some (σ.set i t)
    | some u => if u = t then some σ else none
  | x => if x.get s σ = some t then some σ else none

def optBind (s : Scope) (σ : Subst) : Option DTerm → Term → Option Subst
  | none, _ => some σ
  | some x, t => x.bindTo s σ t

def bindArgs (s : Scope) : List DTerm → List Term → Subst → Option Subst
  | [], [], σ => some σ
  | x :: xs, t :: ts, σ => (x.bindTo s σ t).bind (bindArgs s xs ts)
  | _, _, _ => none

/-- The Elements of the view in scope `s` with the Match's shape (M0's
`inScope`: the members of a Context, every visible Element in All). -/
def factsV (V : List Element) (s : Scope) (m : DMatch) : List Element :=
  V.filter fun e => inScope V s e.id &&
    match m.shape with
    | none => true
    | some .atom => e.isAtom
    | some .link => e.isLink

/-- The same, for the view `a` of `g`. -/
def facts (g : Graph) (a : AsOf) (s : Scope) (m : DMatch) : List Element := factsV (view g a) s m

/-- The extensions of `σ` under which `e` satisfies the Match. A closure type
slot holds any type in the `sub_of` closure of `e`'s declared type, as M3's
`typeAgrees`. -/
def matchEl (V : List Element) (s : Scope) (σ : Subst) (m : DMatch) (e : Element) : List Subst :=
  let base : Option Subst := do
    let σ ← optBind s σ m.id (.ref e.id)
    let σ ← optBind s σ m.home (.ref e.home)
    match e.link with
    | none => if m.subject.isNone && m.object.isNone then some σ else none
    | some (sub, ob) => do
      let σ ← optBind s σ m.subject (.ref sub)
      optBind s σ m.object ob
  match base with
  | none => []
  | some σ =>
    if m.withSubtypes then
      match m.ty with
      | none => [σ]
      | some x => (PS.supers V e.type).filterMap fun t => x.bindTo s σ (.ref t)
    else (optBind s σ m.ty (.ref e.type)).toList

/-- A comparison: a test with both sides known; `X = t` binds a free X. -/
def cmpLit (s : Scope) (σ : Subst) (op : CmpOp) (a b : DTerm) : List Subst :=
  match a.get s σ, b.get s σ with
  | some x, some y => if Eval.cmp op x y then [σ] else []
  | some x, none => match op, b with
    | .eq, .var w => [σ.set w x]
    | _, _ => []
  | none, some y => match op, a with
    | .eq, .var w => [σ.set w y]
    | _, _ => []
  | none, none => []

/-- The scope `M` names in `M |- G`: `here` is the current scope. -/
def scopeOf (s : Scope) (σ : Subst) : DTerm → Option Scope
  | .here => some s
  | .ref m => some (.ctx m)
  | .var i => match σ i with
    | some (.ref m) => some (.ctx m)
    | _ => none
  | .val _ => none

/-- What a body is evaluated against: the view, the active domain, the facts
positive Calls read and the facts Calls under `not` read (the lower strata). -/
structure Env where
  V : List Element
  dom : List Term
  pos : FactSet
  neg : FactSet

/-- Candidates for an argument: its Term when known, else every Term of the
active domain (binding the variable). -/
def termCands (E : Env) (s : Scope) (σ : Subst) (x : DTerm) : List (Term × Subst) :=
  match x.get s σ, x with
  | some t, _ => [(t, σ)]
  | none, .var i => E.dom.map fun t => (t, σ.set i t)
  | none, _ => []

/-- A Call of the builtin `of S X T`: no rule is read; it holds when `ofBV`
does, with unbound arguments ranging over the active domain. `here` as S is
the current scope (All judges in Root). -/
def evalOf (E : Env) (s : Scope) (σ : Subst) : List DTerm → List Subst
  | [sc, x, t] =>
    let scopes : List (Scope × Subst) := match sc with
      | .here => [(s, σ)]
      | sc => (termCands E s σ sc).filterMap fun (u, σ') => match u with
        | .ref m => some (.ctx m, σ')
        | .val _ => none
    scopes.flatMap fun (s', σ1) =>
      (termCands E s σ1 x).flatMap fun (xt, σ2) =>
        (termCands E s σ2 t).filterMap fun (tt, σ3) => match tt with
          | .ref ty => if ofBV E.V s' xt ty then some σ3 else none
          | .val _ => none
  | _ => []

mutual
/-- The extensions of `σ` that satisfy one literal in scope `s`. -/
def evalLit (E : Env) (inNeg : Bool) (s : Scope) (σ : Subst) : Lit → List Subst
  | .match_ m => (factsV E.V s m).flatMap (matchEl E.V s σ m)
  | .call p args =>
    if p = Eval.Builtin.of then evalOf E s σ args
    else ((if inNeg then E.neg else E.pos).filter fun f => f.1 = s ∧ f.2.1 = p).filterMap
      fun f => bindArgs s args f.2.2 σ
  | .cmp op a b => cmpLit s σ op a b
  | .neg body => if (evalLits E true s σ body).isEmpty then [σ] else []
  | .or l r => evalLits E inNeg s σ l ++ evalLits E inNeg s σ r
  | .scoped m body => match scopeOf s σ m with
    | some s' => if isContextB E.V s' then evalLits E inNeg s' σ body else []
    | none => []
/-- A conjunction, left to right. -/
def evalLits (E : Env) (inNeg : Bool) (s : Scope) (σ : Subst) : List Lit → List Subst
  | [] => [σ]
  | l :: ls => (evalLit E inNeg s σ l).flatMap fun σ' => evalLits E inNeg s σ' ls
end

/-- The head tuples a clause derives in scope `s`. -/
def evalClause (E : Env) (s : Scope) (c : DClause) : List (List Term) :=
  (evalLits E false s (fun _ => none) c.body).filterMap fun σ => c.args.mapM (·.get s σ)

/-! ## The immediate-consequence operator -/

/-- `tp` over the pairs `D`: the facts the clauses of `P` derive in one step,
Calls reading `I` and Calls under `not` reading `lower`. -/
def tpOn (P : List DClause) (V : List Element) (dom : List Term) (D : List (Scope × Id))
    (lower I : FactSet) : FactSet :=
  let E : Env := ⟨V, dom, I, lower⟩
  D.flatMap fun (s, p) => (P.filter (·.head = p)).flatMap fun c => (evalClause E s c).map (s, p, ·)

/-- The scope-indexed immediate-consequence operator over every pair of the
universe (design D2). -/
-- @tg: implements:: [[openspec:reasoning#Least-fixpoint semantics]] {confidence: partial}
-- @tg: implements:: [[openspec:reasoning#Rule sets read the caller's scope]]
-- @tg: implements:: [[openspec:reasoning#q.here in a clause is the scope of the Call]]
-- @tg: implements:: [[openspec:reasoning#Scoped goals in clauses]]
-- @tg: implements:: [[openspec:reasoning#Negation is scoped absence in rule sets]]
def tp (P : List DClause) (g : Graph) (a : AsOf) (lower I : FactSet) : FactSet :=
  tpOn P (view g a) (adom P (view g a)) (allPairs P (view g a)) lower I

/-! ## The perfect model -/

def FSub (I J : FactSet) : Prop := ∀ f ∈ I, f ∈ J

def onPreds (ps : List Id) (F : FactSet) : FactSet := F.filter fun f => ps.contains f.2.1

def clausesOn (ps : List Id) (P : List DClause) : List DClause := P.filter fun c => ps.contains c.head

def pairsOn (ps : List Id) (D : List (Scope × Id)) : List (Scope × Id) := D.filter fun d => ps.contains d.2

/-- The perfect model: stratum by stratum, the least fact set closed under
`tp` with the lower strata fixed (and negation read against them). A rule
base that is not stratified has none. -/
def IsPerfect (P : List DClause) (g : Graph) (a : AsOf) (I : FactSet) : Prop :=
  ∃ S, stratify P = .ok S ∧
    (∀ f ∈ I, (f.1, f.2.1) ∈ allPairs P (view g a)) ∧
    ∀ k, k < S.length →
      let below := (S.take k).flatten.flatten
      let here := (S.getD k []).flatten
      let lower := onPreds below I
      let step := fun K => tpOn (clausesOn here P) (view g a) (adom P (view g a)) (pairsOn here (allPairs P (view g a))) lower (lower ++ K)
      FSub (step (onPreds here I)) (onPreds here I) ∧
        ∀ K, FSub (step K) K → FSub (onPreds here I) K

/-- `IsPerfect` over the pairs `D` instead of every pair: the facts live in `D`, and
stratum by stratum the stratum's facts at `D` are the least set closed under the step. -/
def IsPerfectOn (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (I : FactSet) : Prop :=
  ∃ S, stratify P = .ok S ∧
    (∀ f ∈ I, (f.1, f.2.1) ∈ D) ∧
    ∀ k, k < S.length →
      let below := (S.take k).flatten.flatten
      let here := (S.getD k []).flatten
      let lower := onPreds below I
      let step := fun K => tpOn (clausesOn here P) (view g a) (adom P (view g a)) (pairsOn here D) lower (lower ++ K)
      FSub (step (onPreds here I)) (onPreds here I) ∧
        ∀ K, FSub (step K) K → FSub (onPreds here I) K

theorem isPerfect_iff (P : List DClause) (g : Graph) (a : AsOf) (I : FactSet) :
    IsPerfect P g a I ↔ IsPerfectOn P g a (allPairs P (view g a)) I := Iff.rfl

/-! ## The naive evaluator -/

/-- Add `f J` to `J` until nothing new appears, at most `fuel` times. -/
def iter (f : FactSet → FactSet) : Nat → FactSet → FactSet
  | 0, J => J
  | n + 1, J =>
    let J' := normFacts (J ++ f J)
    if J'.length = J.length then J else iter f n J'

/-- The arity of a predicate: the argument count of its first clause. -/
def arity (P : List DClause) (p : Id) : Nat := ((P.find? (·.head = p)).map (·.args.length)).getD 0

/-- The number of tuples `D` can hold: Σ over the pairs of |adom|^arity. -/
def naiveFuel (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) : Nat :=
  D.foldl (fun n d => n + (adom P (view g a)).length ^ arity P d.2) 0

/-- The naive evaluator with explicit fuel: stratum by stratum, iterate `tp`
over the pairs of `D` in that stratum, negation reading the lower strata. -/
def naiveWith (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (fuel : Nat) : FactSet :=
  match stratify P with
  | .error _ => []
  | .ok S => S.foldl (fun lower st =>
      let ps := st.flatten
      normFacts (lower ++ iter (fun J => tpOn (clausesOn ps P) (view g a) (adom P (view g a)) (pairsOn ps D) lower (lower ++ J))
        fuel [])) []

/-- The reference evaluator over the demanded pairs `D`, with the fuel bound
of design D2. -/
-- @tg: implements:: [[openspec:reasoning#Naive evaluator in the reference]] {confidence: partial}
def naive (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) : FactSet :=
  naiveWith P g a D (naiveFuel P g a D)

/-- The perfect model as the naive evaluator computes it on every pair. -/
def perfectModel (P : List DClause) (g : Graph) (a : AsOf) : FactSet := naive P g a (allPairs P (view g a))

/-! ## Demand -/

mutual
/-- The (scope, predicate) pairs a literal demands in scope `s`: its Calls,
and the Calls of `M |- G` in M's scope. A scope variable contributes every
scope of `vars`; a scope `keep` rejects contributes nothing. -/
def Lit.demands (keep : Scope → Bool) (vars : List Scope) (s : Scope) : Lit → List (Scope × Id)
  | .match_ _ => []
  | .cmp _ _ _ => []
  | .call p _ => if p = Eval.Builtin.of then [] else [(s, p)]
  | .neg b => Lit.demandsL keep vars s b
  | .or l r => Lit.demandsL keep vars s l ++ Lit.demandsL keep vars s r
  | .scoped m b =>
    let targets : List Scope := match m with
      | .here => [s]
      | .ref x => [.ctx x]
      | .var _ => vars
      | .val _ => []
    (targets.filter keep).flatMap fun s' => Lit.demandsL keep vars s' b
def Lit.demandsL (keep : Scope → Bool) (vars : List Scope) (s : Scope) : List Lit → List (Scope × Id)
  | [] => []
  | l :: ls => Lit.demands keep vars s l ++ Lit.demandsL keep vars s ls
end

/-- Close a set of pairs under the demands of the clauses of their predicates. -/
def demandClose (P : List DClause) (keep : Scope → Bool) (vars : List Scope) :
    Nat → List (Scope × Id) → List (Scope × Id)
  | 0, D => D
  | n + 1, D =>
    let D' := (D ++ D.flatMap fun (s, p) =>
      (P.filter (·.head = p)).flatMap fun c => Lit.demandsL keep vars s c.body).eraseDups
    if D'.length = D.length then D else demandClose P keep vars n D'

/-- The pairs reached from the goal's scope through Calls and the scopes of
`M |- G` (design D2). -/
-- @tg: implements:: [[openspec:reasoning#Demand-driven evaluation]]
def demanded (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause) : List (Scope × Id) :=
  let V := view g a
  let U := scopeUniverse V
  demandClose P (isContextB V) U.tail ((U.length + 1) * ((nodes P).length + 1) + 1)
    (Lit.demandsL (isContextB V) U.tail s goal.body).eraseDups

/-! ## Answers -/

/-- The answer set of a goal clause in scope `s`: its head tuples over the
demanded part of the perfect model, sorted and each once. A scope that is
not a Context has no answers. -/
-- @tg: implements:: [[openspec:reasoning#Answers are sets]] {confidence: partial}
-- @tg: implements:: [[openspec:reasoning#Answers stay in the active domain]] {confidence: partial}
-- @tg: implements:: [[openspec:reasoning#Reasoning extends query semantics]] {confidence: partial}
def answers (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause) : List (List Term) :=
  if isContextB (view g a) s then
    let M := naive P g a (demanded P g a s goal)
    normTuples (evalClause ⟨view g a, adom P (view g a), M, M⟩ s goal)
  else []

/-! ## SCC-wise evaluation (design D4) -/

/-- Evaluate SCC by SCC in dependency order, each by its own least fixpoint
with the relations below it fixed. -/
def evalSCCs (P : List DClause) (g : Graph) (a : AsOf) : FactSet :=
  match stratify P with
  | .error _ => []
  | .ok S => S.flatten.foldl (fun acc comp =>
      let D := pairsOn comp (allPairs P (view g a))
      normFacts (acc ++ iter (fun J => tpOn (clausesOn comp P) (view g a) (adom P (view g a)) D acc (acc ++ J))
        (naiveFuel P g a D) [])) []

/-! ## Laws (proofs in section 2 of `add-reasoning`) -/

/-! ### Monotonicity of evaluation in the positive facts -/

/-- `of` reads the view and the active domain, not the facts. -/
theorem evalOf_pos (E : Env) (X : FactSet) (s : Scope) (σ : Subst) (args : List DTerm) :
    evalOf E s σ args = evalOf { E with pos := X } s σ args := rfl

mutual
/-- Under `not`, a literal reads only the lower facts, never the positive ones. -/
theorem evalLit_neg_pos (E : Env) (X : FactSet) (s : Scope) :
    ∀ (σ : Subst) (l : Lit), evalLit E true s σ l = evalLit { E with pos := X } true s σ l
  | σ, .match_ m => by simp [evalLit]
  | σ, .call p args => by simp only [evalLit]; rw [evalOf_pos E X s σ args]; simp
  | σ, .cmp op a b => by simp [evalLit]
  | σ, .neg body => by simp only [evalLit]; rw [evalLits_neg_pos E X s σ body]
  | σ, .or l r => by simp only [evalLit]; rw [evalLits_neg_pos E X s σ l, evalLits_neg_pos E X s σ r]
  | σ, .scoped m body => by
    simp only [evalLit]
    cases scopeOf s σ m with
    | none => rfl
    | some s' => simp only; rw [evalLits_neg_pos E X s' σ body]
theorem evalLits_neg_pos (E : Env) (X : FactSet) (s : Scope) :
    ∀ (σ : Subst) (ls : List Lit), evalLits E true s σ ls = evalLits { E with pos := X } true s σ ls
  | σ, [] => by simp [evalLits]
  | σ, l :: ls => by
    simp only [evalLits]
    rw [evalLit_neg_pos E X s σ l]
    congr 1
    funext τ
    exact evalLits_neg_pos E X s τ ls
end

mutual
theorem evalLit_mono (E : Env) (J : FactSet) (hp : FSub E.pos J) (s : Scope) :
    ∀ (σ : Subst) (l : Lit) (σ' : Subst),
      σ' ∈ evalLit E false s σ l → σ' ∈ evalLit { E with pos := J } false s σ l
  | σ, .match_ m, σ', h => by simpa [evalLit] using h
  | σ, .call p args, σ', h => by
    by_cases hp' : p = Eval.Builtin.of
    · simp only [evalLit, hp', ite_true] at h ⊢
      rwa [← evalOf_pos E J s σ args]
    · simp only [evalLit, hp', ite_false, Bool.false_eq_true, List.mem_filterMap] at h ⊢
      obtain ⟨f, hf, hb⟩ := h
      exact ⟨f, List.mem_filter.mpr ⟨hp f (List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩, hb⟩
  | σ, .cmp op a b, σ', h => by simpa [evalLit] using h
  | σ, .neg body, σ', h => by
    simp only [evalLit] at h ⊢
    rwa [evalLits_neg_pos E J s σ body] at h
  | σ, .or l r, σ', h => by
    simp only [evalLit, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (evalLits_mono E J hp s σ l σ' h)
    · exact Or.inr (evalLits_mono E J hp s σ r σ' h)
  | σ, .scoped m body, σ', h => by
    simp only [evalLit] at h ⊢
    cases hs : scopeOf s σ m with
    | none => simp [hs] at h
    | some s' =>
      simp only [hs] at h ⊢
      by_cases hc : isContextB E.V s' = true
      · simp only [hc, ite_true] at h ⊢
        exact evalLits_mono E J hp s' σ body σ' h
      · simp [hc] at h
theorem evalLits_mono (E : Env) (J : FactSet) (hp : FSub E.pos J) (s : Scope) :
    ∀ (σ : Subst) (ls : List Lit) (σ' : Subst),
      σ' ∈ evalLits E false s σ ls → σ' ∈ evalLits { E with pos := J } false s σ ls
  | σ, [], σ', h => by simpa [evalLits] using h
  | σ, l :: ls, σ', h => by
    simp only [evalLits, List.mem_flatMap] at h ⊢
    obtain ⟨τ, hτ, hr⟩ := h
    exact ⟨τ, evalLit_mono E J hp s σ l τ hτ, evalLits_mono E J hp s τ ls σ' hr⟩
end



/-! ### Evaluation depends only on the membership of the fact sets -/

theorem isEmpty_congr {α : Type} {L L' : List α} (h : ∀ x, x ∈ L ↔ x ∈ L') :
    L.isEmpty = L'.isEmpty := by
  cases hL : L.isEmpty <;> cases hL' : L'.isEmpty
  · rfl
  · exfalso
    rw [List.isEmpty_iff] at hL'
    subst hL'
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L (fun h => by simp [h] at hL)
    exact absurd ((h x).mp hx) (by simp)
  · exfalso
    rw [List.isEmpty_iff] at hL
    subst hL
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L' (fun h => by simp [h] at hL')
    exact absurd ((h x).mpr hx) (by simp)
  · rfl

mutual
theorem evalLit_equiv (E E' : Env) (hV : E'.V = E.V) (hd : E'.dom = E.dom)
    (hp : ∀ f, f ∈ E'.pos ↔ f ∈ E.pos) (hn : ∀ f, f ∈ E'.neg ↔ f ∈ E.neg) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (l : Lit) (σ' : Subst), σ' ∈ evalLit E b s σ l ↔ σ' ∈ evalLit E' b s σ l
  | σ, .match_ m, σ' => by
    obtain ⟨V, dom, pos, neg⟩ := E; obtain ⟨V', dom', pos', neg'⟩ := E'
    simp only at hV hd; subst hV; subst hd; exact Iff.rfl
  | σ, .call p args, σ' => by
    obtain ⟨V, dom, pos, neg⟩ := E; obtain ⟨V', dom', pos', neg'⟩ := E'
    simp only at hV hd hp hn; subst hV; subst hd
    by_cases hof : p = Eval.Builtin.of
    · simp only [evalLit, hof, ite_true]; exact Iff.rfl
    · simp only [evalLit, hof, ite_false, List.mem_filterMap, List.mem_filter]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        constructor
        · rintro ⟨f, hf, hb⟩; exact ⟨f, ⟨(hp f).mpr hf.1, hf.2⟩, hb⟩
        · rintro ⟨f, hf, hb⟩; exact ⟨f, ⟨(hp f).mp hf.1, hf.2⟩, hb⟩
      · simp only [ite_true]
        constructor
        · rintro ⟨f, hf, hb⟩; exact ⟨f, ⟨(hn f).mpr hf.1, hf.2⟩, hb⟩
        · rintro ⟨f, hf, hb⟩; exact ⟨f, ⟨(hn f).mp hf.1, hf.2⟩, hb⟩
  | σ, .cmp op a c, σ' => by simp only [evalLit]
  | σ, .neg body, σ' => by
    have hemp := isEmpty_congr (evalLits_equiv E E' hV hd hp hn true s σ body)
    simp only [evalLit, hemp]
  | σ, .or l r, σ' => by
    simp only [evalLit, List.mem_append]
    rw [evalLits_equiv E E' hV hd hp hn b s σ l σ', evalLits_equiv E E' hV hd hp hn b s σ r σ']
  | σ, .scoped m body, σ' => by
    simp only [evalLit, hV]
    cases scopeOf s σ m with
    | none => exact Iff.rfl
    | some s' =>
      simp only
      by_cases hc : isContextB E.V s' = true
      · simp only [hc, ite_true]; exact evalLits_equiv E E' hV hd hp hn b s' σ body σ'
      · simp only [hc, ite_false]; exact Iff.rfl
theorem evalLits_equiv (E E' : Env) (hV : E'.V = E.V) (hd : E'.dom = E.dom)
    (hp : ∀ f, f ∈ E'.pos ↔ f ∈ E.pos) (hn : ∀ f, f ∈ E'.neg ↔ f ∈ E.neg) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (ls : List Lit) (σ' : Subst), σ' ∈ evalLits E b s σ ls ↔ σ' ∈ evalLits E' b s σ ls
  | σ, [], σ' => Iff.rfl
  | σ, l :: ls, σ' => by
    simp only [evalLits, List.mem_flatMap]
    constructor
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_equiv E E' hV hd hp hn b s σ l τ).mp hτ,
        (evalLits_equiv E E' hV hd hp hn b s τ ls σ').mp hr⟩
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_equiv E E' hV hd hp hn b s σ l τ).mpr hτ,
        (evalLits_equiv E E' hV hd hp hn b s τ ls σ').mpr hr⟩
end

theorem tpOn_congr (P : List DClause) (V : List Element) (dom : List Term) (D : List (Scope × Id))
    (lower lower' I I' : FactSet) (hl : ∀ f, f ∈ lower' ↔ f ∈ lower) (hi : ∀ f, f ∈ I' ↔ f ∈ I)
    (f : Scope × Id × List Term) : f ∈ tpOn P V dom D lower' I' ↔ f ∈ tpOn P V dom D lower I := by
  simp only [tpOn, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨s, p⟩, hD, c, hc, t, ht, rfl⟩
    refine ⟨⟨s, p⟩, hD, c, hc, t, ?_, rfl⟩
    unfold evalClause at ht ⊢
    rw [List.mem_filterMap] at ht ⊢
    obtain ⟨σ, hσ, hm⟩ := ht
    exact ⟨σ, (evalLits_equiv ⟨V, dom, I, lower⟩ ⟨V, dom, I', lower'⟩ rfl rfl hi hl false s (fun _ => none) c.body σ).mpr hσ, hm⟩
  · rintro ⟨⟨s, p⟩, hD, c, hc, t, ht, rfl⟩
    refine ⟨⟨s, p⟩, hD, c, hc, t, ?_, rfl⟩
    unfold evalClause at ht ⊢
    rw [List.mem_filterMap] at ht ⊢
    obtain ⟨σ, hσ, hm⟩ := ht
    exact ⟨σ, (evalLits_equiv ⟨V, dom, I, lower⟩ ⟨V, dom, I', lower'⟩ rfl rfl hi hl false s (fun _ => none) c.body σ).mp hσ, hm⟩

/-- Within a stratum, with the lower strata fixed, `tp` is monotone. -/
theorem tp_monotone (P : List DClause) (g : Graph) (a : AsOf) (lower I J : FactSet) :
    FSub I J → FSub (tp P g a lower I) (tp P g a lower J) := by
  intro h f hf
  simp only [tp, tpOn, List.mem_flatMap, List.mem_map] at hf ⊢
  obtain ⟨⟨s, p⟩, hD, c, hc, t, ht, rfl⟩ := hf
  refine ⟨⟨s, p⟩, hD, c, hc, t, ?_, rfl⟩
  unfold evalClause at ht ⊢
  rw [List.mem_filterMap] at ht ⊢
  obtain ⟨σ, hσ, hm⟩ := ht
  exact ⟨σ, evalLits_mono ⟨view g a, adom P (view g a), I, lower⟩ J h s _ _ _ hσ, hm⟩

/-- A stratified rule base has one perfect model. -/
theorem perfect_unique (P : List DClause) (g : Graph) (a : AsOf) (I J : FactSet) :
    IsPerfect P g a I → IsPerfect P g a J → ∀ f, f ∈ I ↔ f ∈ J := by
  intro hI hJ
  obtain ⟨S, hS, hdI, hkI⟩ := hI
  obtain ⟨S', hS', hdJ, hkJ⟩ := hJ
  rw [hS] at hS'
  cases hS'
  -- one stratum: if the lower facts agree, the facts of the stratum agree
  have step : ∀ k (hk : k < S.length), (∀ f, f.2.1 ∈ (S.take k).flatten.flatten → (f ∈ I ↔ f ∈ J)) →
      ∀ f, f.2.1 ∈ (S.getD k []).flatten → (f ∈ I → f ∈ J) := by
    intro k hk ih f hf hfI
    have hIk := hkI k hk
    have hJk := hkJ k hk
    simp only at hIk hJk
    have hlow : ∀ x, x ∈ onPreds (S.take k).flatten.flatten J ↔ x ∈ onPreds (S.take k).flatten.flatten I := by
      intro x
      unfold onPreds
      simp only [List.mem_filter]
      constructor
      · rintro ⟨hx, hc⟩
        exact ⟨(ih x (List.contains_iff_mem.mp hc)).mpr hx, hc⟩
      · rintro ⟨hx, hc⟩
        exact ⟨(ih x (List.contains_iff_mem.mp hc)).mp hx, hc⟩
    have hclosed : FSub (tpOn (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
        (pairsOn (S.getD k []).flatten (allPairs P (view g a)))
        (onPreds (S.take k).flatten.flatten I)
        (onPreds (S.take k).flatten.flatten I ++ onPreds (S.getD k []).flatten J))
        (onPreds (S.getD k []).flatten J) := by
      intro x hx
      apply hJk.1
      refine (tpOn_congr (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
        (pairsOn (S.getD k []).flatten (allPairs P (view g a))) _ _ _ _ ?_ ?_ x).mp hx
      · exact fun y => (hlow y).symm
      · intro y
        simp only [List.mem_append]
        constructor
        · rintro (h | h)
          · exact Or.inl ((hlow y).mpr h)
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl ((hlow y).mp h)
          · exact Or.inr h
    have := hIk.2 _ hclosed f (by
      unfold onPreds; exact List.mem_filter.mpr ⟨hfI, List.contains_iff_mem.mpr hf⟩)
    exact (List.mem_filter.mp this).1
  have stepI := step
  -- the symmetric direction swaps I and J
  have stepJ : ∀ k (hk : k < S.length), (∀ f, f.2.1 ∈ (S.take k).flatten.flatten → (f ∈ I ↔ f ∈ J)) →
      ∀ f, f.2.1 ∈ (S.getD k []).flatten → (f ∈ J → f ∈ I) := by
    intro k hk ih f hf hfJ
    have hIk := hkI k hk
    have hJk := hkJ k hk
    simp only at hIk hJk
    have hlow : ∀ x, x ∈ onPreds (S.take k).flatten.flatten I ↔ x ∈ onPreds (S.take k).flatten.flatten J := by
      intro x
      unfold onPreds
      simp only [List.mem_filter]
      constructor
      · rintro ⟨hx, hc⟩
        exact ⟨(ih x (List.contains_iff_mem.mp hc)).mp hx, hc⟩
      · rintro ⟨hx, hc⟩
        exact ⟨(ih x (List.contains_iff_mem.mp hc)).mpr hx, hc⟩
    have hclosed : FSub (tpOn (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
        (pairsOn (S.getD k []).flatten (allPairs P (view g a)))
        (onPreds (S.take k).flatten.flatten J)
        (onPreds (S.take k).flatten.flatten J ++ onPreds (S.getD k []).flatten I))
        (onPreds (S.getD k []).flatten I) := by
      intro x hx
      apply hIk.1
      refine (tpOn_congr (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
        (pairsOn (S.getD k []).flatten (allPairs P (view g a))) _ _ _ _ ?_ ?_ x).mp hx
      · exact fun y => (hlow y).symm
      · intro y
        simp only [List.mem_append]
        constructor
        · rintro (h | h)
          · exact Or.inl ((hlow y).mpr h)
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl ((hlow y).mp h)
          · exact Or.inr h
    have := hJk.2 _ hclosed f (by
      unfold onPreds; exact List.mem_filter.mpr ⟨hfJ, List.contains_iff_mem.mpr hf⟩)
    exact (List.mem_filter.mp this).1
  have key : ∀ k, k ≤ S.length → ∀ f, f.2.1 ∈ (S.take k).flatten.flatten → (f ∈ I ↔ f ∈ J) := by
    intro k
    induction k with
    | zero => intro _ f hf; simp at hf
    | succ k ih =>
      intro hk f hf
      have hk' : k < S.length := hk
      have ihk := ih (Nat.le_of_succ_le hk)
      rw [List.take_add_one, List.getElem?_eq_getElem hk'] at hf
      simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.mem_append] at hf
      rcases hf with hf | hf
      · exact ihk f hf
      · have hf' : f.2.1 ∈ (S.getD k []).flatten := by rw [getD_of_lt _ _ hk']; exact hf
        exact ⟨stepI k hk' ihk f hf', stepJ k hk' ihk f hf'⟩
  have cover : ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ allPairs P (view g a) →
      ∃ k, k < S.length ∧ f.2.1 ∈ (S.take (k + 1)).flatten.flatten := by
    intro f hf
    have hn : f.2.1 ∈ nodes P := by
      unfold allPairs at hf
      rw [List.mem_flatMap] at hf
      obtain ⟨_, _, hm⟩ := hf
      obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hyeq
      rw [← hyeq.2]; exact hy
    obtain ⟨k, hk, hmem⟩ := node_stratum P S hS hn
    refine ⟨k, hk, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk]
    simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.mem_append]
    exact Or.inr hmem
  intro f
  constructor
  · intro hf
    obtain ⟨k, hk, hmem⟩ := cover f (hdI f hf)
    exact (key (k + 1) hk f hmem).mp hf
  · intro hf
    obtain ⟨k, hk, hmem⟩ := cover f (hdJ f hf)
    exact (key (k + 1) hk f hmem).mpr hf

/-- Answers are duplicate-free. -/
theorem answers_nodup (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause) :
    (answers P g a s goal).Nodup := by
  unfold answers normTuples
  split
  · exact Query.nodup_eraseDups _
  · exact List.nodup_nil

/-! ### Proof of `answers_adom`: every Term bound or derived stays in the active domain -/

namespace AdomProof

def TermsIn (D : List Term) (σ : Subst) : Prop := ∀ i t, σ i = some t → t ∈ D

theorem termsIn_set {D : List Term} {σ : Subst} {i : Nat} {t : Term} (h : TermsIn D σ) (ht : t ∈ D) : TermsIn D (σ.set i t) := by
  intro j u hu
  simp only [Subst.set] at hu
  split at hu
  · cases hu; exact ht
  · exact h j u hu

/-- A scope whose `here` is in `D`. -/
def ScopeOK (D : List Term) : Scope → Prop
  | .all => True
  | .ctx m => Term.ref m ∈ D

theorem get_mem {D : List Term} {σ : Subst} {s : Scope} {x : DTerm} {t : Term} (hσ : TermsIn D σ) (hs : ScopeOK D s)
    (hc : ∀ u ∈ x.consts, u ∈ D) (h : x.get s σ = some t) : t ∈ D := by
  cases x with
  | var i => exact hσ i t h
  | ref y => simp [DTerm.get] at h; subst h; exact hc _ (by simp [DTerm.consts])
  | val v => simp [DTerm.get] at h; subst h; exact hc _ (by simp [DTerm.consts])
  | here => cases s with
    | all => simp [DTerm.get] at h
    | ctx m => simp [DTerm.get] at h; subst h; exact hs

theorem bindTo_ok {D : List Term} {σ : Subst} {s : Scope} {x : DTerm} {t : Term} {σ' : Subst} (hσ : TermsIn D σ) (ht : t ∈ D)
    (h : x.bindTo s σ t = some σ') : TermsIn D σ' := by
  cases x with
  | var i =>
    simp only [DTerm.bindTo] at h
    split at h
    · cases h; exact termsIn_set hσ ht
    · split at h
      · cases h; exact hσ
      · cases h
  | ref y => simp only [DTerm.bindTo] at h; split at h <;> simp_all
  | val v => simp only [DTerm.bindTo] at h; split at h <;> simp_all
  | here => simp only [DTerm.bindTo] at h; split at h <;> simp_all

theorem optBind_ok {D : List Term} {σ : Subst} {s : Scope} {x : Option DTerm} {t : Term} {σ' : Subst} (hσ : TermsIn D σ) (ht : t ∈ D)
    (h : optBind s σ x t = some σ') : TermsIn D σ' := by
  cases x with
  | none => simp [optBind] at h; subst h; exact hσ
  | some x => exact bindTo_ok hσ ht h

theorem bindArgs_ok {D : List Term} {s : Scope} : ∀ {xs : List DTerm} {ts : List Term} {σ σ' : Subst}, TermsIn D σ → (∀ t ∈ ts, t ∈ D) →
    bindArgs s xs ts σ = some σ' → TermsIn D σ'
  | [], [], σ, σ', hσ, _, h => by simp [bindArgs] at h; subst h; exact hσ
  | x :: xs, t :: ts, σ, σ', hσ, ht, h => by
    simp only [bindArgs] at h
    cases hb : x.bindTo s σ t with
    | none => simp [hb] at h
    | some σ1 =>
      simp [hb] at h
      exact bindArgs_ok (bindTo_ok hσ (ht t (by simp)) hb) (fun u hu => ht u (by simp [hu])) h
  | [], _ :: _, _, _, _, _, h => by simp [bindArgs] at h
  | _ :: _, [], _, _, _, _, h => by simp [bindArgs] at h

/-! ### matchEl -/

structure VOK (D : List Term) (V : List Element) : Prop where
  el : ∀ e ∈ V, ∀ t ∈ elTerms e, t ∈ D
  sup : ∀ e ∈ V, ∀ y ∈ PS.supers V e.type, Term.ref y ∈ D

theorem matchEl_ok {D : List Term} {V : List Element} (hV : VOK D V) {s : Scope} {σ : Subst}
    (hσ : TermsIn D σ) {m : DMatch} {e : Element} (he : e ∈ V) {σ' : Subst}
    (h : σ' ∈ matchEl V s σ m e) : TermsIn D σ' := by
  have hid : Term.ref e.id ∈ D := hV.el e he _ (by simp [elTerms])
  have hhome : Term.ref e.home ∈ D := hV.el e he _ (by simp [elTerms])
  have hty : Term.ref e.type ∈ D := hV.el e he _ (by simp [elTerms])
  unfold matchEl at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i σ1 hb
    have h1 : TermsIn D σ1 := by
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨a, hi, b, hh, hl⟩ := hb
      have ha := optBind_ok hσ hid hi
      have hb' := optBind_ok ha hhome hh
      revert hl
      cases hlk : e.link with
      | none => intro hl; split at hl <;> simp_all
      | some p =>
        obtain ⟨sub, ob⟩ := p
        intro hl
        simp only [Option.bind_eq_some_iff] at hl
        obtain ⟨c, hs, hc⟩ := hl
        have hc' := optBind_ok hb' (hV.el e he _ (by simp [elTerms, hlk])) hs
        exact optBind_ok hc' (hV.el e he _ (by simp [elTerms, hlk])) hc
    split at h
    · split at h
      · simp at h; subst h; exact h1
      · simp [List.mem_filterMap] at h
        obtain ⟨t, ht, hbt⟩ := h
        exact bindTo_ok h1 (hV.sup e he t ht) hbt
    · cases ho : optBind s σ1 m.ty (.ref e.type) with
      | none => simp [ho] at h
      | some a => simp [ho] at h; subst h; exact optBind_ok h1 hty ho

/-! ### the evaluator -/

structure EOK (D : List Term) (E : Env) : Prop where
  v : VOK D E.V
  dom : ∀ t ∈ E.dom, t ∈ D
  pos : ∀ f ∈ E.pos, ∀ t ∈ f.2.2, t ∈ D
  neg : ∀ f ∈ E.neg, ∀ t ∈ f.2.2, t ∈ D

theorem cmpLit_ok {D : List Term} {s : Scope} {σ : Subst} (hσ : TermsIn D σ) (hs : ScopeOK D s)
    {op : CmpOp} {a b : DTerm} (ha : ∀ u ∈ a.consts, u ∈ D) (hb : ∀ u ∈ b.consts, u ∈ D)
    {σ' : Subst} (h : σ' ∈ cmpLit s σ op a b) : TermsIn D σ' := by
  unfold cmpLit at h
  split at h
  · rename_i x y hx hy
    split at h
    · simp at h; subst h; exact hσ
    · simp at h
  · rename_i x hx hy
    split at h
    · rename_i w
      simp at h; subst h; exact termsIn_set hσ (get_mem hσ hs ha hx)
    · simp at h
  · rename_i y hx hy
    split at h
    · rename_i w
      simp at h; subst h; exact termsIn_set hσ (get_mem hσ hs hb hy)
    · simp at h
  · simp at h

theorem termCands_ok {D : List Term} {E : Env} (hE : EOK D E) {s : Scope} {σ : Subst}
    (hσ : TermsIn D σ) (hs : ScopeOK D s) {x : DTerm} (hx : ∀ u ∈ x.consts, u ∈ D)
    {t : Term} {σ' : Subst} (h : (t, σ') ∈ termCands E s σ x) : t ∈ D ∧ TermsIn D σ' := by
  unfold termCands at h
  split at h
  · rename_i u hu
    simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨get_mem hσ hs hx hu, hσ⟩
  · simp [List.mem_map] at h
    obtain ⟨u, hu, rfl, rfl⟩ := h
    exact ⟨hE.dom u hu, termsIn_set hσ (hE.dom u hu)⟩
  · simp at h

theorem evalOf_ok {D : List Term} {E : Env} (hE : EOK D E) {s : Scope} {σ : Subst}
    (hσ : TermsIn D σ) (hs : ScopeOK D s) {args : List DTerm} (hc : ∀ x ∈ args, ∀ u ∈ x.consts, u ∈ D)
    {σ' : Subst} (h : σ' ∈ evalOf E s σ args) : TermsIn D σ' := by
  unfold evalOf at h
  split at h
  · rename_i sc x t
    simp only [List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨⟨s', σ1⟩, hs1, ⟨xt, σ2⟩, hx2, ⟨tt, σ3⟩, ht3, hres⟩ := h
    have hsc : ∀ u ∈ sc.consts, u ∈ D := hc sc (by simp)
    have hxc : ∀ u ∈ x.consts, u ∈ D := hc x (by simp)
    have htc : ∀ u ∈ t.consts, u ∈ D := hc t (by simp)
    have h1 : TermsIn D σ1 := by
      revert hs1
      cases sc with
      | here => intro hs1; simp at hs1; obtain ⟨_, rfl⟩ := hs1; exact hσ
      | var i | ref i | val i =>
        all_goals
          simp only [List.mem_filterMap]
          rintro ⟨⟨u, σ'⟩, hu, hr⟩
          have := termCands_ok hE hσ hs hsc hu
          cases u <;> simp at hr
          all_goals (obtain ⟨_, rfl⟩ := hr; exact this.2)
    have h2 := (termCands_ok hE h1 hs hxc hx2).2
    have h3 := (termCands_ok hE h2 hs htc ht3).2
    dsimp only at hres
    cases tt with
    | val v => simp at hres
    | ref ty =>
      dsimp only at hres
      split at hres
      · simp at hres; subst hres; exact h3
      · simp at hres
  · simp at h

theorem scopeOf_ok {D : List Term} {s : Scope} {σ : Subst} (hσ : TermsIn D σ) (hs : ScopeOK D s)
    {m : DTerm} (hm : ∀ u ∈ m.consts, u ∈ D) {s' : Scope} (h : scopeOf s σ m = some s') : ScopeOK D s' := by
  cases m with
  | here => simp [scopeOf] at h; subst h; exact hs
  | ref x => simp [scopeOf] at h; subst h; exact hm _ (by simp [DTerm.consts])
  | val v => simp [scopeOf] at h
  | var i =>
    simp only [scopeOf] at h
    split at h
    · rename_i x hx
      simp at h; subst h; exact hσ i _ hx
    · simp at h

theorem factsV_mem {V : List Element} {s : Scope} {m : DMatch} {e : Element}
    (h : e ∈ factsV V s m) : e ∈ V := (List.mem_filter.1 h).1

mutual
theorem evalLit_ok {D : List Term} {E : Env} (hE : EOK D E) (inNeg : Bool) {s : Scope}
    (hs : ScopeOK D s) {σ : Subst} (hσ : TermsIn D σ) : ∀ (l : Lit), (∀ u ∈ Lit.consts l, u ∈ D) →
    ∀ σ' ∈ evalLit E inNeg s σ l, TermsIn D σ'
  | .match_ m, _, σ', h => by
    simp only [evalLit, List.mem_flatMap] at h
    obtain ⟨e, he, hm⟩ := h
    exact matchEl_ok hE.v hσ (factsV_mem he) hm
  | .call p args, hc, σ', h => by
    simp only [evalLit] at h
    split at h
    · exact evalOf_ok hE hσ hs (fun x hx u hu => hc u (by simp [Lit.consts]; exact ⟨x, hx, hu⟩)) h
    · simp only [List.mem_filterMap, List.mem_filter] at h
      obtain ⟨f, ⟨hf, _⟩, hb⟩ := h
      refine bindArgs_ok hσ ?_ hb
      cases inNeg
      · exact hE.pos f (by simpa using hf)
      · exact hE.neg f (by simpa using hf)
  | .neg body, _, σ', h => by
    simp only [evalLit] at h
    split at h
    · simp at h; subst h; exact hσ
    · simp at h
  | .or l r, hc, σ', h => by
    simp only [evalLit, List.mem_append] at h
    rcases h with h | h
    · exact evalLits_ok hE inNeg hs hσ l (fun u hu => hc u (by simp [Lit.consts]; exact Or.inl hu)) σ' h
    · exact evalLits_ok hE inNeg hs hσ r (fun u hu => hc u (by simp [Lit.consts]; exact Or.inr hu)) σ' h
  | .cmp op a b, hc, σ', h => by
    simp only [evalLit] at h
    exact cmpLit_ok hσ hs (fun u hu => hc u (by simp [Lit.consts]; exact Or.inl hu))
      (fun u hu => hc u (by simp [Lit.consts]; exact Or.inr hu)) h
  | .scoped m body, hc, σ', h => by
    simp only [evalLit] at h
    split at h
    · rename_i s' hs'
      split at h
      · exact evalLits_ok hE inNeg (scopeOf_ok hσ hs (fun u hu => hc u (by simp [Lit.consts]; exact Or.inl hu)) hs')
          hσ body (fun u hu => hc u (by simp [Lit.consts]; exact Or.inr hu)) σ' h
      · simp at h
    · simp at h
theorem evalLits_ok {D : List Term} {E : Env} (hE : EOK D E) (inNeg : Bool) {s : Scope}
    (hs : ScopeOK D s) {σ : Subst} (hσ : TermsIn D σ) : ∀ (ls : List Lit), (∀ u ∈ Lit.constsL ls, u ∈ D) →
    ∀ σ' ∈ evalLits E inNeg s σ ls, TermsIn D σ'
  | [], _, σ', h => by simp [evalLits] at h; subst h; exact hσ
  | l :: ls, hc, σ', h => by
    simp only [evalLits, List.mem_flatMap] at h
    obtain ⟨σ1, h1, h2⟩ := h
    exact evalLits_ok hE inNeg hs (evalLit_ok hE inNeg hs hσ l (fun u hu => hc u (by simp [Lit.constsL]; exact Or.inl hu)) σ1 h1)
      ls (fun u hu => hc u (by simp [Lit.constsL]; exact Or.inr hu)) σ' h2
end

/-! ### supers, scopes, facts -/

theorem foldl_dedup_mem (l : List Id) : ∀ (acc : List Id) (y : Id),
    y ∈ l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc → y ∈ acc ∨ y ∈ l := by
  induction l with
  | nil => intro acc y h; exact Or.inl h
  | cons x xs ih =>
    intro acc y h
    simp only [List.foldl_cons] at h
    split at h
    · rcases ih _ _ h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · rcases ih _ _ h with h | h
      · simp at h
        rcases h with h | h
        · exact Or.inl h
        · subst h; exact Or.inr (by simp)
      · exact Or.inr (by simp [h])

theorem dedupIds_mem {l : List Id} {y : Id} (h : y ∈ dedupIds l) : y ∈ l := by
  rcases foldl_dedup_mem l [] y h with h | h
  · simp at h
  · exact h

theorem reachFrom_mem (es : List (Id × Id)) : ∀ (n : Nat) (fr seen : List Id) (y : Id),
    y ∈ PS.reachFrom es n fr seen → y ∈ seen ∨ ∃ p ∈ es, p.2 = y := by
  intro n
  induction n with
  | zero => intro fr seen y h; exact Or.inl (by simpa [PS.reachFrom] using h)
  | succ n ih =>
    intro fr seen y h
    simp only [PS.reachFrom] at h
    split at h
    · exact Or.inl h
    · rcases ih _ _ y h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · right
          have := dedupIds_mem h
          simp [List.mem_map] at this
          obtain ⟨a, hp, _⟩ := this
          exact ⟨(a, y), hp, rfl⟩
      · exact Or.inr h

theorem supers_ref {V : List Element} {x y : Id} (h : y ∈ PS.supers V x) :
    y = x ∨ ∃ e ∈ V, e.link.isSome ∧ ∃ s, e.link = some (s, Term.ref y) := by
  unfold PS.supers at h
  rcases reachFrom_mem _ _ _ _ _ h with h | h
  · simp at h; exact Or.inl h
  · right
    obtain ⟨p, hp, rfl⟩ := h
    simp only [PS.subOfEdges, List.mem_filterMap] at hp
    obtain ⟨e, he, hpe⟩ := hp
    split at hpe
    · split at hpe
      · rename_i s o hl
        simp at hpe; subst hpe
        exact ⟨e, he, by simp [hl], s, hl⟩
      · simp at hpe
    · simp at hpe

theorem vok_of_el {D : List Term} {V : List Element} (hel : ∀ e ∈ V, ∀ t ∈ elTerms e, t ∈ D) : VOK D V where
  el := hel
  sup := by
    intro e he y hy
    rcases supers_ref hy with rfl | ⟨e', he', _, s, hl⟩
    · exact hel e he _ (by simp [elTerms])
    · exact hel e' he' _ (by simp [elTerms, hl])

theorem isContext_mem {V : List Element} {m : Id} (h : PS.isContext V m = true) : ∃ e ∈ V, e.id = m := by
  unfold PS.isContext at h
  cases ht : PS.typeOf V m with
  | none => simp [ht] at h
  | some t =>
    simp only [PS.typeOf, PS.find, Option.map_eq_some_iff] at ht
    obtain ⟨e, he, _⟩ := ht
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩

theorem scopeOK_of_isContext {D : List Term} {V : List Element}
    (hel : ∀ e ∈ V, ∀ t ∈ elTerms e, t ∈ D) {s : Scope} (h : isContextB V s = true) : ScopeOK D s := by
  cases s with
  | all => trivial
  | ctx m =>
    obtain ⟨e, he, rfl⟩ := isContext_mem h
    exact hel e he _ (by simp [elTerms])

/-! ### demand -/

mutual
theorem demands_ctx {V : List Element} {keep : Scope → Bool} (hk : ∀ x, keep x = true → isContextB V x = true)
    {vars : List Scope} (hv : ∀ x ∈ vars, keep x = true) {s : Scope} (hs : isContextB V s = true) :
    ∀ (l : Lit) (d : Scope × Id), d ∈ Lit.demands keep vars s l → isContextB V d.1 = true
  | .match_ _, d, h => by simp [Lit.demands] at h
  | .cmp _ _ _, d, h => by simp [Lit.demands] at h
  | .call p _, d, h => by
    simp only [Lit.demands] at h
    split at h
    · simp at h
    · simp at h; subst h; exact hs
  | .neg b, d, h => demandsL_ctx hk hv hs b d h
  | .or l r, d, h => by
    simp only [Lit.demands, List.mem_append] at h
    rcases h with h | h
    · exact demandsL_ctx hk hv hs l d h
    · exact demandsL_ctx hk hv hs r d h
  | .scoped m b, d, h => by
    simp only [Lit.demands, List.mem_flatMap, List.mem_filter] at h
    obtain ⟨s', ⟨_, hs'⟩, hd⟩ := h
    exact demandsL_ctx hk hv (hk _ hs') b d hd
theorem demandsL_ctx {V : List Element} {keep : Scope → Bool} (hk : ∀ x, keep x = true → isContextB V x = true)
    {vars : List Scope} (hv : ∀ x ∈ vars, keep x = true) {s : Scope} (hs : isContextB V s = true) :
    ∀ (ls : List Lit) (d : Scope × Id), d ∈ Lit.demandsL keep vars s ls → isContextB V d.1 = true
  | [], d, h => by simp [Lit.demandsL] at h
  | l :: ls, d, h => by
    simp only [Lit.demandsL, List.mem_append] at h
    rcases h with h | h
    · exact demands_ctx hk hv hs l d h
    · exact demandsL_ctx hk hv hs ls d h
end

theorem demandClose_ctx {V : List Element} (P : List DClause) {keep : Scope → Bool}
    (hk : ∀ x, keep x = true → isContextB V x = true) {vars : List Scope} (hv : ∀ x ∈ vars, keep x = true) :
    ∀ (n : Nat) (D : List (Scope × Id)), (∀ d ∈ D, isContextB V d.1 = true) →
      ∀ d ∈ demandClose P keep vars n D, isContextB V d.1 = true := by
  intro n
  induction n with
  | zero => intro D hD d hd; exact hD d (by simpa [demandClose] using hd)
  | succ n ih =>
    intro D hD d hd
    simp only [demandClose] at hd
    split at hd
    · exact hD d hd
    · refine ih _ ?_ d hd
      intro d' hd'
      rw [List.mem_eraseDups, List.mem_append] at hd'
      rcases hd' with hd' | hd'
      · exact hD d' hd'
      · simp only [List.mem_flatMap] at hd'
        obtain ⟨⟨s, p⟩, hsp, c, hc, hdd⟩ := hd'
        exact demandsL_ctx hk hv (hD _ hsp) c.body d' hdd

theorem demanded_ctx (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause)
    (hs : isContextB (view g a) s = true) : ∀ d ∈ demanded P g a s goal, isContextB (view g a) d.1 = true := by
  unfold demanded
  dsimp only
  have hk : ∀ x, isContextB (view g a) x = true → isContextB (view g a) x = true := fun _ h => h
  have hv : ∀ x ∈ (scopeUniverse (view g a)).tail, isContextB (view g a) x = true := by
    intro x hx
    simp only [scopeUniverse, List.tail_cons, List.mem_map, List.mem_eraseDups, List.mem_filter] at hx
    obtain ⟨m, ⟨e, ⟨he, hc⟩, rfl⟩, rfl⟩ := hx
    · simpa [isContextB] using hc
  refine demandClose_ctx P hk hv _ _ ?_
  intro d hd
  rw [List.mem_eraseDups] at hd
  exact demandsL_ctx hk hv hs _ d hd

/-! ### facts -/

def FactsIn (D : List Term) (F : FactSet) : Prop :=
  ∀ f ∈ F, ScopeOK D f.1 ∧ ∀ t ∈ f.2.2, t ∈ D

theorem mem_normFacts {F : FactSet} {f} : f ∈ normFacts F ↔ f ∈ F := by
  simp [normFacts, List.mem_eraseDups, List.mem_mergeSort]

theorem factsIn_norm {D F} (h : FactsIn D F) : FactsIn D (normFacts F) :=
  fun f hf => h f (mem_normFacts.1 hf)

theorem factsIn_append {D F G} (hF : FactsIn D F) (hG : FactsIn D G) : FactsIn D (F ++ G) := by
  intro f hf
  rcases List.mem_append.1 hf with h | h
  · exact hF f h
  · exact hG f h

theorem mapM_get_mem {D : List Term} {s : Scope} {σ : Subst} (hσ : TermsIn D σ) (hs : ScopeOK D s) :
    ∀ {args : List DTerm} {ts : List Term}, (∀ x ∈ args, ∀ u ∈ x.consts, u ∈ D) →
      args.mapM (·.get s σ) = some ts → ∀ t ∈ ts, t ∈ D
  | [], ts, _, h => by simp at h; subst h; simp
  | x :: xs, ts, hc, h => by
    simp only [List.mapM_cons] at h
    cases hx : x.get s σ with
    | none => simp [hx] at h
    | some t =>
      cases hr : xs.mapM (·.get s σ) with
      | none => simp [hx, hr] at h
      | some ts' =>
        simp [hx, hr] at h; subst h
        intro u hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact get_mem hσ hs (hc x (by simp)) hx
        · exact mapM_get_mem hσ hs (fun y hy => hc y (by simp [hy])) hr u hu

theorem evalClause_ok {D : List Term} {E : Env} (hE : EOK D E) {s : Scope} (hs : ScopeOK D s) {c : DClause}
    (hc : ∀ u ∈ DClause.consts c, u ∈ D) {ts : List Term} (h : ts ∈ evalClause E s c) : ∀ t ∈ ts, t ∈ D := by
  simp only [evalClause, List.mem_filterMap] at h
  obtain ⟨σ, hσ, hm⟩ := h
  have hb : ∀ u ∈ Lit.constsL c.body, u ∈ D := fun u hu => hc u (by simp [DClause.consts, hu])
  have ha : ∀ x ∈ c.args, ∀ u ∈ x.consts, u ∈ D := fun x hx u hu =>
    hc u (by simp only [DClause.consts, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨x, hx, hu⟩)
  have h0 : TermsIn D (fun _ => none) := by intro i t h; simp at h
  exact mapM_get_mem (evalLits_ok hE false hs h0 c.body hb σ hσ) hs ha hm

theorem tpOn_ok {D : List Term} {P : List DClause} {V : List Element} {dom : List Term}
    {Ds : List (Scope × Id)} {lower I : FactSet} (hE : EOK D ⟨V, dom, I, lower⟩)
    (hDs : ∀ d ∈ Ds, ScopeOK D d.1) (hP : ∀ c ∈ P, ∀ u ∈ DClause.consts c, u ∈ D) :
    FactsIn D (tpOn P V dom Ds lower I) := by
  intro f hf
  simp only [tpOn, List.mem_flatMap, List.mem_map, List.mem_filter] at hf
  obtain ⟨⟨s, p⟩, hd, c, ⟨hc, _⟩, ts, hts, rfl⟩ := hf
  exact ⟨hDs _ hd, evalClause_ok hE (hDs _ hd) (hP c hc) hts⟩

theorem iter_ok {D : List Term} (f : FactSet → FactSet) (hf : ∀ J, FactsIn D J → FactsIn D (f J)) :
    ∀ (n : Nat) (J : FactSet), FactsIn D J → FactsIn D (iter f n J) := by
  intro n
  induction n with
  | zero => intro J hJ; exact hJ
  | succ n ih =>
    intro J hJ
    simp only [iter]
    split
    · exact hJ
    · exact ih _ (factsIn_norm (factsIn_append hJ (hf J hJ)))

theorem naiveWith_ok (P : List DClause) (g : Graph) (a : AsOf) (Ds : List (Scope × Id)) (fuel : Nat)
    {D : List Term} (hel : ∀ e ∈ view g a, ∀ t ∈ elTerms e, t ∈ D)
    (hdom : ∀ t ∈ adom P (view g a), t ∈ D)
    (hDs : ∀ d ∈ Ds, ScopeOK D d.1) (hP : ∀ c ∈ P, ∀ u ∈ DClause.consts c, u ∈ D) :
    FactsIn D (naiveWith P g a Ds fuel) := by
  unfold naiveWith
  split
  · intro f hf; simp at hf
  · rename_i S _
    have key : ∀ (S : List (List (List Id))) (lower : FactSet), FactsIn D lower →
        FactsIn D (S.foldl (fun lower st =>
          let ps := st.flatten
          normFacts (lower ++ iter (fun J => tpOn (clausesOn ps P) (view g a) (adom P (view g a))
            (pairsOn ps Ds) lower (lower ++ J)) fuel [])) lower) := by
      intro S
      induction S with
      | nil => intro lower h; exact h
      | cons st S ih =>
        intro lower hl
        simp only [List.foldl_cons]
        apply ih
        apply factsIn_norm
        apply factsIn_append hl
        apply iter_ok
        · intro J hJ
          apply tpOn_ok
          · exact ⟨vok_of_el hel, hdom, fun f hf t ht => by
              rcases List.mem_append.1 hf with h | h
              · exact (hl f h).2 t ht
              · exact (hJ f h).2 t ht, fun f hf t ht => (hl f hf).2 t ht⟩
          · intro d hd; exact hDs d (List.mem_filter.1 hd).1
          · intro c hc; exact hP c (List.mem_filter.1 hc).1
        · intro f hf; simp at hf
    exact key S [] (by intro f hf; simp at hf)

theorem answers_adom_aux (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause) (ts : List Term) :
    ts ∈ answers P g a s goal → ∀ t ∈ ts, t ∈ adom (goal :: P) (view g a) := by
  intro h
  unfold answers at h
  split at h
  · rename_i hs
    have hmem : ts ∈ evalClause ⟨view g a, adom P (view g a), naive P g a (demanded P g a s goal),
        naive P g a (demanded P g a s goal)⟩ s goal := by
      simpa [normTuples, List.mem_eraseDups, List.mem_mergeSort] using h
    have hel : ∀ e ∈ view g a, ∀ t ∈ elTerms e, t ∈ adom (goal :: P) (view g a) := by
      intro e he t ht
      simp only [adom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨e, he, ht⟩
    have hdom : ∀ t ∈ adom P (view g a), t ∈ adom (goal :: P) (view g a) := by
      intro t ht
      simp only [adom, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at ht ⊢
      rcases ht with h | ⟨c, hc, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc, h⟩
    have hP : ∀ c ∈ goal :: P, ∀ u ∈ DClause.consts c, u ∈ adom (goal :: P) (view g a) := by
      intro c hc u hu
      simp only [adom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨c, hc, hu⟩
    have hDs : ∀ d ∈ demanded P g a s goal, ScopeOK (adom (goal :: P) (view g a)) d.1 :=
      fun d hd => scopeOK_of_isContext hel (demanded_ctx P g a s goal hs d hd)
    have hM : FactsIn (adom (goal :: P) (view g a)) (naive P g a (demanded P g a s goal)) :=
      naiveWith_ok P g a _ _ hel hdom hDs (fun c hc => hP c (List.mem_cons_of_mem _ hc))
    exact evalClause_ok ⟨vok_of_el hel, hdom, fun f hf t ht => (hM f hf).2 t ht,
      fun f hf t ht => (hM f hf).2 t ht⟩ (scopeOK_of_isContext hel hs) (hP goal (by simp)) hmem
  · simp at h

end AdomProof

/-! ### Proof of `naive_fuel_enough`: the fuel is more than the number of possible facts -/

namespace FuelProof
open AdomProof

/-- All tuples of length `n` over `A`. -/
def tuples (A : List Term) : Nat → List (List Term)
  | 0 => [[]]
  | n + 1 => A.flatMap fun a => (tuples A n).map (a :: ·)

theorem mem_tuples (A : List Term) : ∀ (n : Nat) (ts : List Term), ts ∈ tuples A n ↔ ts.length = n ∧ ∀ t ∈ ts, t ∈ A
  | 0, ts => by
    cases ts <;> simp [tuples]
  | n + 1, ts => by
    cases ts with
    | nil => simp [tuples]
    | cons t ts =>
      simp only [tuples, List.mem_flatMap, List.mem_map, mem_tuples A n, List.cons.injEq, List.length_cons,
        Nat.add_right_cancel_iff, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨a, ha, ts', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h1, ha, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨t, h2, ts, ⟨h1, h3⟩, rfl, rfl⟩

theorem sum_const {α : Type} (A : List α) (c : Nat) : (A.map fun _ => c).sum = A.length * c := by
  induction A with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem length_tuples (A : List Term) : ∀ n, (tuples A n).length = A.length ^ n
  | 0 => by simp [tuples]
  | n + 1 => by
    simp only [tuples, List.length_flatMap, List.length_map, length_tuples A n]
    rw [sum_const, Nat.pow_succ, Nat.mul_comm]

/-- The facts the pairs `Ds` can hold. -/
def space (P : List DClause) (A : List Term) (Ds : List (Scope × Id)) : FactSet :=
  Ds.flatMap fun d => (tuples A (arity P d.2)).map (d.1, d.2, ·)

theorem length_space (P : List DClause) (A : List Term) (Ds : List (Scope × Id)) :
    (space P A Ds).length = (Ds.map fun d => A.length ^ arity P d.2).sum := by
  simp only [space, List.length_flatMap, List.length_map, length_tuples]

theorem foldl_fuel (f : Scope × Id → Nat) (L : List (Scope × Id)) : ∀ m,
    L.foldl (fun n d => n + f d) m = m + (L.map f).sum := by
  induction L with
  | nil => intro m; simp
  | cons x xs ih => intro m; simp [ih, Nat.add_assoc]

theorem sum_filter_le (f : Scope × Id → Nat) (p : Scope × Id → Bool) (L : List (Scope × Id)) :
    ((L.filter p).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp [List.sum_cons] <;> omega

theorem space_le_fuel (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (ps : List Id) :
    (space P (adom P (view g a)) (pairsOn ps D)).length ≤ naiveFuel P g a D := by
  rw [length_space]
  unfold naiveFuel
  rw [foldl_fuel (fun d => (adom P (view g a)).length ^ arity P d.2) D 0]
  simpa [pairsOn] using sum_filter_le (fun d => (adom P (view g a)).length ^ arity P d.2) _ D


theorem nodup_normFacts (F : FactSet) : (normFacts F).Nodup := by
  unfold normFacts; exact Query.nodup_eraseDups _

theorem len_le_of_sub {α : Type} [DecidableEq α] {l m : List α} (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ m) :
    l.length ≤ m.length := List.Nodup.length_le_of_subset hl h

theorem iter_stable (f : FactSet → FactSet) (F : FactSet)
    (hf : ∀ J, (∀ x ∈ J, x ∈ F) → ∀ x ∈ f J, x ∈ F) :
    ∀ (n : Nat) (J : FactSet) (k : Nat), J.Nodup → (∀ x ∈ J, x ∈ F) → F.length ≤ J.length + n →
      iter f (n + k) J = iter f n J := by
  intro n
  induction n with
  | zero =>
    intro J k hJ hF hlen
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.zero_add, iter]
      have hsub : ∀ x ∈ normFacts (J ++ f J), x ∈ F := by
        intro x hx
        rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
        · exact hF x h
        · exact hf J hF x h
      have h1 := len_le_of_sub (nodup_normFacts (J ++ f J)) hsub
      have h2 : J.length ≤ (normFacts (J ++ f J)).length :=
        len_le_of_sub hJ (fun x hx => AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inl hx)))
      have : (normFacts (J ++ f J)).length = J.length := by omega
      simp [this]
  | succ n ih =>
    intro J k hJ hF hlen
    have e : n + 1 + k = (n + k) + 1 := by omega
    rw [e]
    simp only [iter]
    have hsub : ∀ x ∈ normFacts (J ++ f J), x ∈ F := by
      intro x hx
      rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
      · exact hF x h
      · exact hf J hF x h
    have h2 : J.length ≤ (normFacts (J ++ f J)).length :=
      len_le_of_sub hJ (fun x hx => AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inl hx)))
    split
    · rfl
    · rename_i hne
      exact ih _ k (nodup_normFacts _) hsub (by omega)


theorem mapM_length (s : Scope) (σ : Subst) : ∀ {args : List DTerm} {ts : List Term},
    args.mapM (·.get s σ) = some ts → ts.length = args.length
  | [], ts, h => by simp at h; subst h; rfl
  | x :: xs, ts, h => by
    simp only [List.mapM_cons] at h
    cases hx : x.get s σ with
    | none => simp [hx] at h
    | some t =>
      cases hr : xs.mapM (·.get s σ) with
      | none => simp [hx, hr] at h
      | some ts' =>
        simp [hx, hr] at h; subst h
        simp [mapM_length s σ hr]

theorem evalClause_length {E : Env} {s : Scope} {c : DClause} {ts : List Term}
    (h : ts ∈ evalClause E s c) : ts.length = c.args.length := by
  simp only [evalClause, List.mem_filterMap] at h
  obtain ⟨σ, _, hm⟩ := h
  exact mapM_length s σ hm

theorem arity_eq {P : List DClause} (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
    {c : DClause} (hc : c ∈ P) : arity P c.head = c.args.length := by
  unfold arity
  cases hf : P.find? (·.head = c.head) with
  | none =>
    have := List.find?_eq_none.1 hf c hc
    simp at this
  | some c0 =>
    have hc0 := List.mem_of_find?_eq_some hf
    have hh := List.find?_some hf
    simp at hh
    simp [h1 c0 hc0 c hc hh]

section
variable (P : List DClause) (g : Graph) (a : AsOf)

theorem step_facts {A : List Term} {Ds : List (Scope × Id)}
    (hel : ∀ e ∈ view g a, ∀ t ∈ elTerms e, t ∈ A)
    (hDs : ∀ d ∈ Ds, ScopeOK A d.1)
    (hP : ∀ c ∈ P, ∀ u ∈ DClause.consts c, u ∈ A) (ps : List Id) {lower : FactSet}
    (hl : FactsIn A lower) {J : FactSet} (hJ : FactsIn A J) :
    FactsIn A (tpOn (clausesOn ps P) (view g a) A Ds lower (lower ++ J)) := by
  apply tpOn_ok
  · exact ⟨vok_of_el hel, fun t ht => ht, fun f hf t ht => by
      rcases List.mem_append.1 hf with h | h
      · exact (hl f h).2 t ht
      · exact (hJ f h).2 t ht, fun f hf t ht => (hl f hf).2 t ht⟩
  · exact hDs
  · intro c hc; exact hP c (List.mem_filter.1 hc).1
end


theorem space_factsIn {A : List Term} {P : List DClause} {Ds : List (Scope × Id)}
    (hDs : ∀ d ∈ Ds, ScopeOK A d.1) : FactsIn A (space P A Ds) := by
  intro f hf
  simp only [space, List.mem_flatMap, List.mem_map, mem_tuples] at hf
  obtain ⟨d, hd, ts, ⟨_, hts⟩, rfl⟩ := hf
  exact ⟨hDs d hd, hts⟩

theorem step_sub_space (P : List DClause) (g : Graph) (a : AsOf) {A : List Term}
    (hA : A = adom P (view g a)) (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
    (hel : ∀ e ∈ view g a, ∀ t ∈ elTerms e, t ∈ A)
    (hP : ∀ c ∈ P, ∀ u ∈ DClause.consts c, u ∈ A) (ps : List Id) {Ds : List (Scope × Id)}
    (hDs : ∀ d ∈ Ds, ScopeOK A d.1) {lower : FactSet} (hl : FactsIn A lower)
    {J : FactSet} (hJ : ∀ x ∈ J, x ∈ space P A (pairsOn ps Ds)) :
    ∀ x ∈ tpOn (clausesOn ps P) (view g a) A (pairsOn ps Ds) lower (lower ++ J),
      x ∈ space P A (pairsOn ps Ds) := by
  have hDs' : ∀ d ∈ pairsOn ps Ds, ScopeOK A d.1 := fun d hd => hDs d (List.mem_filter.1 hd).1
  have hJf : FactsIn A J := fun f hf => space_factsIn hDs' f (hJ f hf)
  intro x hx
  have hfi := step_facts P g a hel hDs' hP ps hl hJf x hx
  simp only [tpOn, List.mem_flatMap, List.mem_map, List.mem_filter] at hx
  obtain ⟨⟨s, p⟩, hd, c, ⟨hc, hhead⟩, ts, hts, rfl⟩ := hx
  have hcP : c ∈ P := (List.mem_filter.1 hc).1
  have hlen := evalClause_length hts
  have har := arity_eq h1 hcP
  have hhp : c.head = p := by simpa using hhead
  simp only [space, List.mem_flatMap, List.mem_map, mem_tuples]
  refine ⟨(s, p), hd, ts, ⟨?_, hfi.2⟩, rfl⟩
  rw [← hhp, har]; exact hlen


theorem naive_fuel_enough_aux (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (k : Nat)
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
    (hD : ∀ d ∈ D, isContextB (view g a) d.1 = true) :
    naiveWith P g a D (naiveFuel P g a D + k) = naive P g a D := by
  have hel : ∀ e ∈ view g a, ∀ t ∈ elTerms e, t ∈ adom P (view g a) := by
    intro e he t ht
    simp only [adom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨e, he, ht⟩
  have hP : ∀ c ∈ P, ∀ u ∈ DClause.consts c, u ∈ adom P (view g a) := by
    intro c hc u hu
    simp only [adom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨c, hc, hu⟩
  have hDs : ∀ d ∈ D, ScopeOK (adom P (view g a)) d.1 := fun d hd => scopeOK_of_isContext hel (hD d hd)
  unfold naive naiveWith
  cases hs : stratify P with
  | error e => simp
  | ok S =>
    simp only []
    have key : ∀ (S : List (List (List Id))) (lower : FactSet), FactsIn (adom P (view g a)) lower →
        S.foldl (fun lower st =>
          let ps := st.flatten
          normFacts (lower ++ iter (fun J => tpOn (clausesOn ps P) (view g a) (adom P (view g a))
            (pairsOn ps D) lower (lower ++ J)) (naiveFuel P g a D + k) [])) lower =
        S.foldl (fun lower st =>
          let ps := st.flatten
          normFacts (lower ++ iter (fun J => tpOn (clausesOn ps P) (view g a) (adom P (view g a))
            (pairsOn ps D) lower (lower ++ J)) (naiveFuel P g a D) [])) lower := by
      intro S
      induction S with
      | nil => intro lower _; rfl
      | cons st S ih =>
        intro lower hl
        simp only [List.foldl_cons]
        have hst : iter (fun J => tpOn (clausesOn st.flatten P) (view g a) (adom P (view g a))
            (pairsOn st.flatten D) lower (lower ++ J)) (naiveFuel P g a D + k) [] =
            iter (fun J => tpOn (clausesOn st.flatten P) (view g a) (adom P (view g a))
            (pairsOn st.flatten D) lower (lower ++ J)) (naiveFuel P g a D) [] := by
          apply iter_stable _ (space P (adom P (view g a)) (pairsOn st.flatten D))
          · intro J hJ
            exact step_sub_space P g a rfl h1 hel hP st.flatten hDs hl hJ
          · exact List.nodup_nil
          · intro x hx; simp at hx
          · simpa using space_le_fuel P g a D st.flatten
        rw [hst]
        apply ih
        apply factsIn_norm
        apply factsIn_append hl
        apply iter_ok
        · intro J hJ
          exact step_facts P g a hel (fun d hd => hDs d (List.mem_filter.1 hd).1) hP _ hl hJ
        · intro f hf; simp at hf
    exact key S [] (by intro f hf; simp at hf)

end FuelProof

/-- The fuel bound is never reached before the fixpoint: more fuel changes
nothing (when every predicate has one arity, over demanded pairs in Contexts). -/
-- @tg: verifies:: [[openspec:reasoning#Naive evaluator in the reference]] {level: proof}
theorem naive_fuel_enough (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (k : Nat) :
    (∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length) →
    (∀ d ∈ D, isContextB (view g a) d.1 = true) →
    naiveWith P g a D (naiveFuel P g a D + k) = naive P g a D :=
  fun h1 hD => FuelProof.naive_fuel_enough_aux P g a D k h1 hD

/-! ### Proof of `naive_isPerfect`: each stratum's iteration is its least closed fact set -/

namespace PerfProof
open AdomProof FuelProof

theorem tpOn_mono (P : List DClause) (V : List Element) (dom : List Term) (Ds : List (Scope × Id))
    (lower I J : FactSet) (h : FSub I J) : FSub (tpOn P V dom Ds lower I) (tpOn P V dom Ds lower J) := by
  intro f hf
  simp only [tpOn, List.mem_flatMap, List.mem_map] at hf ⊢
  obtain ⟨⟨s, p⟩, hD, c, hc, t, ht, rfl⟩ := hf
  refine ⟨⟨s, p⟩, hD, c, hc, t, ?_, rfl⟩
  unfold evalClause at ht ⊢
  rw [List.mem_filterMap] at ht ⊢
  obtain ⟨σ, hσ, hm⟩ := ht
  exact ⟨σ, evalLits_mono ⟨V, dom, I, lower⟩ J h s _ _ _ hσ, hm⟩

theorem sup_of_len {α : Type} [DecidableEq α] (J L : List α) (hJ : J.Nodup) (hsub : ∀ x ∈ J, x ∈ L)
    (hL : L.Nodup) (hlen : L.length ≤ J.length) : ∀ y ∈ L, y ∈ J := by
  intro y hy
  refine Classical.byContradiction fun hn => ?_
  have hsub' : ∀ z ∈ y :: J, z ∈ L := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | h
    · exact hy
    · exact hsub z h
  have := List.Nodup.length_le_of_subset (List.nodup_cons.2 ⟨hn, hJ⟩) hsub'
  simp at this; omega

theorem iter_least (f : FactSet → FactSet) (K : FactSet) (hmono : ∀ J J', FSub J J' → FSub (f J) (f J'))
    (hK : FSub (f K) K) : ∀ (n : Nat) (J : FactSet), FSub J K → FSub (iter f n J) K := by
  intro n
  induction n with
  | zero => intro J hJ; exact hJ
  | succ n ih =>
    intro J hJ
    simp only [iter]
    split
    · exact hJ
    · apply ih
      intro x hx
      rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
      · exact hJ x h
      · exact hK x (hmono J K hJ x h)

theorem iter_fixed (f : FactSet → FactSet) (F : FactSet)
    (hf : ∀ J, (∀ x ∈ J, x ∈ F) → ∀ x ∈ f J, x ∈ F) :
    ∀ (n : Nat) (J : FactSet), J.Nodup → (∀ x ∈ J, x ∈ F) → F.length ≤ J.length + n →
      FSub (f (iter f n J)) (iter f n J) := by
  intro n
  induction n with
  | zero =>
    intro J hJ hF hlen x hx
    simp only [iter] at hx ⊢
    have hsub : ∀ x ∈ normFacts (J ++ f J), x ∈ F := by
      intro x hx
      rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
      · exact hF x h
      · exact hf J hF x h
    have h1 := List.Nodup.length_le_of_subset (nodup_normFacts (J ++ f J)) hsub
    have h2 : (normFacts (J ++ f J)).length = J.length := by
      have := List.Nodup.length_le_of_subset hJ
        (fun x hx => AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inl hx)) : ∀ x ∈ J, x ∈ normFacts (J ++ f J))
      omega
    have hsup := sup_of_len J (normFacts (J ++ f J)) hJ (fun x hx => AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inl hx))) (nodup_normFacts (J ++ f J)) (by omega)
    exact hsup x (AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inr hx)))
  | succ n ih =>
    intro J hJ hF hlen
    simp only [iter]
    have hsub : ∀ x ∈ normFacts (J ++ f J), x ∈ F := by
      intro x hx
      rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
      · exact hF x h
      · exact hf J hF x h
    have h2 : J.length ≤ (normFacts (J ++ f J)).length :=
      List.Nodup.length_le_of_subset hJ (fun x hx => AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inl hx)))
    split
    · rename_i heq
      intro x hx
      have hsup := sup_of_len J (normFacts (J ++ f J)) hJ (fun x hx => AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inl hx))) (nodup_normFacts (J ++ f J)) (by omega)
      exact hsup x (AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inr hx)))
    · rename_i hne
      exact ih _ (nodup_normFacts _) hsub (by omega)


theorem strata_disjoint (P : List DClause) (S : List (List (List Id))) (h : stratify P = .ok S) :
    S.Pairwise (fun st st' => ∀ p, p ∈ st.flatten → p ∈ st'.flatten → False) := by
  obtain ⟨hS, _⟩ := stratify_ok_data P S h
  obtain ⟨lv, order, hord, hlv, hshape⟩ := strataOf_shape (compsOf P) (edges P)
  rw [hshape] at hS
  subst hS
  apply List.Pairwise.filter
  apply List.Pairwise.map (R := fun l l' : Nat => l < l')
  · intro l l' hll p h1 h2
    simp only [List.mem_flatten, List.mem_map, List.mem_filter, beq_iff_eq] at h1 h2
    obtain ⟨st1, ⟨i, ⟨hi, hli⟩, rfl⟩, hp1⟩ := h1
    obtain ⟨st2, ⟨j, ⟨hj, hlj⟩, rfl⟩, hp2⟩ := h2
    have hi' := (hord i).1 hi
    have hj' := (hord j).1 hj
    rw [getD_of_lt _ _ hi'] at hp1
    rw [getD_of_lt _ _ hj'] at hp2
    have := (sccs_facts P).dis i j hi' hj' p hp1 hp2
    subst this
    omega
  · exact List.pairwise_lt_range


theorem iter_sub (f : FactSet → FactSet) (F : FactSet)
    (hf : ∀ J, (∀ x ∈ J, x ∈ F) → ∀ x ∈ f J, x ∈ F) :
    ∀ (n : Nat) (J : FactSet), (∀ x ∈ J, x ∈ F) → ∀ x ∈ iter f n J, x ∈ F := by
  intro n
  induction n with
  | zero => intro J hJ; exact hJ
  | succ n ih =>
    intro J hJ
    simp only [iter]
    split
    · exact hJ
    · apply ih
      intro x hx
      rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
      · exact hJ x h
      · exact hf J hJ x h

/-- One stratum of the naive evaluator. -/
def stageF (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (fuel : Nat) (lower : FactSet) (st : List (List Id)) : FactSet :=
  normFacts (lower ++ iter (fun J => tpOn (clausesOn st.flatten P) (view g a) (adom P (view g a))
    (pairsOn st.flatten (D)) lower (lower ++ J)) fuel [])

theorem allPairs_ctx (P : List DClause) (V : List Element) : ∀ d ∈ allPairs P V, isContextB V d.1 = true := by
  intro d hd
  simp only [allPairs, List.mem_flatMap, List.mem_map] at hd
  obtain ⟨s, hs, y, _, rfl⟩ := hd
  simp only [scopeUniverse, List.mem_cons, List.mem_map, List.mem_eraseDups, List.mem_filter] at hs
  rcases hs with rfl | ⟨m, ⟨e, ⟨he, hc⟩, rfl⟩, rfl⟩
  · rfl
  · simpa [isContextB] using hc


section Seq
variable (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (S : List (List (List Id))) (fuel : Nat)

def Rk (k : Nat) : FactSet := (S.take k).foldl (stageF P g a D fuel) []

def stepJ (lower : FactSet) (ps : List Id) : FactSet → FactSet :=
  fun J => tpOn (clausesOn ps P) (view g a) (adom P (view g a)) (pairsOn ps (D)) lower (lower ++ J)

def Jk (k : Nat) : FactSet := iter (stepJ P g a D (Rk P g a D S fuel k) (S.getD k []).flatten) fuel []

theorem R_succ {k : Nat} (hk : k < S.length) :
    Rk P g a D S fuel (k + 1) = normFacts (Rk P g a D S fuel k ++ Jk P g a D S fuel k) := by
  unfold Rk Jk
  rw [List.take_add_one, List.getElem?_eq_getElem hk, getD_of_lt _ _ hk]
  simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem R_zero : Rk P g a D S fuel 0 = [] := by simp [Rk]

end Seq


section Inv
variable (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (S : List (List (List Id)))
  (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
  (hD : ∀ d ∈ D, isContextB (view g a) d.1 = true)

theorem setup_el : ∀ e ∈ view g a, ∀ t ∈ elTerms e, t ∈ adom P (view g a) := by
  intro e he t ht
  simp only [adom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  exact Or.inl ⟨e, he, ht⟩

theorem setup_P : ∀ c ∈ P, ∀ u ∈ DClause.consts c, u ∈ adom P (view g a) := by
  intro c hc u hu
  simp only [adom, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨c, hc, hu⟩

include hD in
theorem setup_Ds : ∀ d ∈ D, ScopeOK (adom P (view g a)) d.1 :=
  fun d hd => scopeOK_of_isContext (setup_el P g a) (hD d hd)

include h1 hD in
theorem Jk_sub {k : Nat} (hl : FactsIn (adom P (view g a)) (Rk P g a D S (naiveFuel P g a (D)) k)) :
    ∀ x ∈ Jk P g a D S (naiveFuel P g a (D)) k,
      x ∈ space P (adom P (view g a)) (pairsOn (S.getD k []).flatten (D)) := by
  unfold Jk
  apply iter_sub _ _ _ _ _ (by intro x hx; simp at hx)
  intro J hJ
  exact step_sub_space P g a rfl h1 (setup_el P g a) (setup_P P g a) _ (setup_Ds P g a D hD) hl hJ

include h1 hD in
theorem Jk_closed {k : Nat} (hl : FactsIn (adom P (view g a)) (Rk P g a D S (naiveFuel P g a (D)) k)) :
    FSub (stepJ P g a D (Rk P g a D S (naiveFuel P g a (D)) k) (S.getD k []).flatten
      (Jk P g a D S (naiveFuel P g a (D)) k))
      (Jk P g a D S (naiveFuel P g a (D)) k) := by
  unfold Jk
  apply iter_fixed _ (space P (adom P (view g a)) (pairsOn (S.getD k []).flatten (D)))
  · intro J hJ
    exact step_sub_space P g a rfl h1 (setup_el P g a) (setup_P P g a) _ (setup_Ds P g a D hD) hl hJ
  · exact List.nodup_nil
  · intro x hx; simp at hx
  · simpa using space_le_fuel P g a (D) (S.getD k []).flatten

theorem Jk_least {k : Nat} (K : FactSet)
    (hK : FSub (stepJ P g a D (Rk P g a D S (naiveFuel P g a (D)) k) (S.getD k []).flatten K) K) :
    FSub (Jk P g a D S (naiveFuel P g a (D)) k) K := by
  unfold Jk
  apply iter_least _ K _ hK _ _ (by intro x hx; simp at hx)
  intro J J' hJ
  apply tpOn_mono
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact List.mem_append.2 (Or.inl h)
  · exact List.mem_append.2 (Or.inr (hJ x h))

end Inv


theorem below_mem {S : List (List (List Id))} {k : Nat} {x : Id} (h : x ∈ (S.take k).flatten.flatten) :
    ∃ (i : Nat) (hi : i < S.length), i < k ∧ x ∈ S[i].flatten := by
  simp only [List.mem_flatten] at h
  obtain ⟨comp, ⟨st, hst, hcomp⟩, hx⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hst
  have hi' : i < S.length := by simp at hi; omega
  refine ⟨i, hi', by simp at hi; omega, ?_⟩
  simp only [List.getElem_take] at hcomp
  exact List.mem_flatten.2 ⟨comp, hcomp, hx⟩

theorem below_disj {S : List (List (List Id))}
    (hd : S.Pairwise (fun st st' => ∀ p, p ∈ st.flatten → p ∈ st'.flatten → False))
    {k m : Nat} (hkm : k ≤ m) (hm : m < S.length) {x : Id}
    (hb : x ∈ (S.take k).flatten.flatten) (hh : x ∈ (S.getD m []).flatten) : False := by
  obtain ⟨i, hi, hik, hx⟩ := below_mem hb
  rw [getD_of_lt _ _ hm] at hh
  exact List.pairwise_iff_getElem.1 hd i m hi hm (by omega) x hx hh

theorem below_succ {S : List (List (List Id))} {k : Nat} (hk : k < S.length) {x : Id}
    (h : x ∈ (S.getD k []).flatten) : x ∈ (S.take (k + 1)).flatten.flatten := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rw [getD_of_lt _ _ hk] at h
  simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_append]
  exact Or.inr h

theorem below_mono {S : List (List (List Id))} {k : Nat} (hk : k < S.length) {x : Id}
    (h : x ∈ (S.take k).flatten.flatten) : x ∈ (S.take (k + 1)).flatten.flatten := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.mem_append]
  exact Or.inl h


section Main
variable (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (S : List (List (List Id)))
  (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
  (hD : ∀ d ∈ D, isContextB (view g a) d.1 = true)

include h1 hD in
theorem Rk_inv : ∀ k, k ≤ S.length →
    FactsIn (adom P (view g a)) (Rk P g a D S (naiveFuel P g a (D)) k) ∧
    ∀ x ∈ Rk P g a D S (naiveFuel P g a (D)) k,
      (x.1, x.2.1) ∈ D ∧ x.2.1 ∈ (S.take k).flatten.flatten := by
  intro k
  induction k with
  | zero => intro _; simp [R_zero, FactsIn]
  | succ k ih =>
    intro hk
    have hk' : k < S.length := hk
    obtain ⟨hF, hP⟩ := ih (by omega)
    rw [R_succ P g a D S _ hk']
    have hJ := Jk_sub P g a D S h1 hD hF
    have hJF : FactsIn (adom P (view g a)) (Jk P g a D S (naiveFuel P g a (D)) k) :=
      fun f hf => space_factsIn (fun d hd => setup_Ds P g a D hD d (List.mem_filter.1 hd).1) f (hJ f hf)
    refine ⟨factsIn_norm (factsIn_append hF hJF), ?_⟩
    intro x hx
    rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
    · exact ⟨(hP x h).1, below_mono hk' (hP x h).2⟩
    · have := hJ x h
      simp only [space, List.mem_flatMap, List.mem_map, pairsOn, List.mem_filter] at this
      obtain ⟨d, ⟨hd, hc⟩, ts, _, rfl⟩ := this
      exact ⟨hd, below_succ hk' (List.contains_iff_mem.1 hc)⟩

theorem Rk_mono (k : Nat) : ∀ m, k ≤ m → m ≤ S.length →
    ∀ x ∈ Rk P g a D S (naiveFuel P g a (D)) k,
      x ∈ Rk P g a D S (naiveFuel P g a (D)) m := by
  intro m
  induction m with
  | zero => intro hk _ x hx; have : k = 0 := by omega
            subst this; exact hx
  | succ m ih =>
    intro hk hm x hx
    by_cases hkm : k = m + 1
    · subst hkm; exact hx
    · rw [R_succ P g a D S _ (by omega)]
      exact AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inl (ih (by omega) (by omega) x hx)))

include h1 hD in
theorem Jk_pred {k : Nat} (hk : k < S.length) {x : Scope × Id × List Term}
    (hx : x ∈ Jk P g a D S (naiveFuel P g a (D)) k) : x.2.1 ∈ (S.getD k []).flatten := by
  have hF := (Rk_inv P g a D S h1 hD k (by omega)).1
  have := Jk_sub P g a D S h1 hD hF x hx
  simp only [space, List.mem_flatMap, List.mem_map, pairsOn, List.mem_filter] at this
  obtain ⟨d, ⟨hd, hc⟩, ts, _, rfl⟩ := this
  exact List.contains_iff_mem.1 hc

include h1 hD in
theorem Rk_below
    (hd : S.Pairwise (fun st st' => ∀ p, p ∈ st.flatten → p ∈ st'.flatten → False)) :
    ∀ m, m ≤ S.length → ∀ k, k ≤ m →
      ∀ x ∈ Rk P g a D S (naiveFuel P g a (D)) m,
        x.2.1 ∈ (S.take k).flatten.flatten → x ∈ Rk P g a D S (naiveFuel P g a (D)) k := by
  intro m
  induction m with
  | zero => intro _ k hk x hx _; have : k = 0 := by omega
            subst this; exact hx
  | succ m ih =>
    intro hm k hk x hx hb
    by_cases hkm : k = m + 1
    · subst hkm; exact hx
    · have hm' : m < S.length := hm
      rw [R_succ P g a D S _ hm'] at hx
      rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx) with h | h
      · exact ih (by omega) k (by omega) x h hb
      · exact (below_disj hd (by omega) hm' hb (Jk_pred P g a D S h1 hD hm' h)).elim



theorem perfect_gen (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id))
    (hD : ∀ d ∈ D, isContextB (view g a) d.1 = true)
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
    (hStrat : Stratified P) : IsPerfectOn P g a D (naive P g a D) := by
  obtain ⟨S, hS⟩ := stratify_complete P hStrat
  have hd := strata_disjoint P S hS
  have hI : naive P g a D = Rk P g a D S (naiveFuel P g a D) S.length := by
    unfold naive naiveWith
    rw [hS]
    simp [Rk]
    rfl
  rw [hI]
  refine ⟨S, hS, fun f hf => ((Rk_inv P g a D S h1 hD S.length (Nat.le_refl _)).2 f hf).1, ?_⟩
  intro k hk
  have hF := (Rk_inv P g a D S h1 hD k (by omega)).1
  have hk1 : k + 1 ≤ S.length := hk
  have M1 : ∀ x, x ∈ onPreds (S.take k).flatten.flatten
      (Rk P g a D S (naiveFuel P g a (D)) S.length) ↔
      x ∈ Rk P g a D S (naiveFuel P g a (D)) k := by
    intro x
    unfold onPreds
    rw [List.mem_filter]
    constructor
    · rintro ⟨hx, hc⟩
      exact Rk_below P g a D S h1 hD hd S.length (Nat.le_refl _) k (by omega) x hx (List.contains_iff_mem.1 hc)
    · intro hx
      exact ⟨Rk_mono P g a D S k S.length (by omega) (Nat.le_refl _) x hx,
        List.contains_iff_mem.2 ((Rk_inv P g a D S h1 hD k (by omega)).2 x hx).2⟩
  have M2 : ∀ x, x ∈ onPreds (S.getD k []).flatten
      (Rk P g a D S (naiveFuel P g a (D)) S.length) ↔
      x ∈ Jk P g a D S (naiveFuel P g a (D)) k := by
    intro x
    unfold onPreds
    rw [List.mem_filter]
    constructor
    · rintro ⟨hx, hc⟩
      have hx1 := Rk_below P g a D S h1 hD hd S.length (Nat.le_refl _) (k + 1) hk1 x hx
        (below_succ hk (List.contains_iff_mem.1 hc))
      rw [R_succ P g a D S _ hk] at hx1
      rcases List.mem_append.1 (AdomProof.mem_normFacts.1 hx1) with h | h
      · exact (below_disj hd (Nat.le_refl _) hk ((Rk_inv P g a D S h1 hD k (by omega)).2 x h).2
          (List.contains_iff_mem.1 hc)).elim
      · exact h
    · intro hx
      refine ⟨Rk_mono P g a D S (k + 1) S.length hk1 (Nat.le_refl _) x ?_,
        List.contains_iff_mem.2 (Jk_pred P g a D S h1 hD hk hx)⟩
      rw [R_succ P g a D S _ hk]
      exact AdomProof.mem_normFacts.2 (List.mem_append.2 (Or.inr hx))
  -- the step over the model's lower facts is the step over the stage's
  have hlow : ∀ x, x ∈ Rk P g a D S (naiveFuel P g a (D)) k ↔
      x ∈ onPreds (S.take k).flatten.flatten
        (Rk P g a D S (naiveFuel P g a (D)) S.length) := fun x => (M1 x).symm
  constructor
  · intro x hx
    simp only [] at hx
    have hx' : x ∈ stepJ P g a D (Rk P g a D S (naiveFuel P g a (D)) k)
        (S.getD k []).flatten (Jk P g a D S (naiveFuel P g a (D)) k) := by
      refine (tpOn_congr (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
        (pairsOn (S.getD k []).flatten (D)) _ _ _ _ ?_ ?_ x).mp hx
      · intro y; exact M1 y
      · intro y
        simp only [List.mem_append]
        constructor
        · rintro (h | h)
          · exact Or.inl ((M1 y).mp h)
          · exact Or.inr ((M2 y).mp h)
        · rintro (h | h)
          · exact Or.inl ((M1 y).mpr h)
          · exact Or.inr ((M2 y).mpr h)
    exact (M2 x).mpr (Jk_closed P g a D S h1 hD hF x hx')
  · intro K hK x hx
    simp only [] at hK
    apply Jk_least P g a D S _ ?_ x ((M2 x).mp hx)
    intro y hy
    apply hK
    refine (tpOn_congr (clausesOn (S.getD k []).flatten P) (view g a) (adom P (view g a))
      (pairsOn (S.getD k []).flatten (D)) _ _ _ _ ?_ ?_ y).mpr hy
    · intro z; exact M1 z
    · intro z
      simp only [List.mem_append]
      constructor
      · rintro (h | h)
        · exact Or.inl ((M1 z).mp h)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl ((M1 z).mpr h)
        · exact Or.inr h

end Main

end PerfProof

/-- The naive evaluator computes the perfect model (when every predicate has one arity,
which the fuel bound needs). -/
-- @tg: verifies:: [[openspec:reasoning#Least-fixpoint semantics]] {level: proof}
theorem naive_isPerfect (P : List DClause) (g : Graph) (a : AsOf) :
    (∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length) →
    Stratified P → IsPerfect P g a (perfectModel P g a) :=
  fun h1 hs => PerfProof.perfect_gen P g a _ (PerfProof.allPairs_ctx P (view g a)) h1 hs

-- @tg: verifies:: [[openspec:reasoning#Answers stay in the active domain]] {level: proof}
/-- Every Term of an answer is in the active domain of the view and the rule
base (the goal's constants included). -/
theorem answers_adom (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause) (ts : List Term) :
    ts ∈ answers P g a s goal → ∀ t ∈ ts, t ∈ adom (goal :: P) (view g a) :=
  AdomProof.answers_adom_aux P g a s goal ts

/-- Answers depend only on the elements visible in the view. -/
theorem answers_view_congr (P : List DClause) (g g' : Graph) (a : AsOf) :
    view g a = view g' a → answers P g a = answers P g' a := by
  intro h
  funext s goal
  simp only [answers, naive, naiveWith, naiveFuel, demanded, tpOn, h]

-- `answers_scope_local` is in `Datalog/ScopeLocal.lean`, which needs the proofs below.

namespace ScopedProof

theorem get_ne_here {s s' : Scope} {σ : Eval.Subst} {x : DTerm} (h : x ≠ .here) : x.get s σ = x.get s' σ := by
  cases x <;> simp_all [DTerm.get]

theorem mapM_get_congr {s s' : Scope} {σ : Eval.Subst} : ∀ {args : List DTerm},
    (∀ x ∈ args, x ≠ .here) → args.mapM (·.get s σ) = args.mapM (·.get s' σ)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons]
    rw [get_ne_here (s' := s') (h x (by simp)), mapM_get_congr (fun y hy => h y (by simp [hy]))]

theorem answers_scoped_aux (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (m' : Id) (goal : DClause)
    (hs : IsContext (view g a) s) (hh : ∀ x ∈ goal.args, x ≠ .here) :
    answers P g a s { goal with body := [.scoped (.ref m') goal.body] } =
      if PS.isContext (view g a) m' then answers P g a (.ctx m') goal else [] := by
  have hs' : isContextB (view g a) s = true := hs
  by_cases hc : PS.isContext (view g a) m' = true
  · have hc' : isContextB (view g a) (.ctx m') = true := hc
    simp only [hc, ite_true]
    unfold answers
    simp only [hs', hc', ite_true]
    have hd : demanded P g a s { goal with body := [.scoped (.ref m') goal.body] } =
        demanded P g a (.ctx m') goal := by
      unfold demanded
      simp [Lit.demandsL, Lit.demands, hc']
    rw [hd]
    congr 1
    unfold evalClause
    simp only [evalLits, evalLit, scopeOf, hc', ite_true, List.flatMap_singleton]
    rw [List.flatMap_singleton']
    have : (fun σ => List.mapM (fun x => DTerm.get s σ x) goal.args) =
        fun σ => List.mapM (fun x => DTerm.get (Scope.ctx m') σ x) goal.args :=
      funext fun σ => mapM_get_congr hh
    rw [this]
  · have : ¬ (PS.isContext (view g a) m' = true) := hc
    simp only [this, ite_false]
    unfold answers
    simp only [hs', ite_true]
    have h2 : isContextB (view g a) (.ctx m') = false := by
      simpa [isContextB] using hc
    simp [evalClause, evalLits, evalLit, scopeOf, h2, normTuples]

end ScopedProof

/-- `M |- G` in a clause: the answers of `scoped (ref m') body` in a scope
equal those of `body` in `ctx m'` when m' is a Context, and are empty
otherwise (ADR 0046). The goal's head arguments do not use `here`, which
would read the outer scope on the left and `m'` on the right. -/
-- @tg: verifies:: [[openspec:reasoning#Scoped goals in clauses]] {level: proof}
theorem answers_scoped (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (m' : Id) (goal : DClause) :
    IsContext (view g a) s → (∀ x ∈ goal.args, x ≠ DTerm.here) →
    answers P g a s { goal with body := [.scoped (.ref m') goal.body] } =
      if PS.isContext (view g a) m' then answers P g a (.ctx m') goal else [] :=
  fun hs hh => ScopedProof.answers_scoped_aux P g a s m' goal hs hh

mutual
/-- A literal mentions `q.here`. -/
def Lit.hasHere : Lit → Bool
  | .match_ m => [m.id, m.home, m.ty, m.subject, m.object].any fun o => o == some .here
  | .call _ as => as.any (· == .here)
  | .neg b => Lit.hasHereL b
  | .or l r => Lit.hasHereL l || Lit.hasHereL r
  | .cmp _ a b => a == .here || b == .here
  | .scoped m b => m == .here || Lit.hasHereL b
def Lit.hasHereL : List Lit → Bool
  | [] => false
  | l :: ls => Lit.hasHere l || Lit.hasHereL ls
end

mutual
/-- No `q.here` stands under an `M |- G`. A clause reads it as the scope of the goal around it,
the query semantics as the scope the run started in, so only there do the two agree. -/
def Lit.hereOk : Lit → Bool
  | .neg b => Lit.hereOkL b
  | .or l r => Lit.hereOkL l && Lit.hereOkL r
  | .scoped _ b => !Lit.hasHereL b
  | _ => true
def Lit.hereOkL : List Lit → Bool
  | [] => true
  | l :: ls => Lit.hereOk l && Lit.hereOkL ls
end

mutual
/-- Every `M |- G` has a Match among the goals of G. A scope that is not a Context has no members,
so such a G has no answer there in either semantics; without a Match, G can hold in the query
semantics (`X = 1`, `not (el _ _ _)`) where a clause has none. -/
def Lit.scopedOk : Lit → Bool
  | .neg b => Lit.scopedOkL b
  | .or l r => Lit.scopedOkL l && Lit.scopedOkL r
  | .scoped _ b => (b.any fun l => match l with | .match_ _ => true | _ => false) && Lit.scopedOkL b
  | _ => true
def Lit.scopedOkL : List Lit → Bool
  | [] => true
  | l :: ls => Lit.scopedOk l && Lit.scopedOkL ls
end

/-- On goals without Calls, `answers` is M3's `eval` on the query `ofDecoded`
gives, read as tuples of the (distinct) head variables. The clause must be ordered safe:
the Datalog semantics reads a body left to right, the query semantics in no order, so a
comparison written before the Match that binds its variable has answers in one and none in
the other (`Datalog/Tests.lean`, `cmpFirst`). Three more differences are excluded, each pinned in
`Datalog/Tests.lean`: `q.here` under `M |- G` (`hereUnderScope`), a scope that is not a
Context in a view that is not `ViewOk` (`nonContextScope`), and a scoped body without a Match
(`scopeWithoutMatch`). -/
theorem answers_noCall_eq_eval (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (h : Id)
    (c : Query.Clause) (d : DClause) (q : Eval.Query) (vs : List Nat) :
    lower h c = .ok d → OrderedSafe d → Lit.hereOkL d.body = true → Lit.scopedOkL d.body = true →
    Eval.ViewOk (Eval.View g a) →
    Eval.ofDecoded s c = .ok q → Eval.Goal.hasCallL q.body = false →
    Eval.Safe q → IsContext (view g a) s → d.args = vs.map DTerm.var → vs.Nodup →
    ∀ τ, τ ∈ Eval.eval g a s q ↔
      ∃ ts ∈ answers P g a s d, τ = (vs.zip ts).mergeSort fun u v => u.1 ≤ v.1 := sorry

-- `sccwise_eq_perfect` is in `Datalog/SccWise.lean`, which needs the proofs below.

/-! ## Locality of evaluation (for `answers_demand`, `sccwise_eq_perfect`)

Evaluating a body in scope `s` reads the fact sets only at the pairs the body
demands (`Lit.demands`), so two environments that agree there evaluate alike. -/
namespace LocalProof

/-- `E'` reads the same as `E` on every pair `Q` accepts. -/
def Agree (E E' : Env) (Q : Scope × Id → Prop) : Prop :=
  E'.V = E.V ∧ E'.dom = E.dom ∧
    ∀ f : Scope × Id × List Term, Q (f.1, f.2.1) → (f ∈ E'.pos ↔ f ∈ E.pos) ∧ (f ∈ E'.neg ↔ f ∈ E.neg)

theorem ctx_mem_tail {V : List Element} {m : Id} (h : isContextB V (.ctx m) = true) :
    Scope.ctx m ∈ (scopeUniverse V).tail := by
  obtain ⟨e, he, rfl⟩ := AdomProof.isContext_mem (by simpa [isContextB] using h)
  simp only [scopeUniverse, List.tail_cons, List.mem_map, List.mem_eraseDups, List.mem_filter]
  exact ⟨e.id, ⟨e, ⟨he, by simpa [isContextB] using h⟩, rfl⟩, rfl⟩

theorem scoped_demands {V : List Element} {s s' : Scope} {σ : Subst} {m : DTerm} {body : List Lit}
    (h : scopeOf s σ m = some s') (hc : isContextB V s' = true) :
    ∀ d ∈ Lit.demandsL (isContextB V) (scopeUniverse V).tail s' body,
      d ∈ Lit.demands (isContextB V) (scopeUniverse V).tail s (.scoped m body) := by
  intro d hd
  simp only [Lit.demands, List.mem_flatMap, List.mem_filter]
  cases m with
  | here => simp only [scopeOf, Option.some.injEq] at h; subst h; exact ⟨_, by simp [hc], hd⟩
  | ref x => simp only [scopeOf, Option.some.injEq] at h; subst h; exact ⟨_, by simp [hc], hd⟩
  | val _ => simp [scopeOf] at h
  | var i =>
    simp only [scopeOf] at h
    cases hσ : σ i with
    | none => simp [hσ] at h
    | some t =>
      cases t with
      | val _ => simp [hσ] at h
      | ref m' =>
        simp only [hσ, Option.some.injEq] at h
        subst h
        exact ⟨_, ⟨ctx_mem_tail hc, hc⟩, hd⟩

mutual
theorem evalLit_local (E E' : Env) (Q : Scope × Id → Prop) (hA : Agree E E' Q) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (l : Lit), (∀ d ∈ Lit.demands (isContextB E.V) (scopeUniverse E.V).tail s l, Q d) →
      ∀ σ', σ' ∈ evalLit E b s σ l ↔ σ' ∈ evalLit E' b s σ l
  | σ, .match_ m, _, σ' => by
    obtain ⟨V, dom, pos, neg⟩ := E; obtain ⟨V', dom', pos', neg'⟩ := E'
    obtain ⟨hV, hd, _⟩ := hA
    simp only at hV hd; subst hV; subst hd; exact Iff.rfl
  | σ, .call p args, hq, σ' => by
    obtain ⟨V, dom, pos, neg⟩ := E; obtain ⟨V', dom', pos', neg'⟩ := E'
    obtain ⟨hV, hd, hf⟩ := hA
    simp only at hV hd hf; subst hV; subst hd
    by_cases hof : p = Eval.Builtin.of
    · simp only [evalLit, hof, ite_true]; exact Iff.rfl
    · simp only [evalLit, hof, ite_false, List.mem_filterMap, List.mem_filter]
      have hq' : Q (s, p) := hq (s, p) (by simp [Lit.demands, hof])
      have key : ∀ f : Scope × Id × List Term, decide (f.1 = s ∧ f.2.1 = p) = true → Q (f.1, f.2.1) := by
        intro f hf2
        simp only [decide_eq_true_eq] at hf2
        rw [hf2.1, hf2.2]; exact hq'
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        constructor
        · rintro ⟨f, hf1, hb⟩
          exact ⟨f, ⟨((hf f (key f hf1.2)).1).mpr hf1.1, hf1.2⟩, hb⟩
        · rintro ⟨f, hf1, hb⟩
          exact ⟨f, ⟨((hf f (key f hf1.2)).1).mp hf1.1, hf1.2⟩, hb⟩
      · simp only [ite_true]
        constructor
        · rintro ⟨f, hf1, hb⟩
          exact ⟨f, ⟨((hf f (key f hf1.2)).2).mpr hf1.1, hf1.2⟩, hb⟩
        · rintro ⟨f, hf1, hb⟩
          exact ⟨f, ⟨((hf f (key f hf1.2)).2).mp hf1.1, hf1.2⟩, hb⟩
  | σ, .cmp op a c, _, σ' => by simp only [evalLit]
  | σ, .neg body, hq, σ' => by
    have hemp := isEmpty_congr (evalLits_local E E' Q hA true s σ body hq)
    simp only [evalLit, hemp]
  | σ, .or l r, hq, σ' => by
    simp only [evalLit, List.mem_append]
    have hq' : ∀ d ∈ Lit.demandsL (isContextB E.V) (scopeUniverse E.V).tail s l ++
        Lit.demandsL (isContextB E.V) (scopeUniverse E.V).tail s r, Q d := hq
    rw [evalLits_local E E' Q hA b s σ l (fun d hd => hq' d (List.mem_append_left _ hd)) σ',
      evalLits_local E E' Q hA b s σ r (fun d hd => hq' d (List.mem_append_right _ hd)) σ']
  | σ, .scoped m body, hq, σ' => by
    have hV := hA.1
    simp only [evalLit, hV]
    cases hsc : scopeOf s σ m with
    | none => exact Iff.rfl
    | some s' =>
      simp only
      by_cases hc : isContextB E.V s' = true
      · simp only [hc, ite_true]
        exact evalLits_local E E' Q hA b s' σ body
          (fun d hd => hq d (scoped_demands hsc hc d hd)) σ'
      · simp only [hc]; exact Iff.rfl
theorem evalLits_local (E E' : Env) (Q : Scope × Id → Prop) (hA : Agree E E' Q) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (ls : List Lit), (∀ d ∈ Lit.demandsL (isContextB E.V) (scopeUniverse E.V).tail s ls, Q d) →
      ∀ σ', σ' ∈ evalLits E b s σ ls ↔ σ' ∈ evalLits E' b s σ ls
  | σ, [], _, σ' => Iff.rfl
  | σ, l :: ls, hq, σ' => by
    simp only [Lit.demandsL, List.mem_append] at hq
    simp only [evalLits, List.mem_flatMap]
    constructor
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_local E E' Q hA b s σ l (fun d hd => hq d (Or.inl hd)) τ).mp hτ,
        (evalLits_local E E' Q hA b s τ ls (fun d hd => hq d (Or.inr hd)) σ').mp hr⟩
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_local E E' Q hA b s σ l (fun d hd => hq d (Or.inl hd)) τ).mpr hτ,
        (evalLits_local E E' Q hA b s τ ls (fun d hd => hq d (Or.inr hd)) σ').mpr hr⟩
end

theorem evalClause_local (E E' : Env) (Q : Scope × Id → Prop) (hA : Agree E E' Q) (s : Scope) (c : DClause)
    (hq : ∀ d ∈ Lit.demandsL (isContextB E.V) (scopeUniverse E.V).tail s c.body, Q d) (ts : List Term) :
    ts ∈ evalClause E s c ↔ ts ∈ evalClause E' s c := by
  unfold evalClause
  rw [List.mem_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨σ, hσ, hm⟩
    exact ⟨σ, (evalLits_local E E' Q hA false s _ c.body hq σ).mp hσ, hm⟩
  · rintro ⟨σ, hσ, hm⟩
    exact ⟨σ, (evalLits_local E E' Q hA false s _ c.body hq σ).mpr hσ, hm⟩

end LocalProof

/-! ## Demand-driven evaluation agrees with the perfect model

On a set of pairs `D` closed under the demands of their clauses, the naive evaluator over `D`
agrees with every perfect model on the facts at `D`: stratum by stratum the two least
fixpoints read the same facts (`evalClause_local`). -/
namespace DemandProof

theorem mem_onPreds {ps : List Id} {F : FactSet} {f : Scope × Id × List Term} :
    f ∈ onPreds ps F ↔ f ∈ F ∧ f.2.1 ∈ ps := by
  unfold onPreds
  rw [List.mem_filter, List.contains_iff_mem]

theorem mem_pairsOn {ps : List Id} {D : List (Scope × Id)} {d : Scope × Id} :
    d ∈ pairsOn ps D ↔ d ∈ D ∧ d.2 ∈ ps := by
  unfold pairsOn
  rw [List.mem_filter, List.contains_iff_mem]

theorem tpOn_pair {Pc : List DClause} {V : List Element} {dom : List Term} {Ds : List (Scope × Id)}
    {lo I : FactSet} {f : Scope × Id × List Term} (h : f ∈ tpOn Pc V dom Ds lo I) : (f.1, f.2.1) ∈ Ds := by
  simp only [tpOn, List.mem_flatMap, List.mem_map] at h
  obtain ⟨d, hd, c, hc, t, ht, rfl⟩ := h
  exact hd

theorem naive_strata (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id))
    (hD : ∀ d ∈ D, isContextB (view g a) d.1 = true)
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
    (S : List (List (List Id))) (hS : stratify P = .ok S) :
    ∀ x ∈ naive P g a D, x.2.1 ∈ (S.take S.length).flatten.flatten := by
  have hI : naive P g a D = PerfProof.Rk P g a D S (naiveFuel P g a D) S.length := by
    unfold naive naiveWith
    rw [hS]
    simp [PerfProof.Rk]
    rfl
  rw [hI]
  exact fun x hx => ((PerfProof.Rk_inv P g a D S h1 hD S.length (Nat.le_refl _)).2 x hx).2

section
variable (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id))
  (hdc : ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 →
    ∀ e ∈ Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail d.1 c.body, e ∈ D)
  (hDA : ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 → d ∈ allPairs P (view g a))

include hdc hDA in
theorem step_agree (here : List Id) (LN LI K K' : FactSet)
    (hL : ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → (f ∈ LN ↔ f ∈ LI))
    (hK : ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → (f ∈ K ↔ f ∈ K')) :
    ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → f.2.1 ∈ here →
      (f ∈ tpOn (clausesOn here P) (view g a) (adom P (view g a)) (pairsOn here D) LN (LN ++ K) ↔
       f ∈ tpOn (clausesOn here P) (view g a) (adom P (view g a))
         (pairsOn here (allPairs P (view g a))) LI (LI ++ K')) := by
  intro f hD hh
  obtain ⟨s, p, ts⟩ := f
  have hA : LocalProof.Agree ⟨view g a, adom P (view g a), LN ++ K, LN⟩
      ⟨view g a, adom P (view g a), LI ++ K', LI⟩ (· ∈ D) := by
    refine ⟨rfl, rfl, fun f hf => ?_⟩
    simp only [List.mem_append]
    exact ⟨or_congr (hL f hf).symm (hK f hf).symm, (hL f hf).symm⟩
  simp only [tpOn, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s1, p1⟩, hd, c, hc, t, ht, rfl, rfl, rfl⟩
    have hcm := List.mem_filter.1 hc
    have hcl := (List.mem_filter.1 hcm.1)
    have hhead : c.head = p1 := by simpa using hcm.2
    have hdm := mem_pairsOn.1 hd
    have hq := hdc (s1, p1) hD c hcl.1 hhead
    refine ⟨(s1, p1), mem_pairsOn.2 ⟨hDA (s1, p1) hD c hcl.1 hhead, hh⟩, c, hc, t, ?_, rfl, rfl, rfl⟩
    exact (LocalProof.evalClause_local _ _ _ hA s1 c hq t).mp ht
  · rintro ⟨⟨s1, p1⟩, hd, c, hc, t, ht, rfl, rfl, rfl⟩
    have hcm := List.mem_filter.1 hc
    have hcl := (List.mem_filter.1 hcm.1)
    have hhead : c.head = p1 := by simpa using hcm.2
    have hq := hdc (s1, p1) hD c hcl.1 hhead
    refine ⟨(s1, p1), mem_pairsOn.2 ⟨hD, hh⟩, c, hc, t, ?_, rfl, rfl, rfl⟩
    exact (LocalProof.evalClause_local _ _ _ hA s1 c hq t).mpr ht

end

theorem demand_agree (P : List DClause) (g : Graph) (a : AsOf) (D : List (Scope × Id)) (I : FactSet)
    (hDctx : ∀ d ∈ D, isContextB (view g a) d.1 = true)
    (hdc : ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 →
      ∀ e ∈ Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail d.1 c.body, e ∈ D)
    (hDA : ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 → d ∈ allPairs P (view g a))
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length)
    (hStrat : Stratified P) (hI : IsPerfect P g a I) :
    ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → (f ∈ naive P g a D ↔ f ∈ I) := by
  have hN := PerfProof.perfect_gen P g a D hDctx h1 hStrat
  obtain ⟨S, hS, hdI, hkI⟩ := hI
  have hNS := naive_strata P g a D hDctx h1 S hS
  generalize naive P g a D = N at hN hNS ⊢
  obtain ⟨S', hS', hdN, hkN⟩ := hN
  rw [hS] at hS'
  cases hS'
  have step : ∀ k (hk : k < S.length),
      (∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → f.2.1 ∈ (S.take k).flatten.flatten → (f ∈ N ↔ f ∈ I)) →
      ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → f.2.1 ∈ (S.getD k []).flatten → (f ∈ N ↔ f ∈ I) := by
    intro k hk ih
    have hIk := hkI k hk
    have hNk := hkN k hk
    simp only at hIk hNk
    obtain ⟨hI1, hI2⟩ := hIk
    obtain ⟨hN1, hN2⟩ := hNk
    generalize (S.take k).flatten.flatten = below at ih hI1 hI2 hN1 hN2
    generalize (S.getD k []).flatten = here at hI1 hI2 hN1 hN2 ⊢
    have hL : ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → (f ∈ onPreds below N ↔ f ∈ onPreds below I) := by
      intro f hf
      rw [mem_onPreds, mem_onPreds]
      constructor
      · rintro ⟨h, hb⟩; exact ⟨(ih f hf hb).1 h, hb⟩
      · rintro ⟨h, hb⟩; exact ⟨(ih f hf hb).2 h, hb⟩
    obtain ⟨K0, hK0⟩ : ∃ K0 : FactSet, ∀ f, f ∈ K0 ↔ f ∈ onPreds here I ∧ (f.1, f.2.1) ∈ D :=
      ⟨(onPreds here I).filter fun f => decide ((f.1, f.2.1) ∈ D), by intro f; simp [List.mem_filter]⟩
    have c1 : FSub (tpOn (clausesOn here P) (view g a) (adom P (view g a)) (pairsOn here D)
        (onPreds below N) (onPreds below N ++ K0)) K0 := by
      intro f hf
      have hp := mem_pairsOn.1 (tpOn_pair hf)
      have hfa := (step_agree P g a D hdc hDA here _ _ K0 K0 hL (fun _ _ => Iff.rfl) f hp.1 hp.2).mp hf
      have hm := PerfProof.tpOn_mono (clausesOn here P) (view g a) (adom P (view g a))
        (pairsOn here (allPairs P (view g a))) (onPreds below I) (onPreds below I ++ K0)
        (onPreds below I ++ onPreds here I)
        (by
          intro x hx
          rcases List.mem_append.1 hx with h | h
          · exact List.mem_append.2 (Or.inl h)
          · exact List.mem_append.2 (Or.inr ((hK0 x).1 h).1)) f hfa
      exact (hK0 f).2 ⟨hI1 f hm, hp.1⟩
    have hNI : ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → f.2.1 ∈ here → f ∈ N → f ∈ I := by
      intro f hD hh hf
      have := hN2 K0 c1 f (mem_onPreds.2 ⟨hf, hh⟩)
      exact (mem_onPreds.1 ((hK0 f).1 this).1).1
    obtain ⟨K1, hK1⟩ : ∃ K1 : FactSet, ∀ f, f ∈ K1 ↔
        f ∈ onPreds here N ∨ (f ∈ onPreds here I ∧ (f.1, f.2.1) ∉ D) :=
      ⟨onPreds here N ++ (onPreds here I).filter fun f => !decide ((f.1, f.2.1) ∈ D),
        by intro f; simp [List.mem_filter]⟩
    have hsub : FSub K1 (onPreds here I) := by
      intro f hf
      rcases (hK1 f).1 hf with h | h
      · have hm := mem_onPreds.1 h
        exact mem_onPreds.2 ⟨hNI f (hdN f hm.1) hm.2 hm.1, hm.2⟩
      · exact h.1
    have c2 : FSub (tpOn (clausesOn here P) (view g a) (adom P (view g a))
        (pairsOn here (allPairs P (view g a))) (onPreds below I) (onPreds below I ++ K1)) K1 := by
      intro f hf
      have hp := mem_pairsOn.1 (tpOn_pair hf)
      by_cases hD : (f.1, f.2.1) ∈ D
      · have hK : ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D → (f ∈ onPreds here N ↔ f ∈ K1) := by
          intro f hf
          rw [hK1]
          constructor
          · exact Or.inl
          · rintro (h | h)
            · exact h
            · exact absurd hf h.2
        have := (step_agree P g a D hdc hDA here _ _ (onPreds here N) K1 hL hK f hD hp.2).mpr hf
        exact (hK1 f).2 (Or.inl (hN1 f this))
      · have hm := PerfProof.tpOn_mono (clausesOn here P) (view g a) (adom P (view g a))
          (pairsOn here (allPairs P (view g a))) (onPreds below I) (onPreds below I ++ K1)
          (onPreds below I ++ onPreds here I)
          (by
            intro x hx
            rcases List.mem_append.1 hx with h | h
            · exact List.mem_append.2 (Or.inl h)
            · exact List.mem_append.2 (Or.inr (hsub x h))) f hf
        exact (hK1 f).2 (Or.inr ⟨hI1 f hm, hD⟩)
    intro f hD hh
    constructor
    · exact hNI f hD hh
    · intro hf
      have := hI2 K1 c2 f (mem_onPreds.2 ⟨hf, hh⟩)
      rcases (hK1 f).1 this with h | h
      · exact (mem_onPreds.1 h).1
      · exact absurd hD h.2
  have key : ∀ k, k ≤ S.length → ∀ f : Scope × Id × List Term, (f.1, f.2.1) ∈ D →
      f.2.1 ∈ (S.take k).flatten.flatten → (f ∈ N ↔ f ∈ I) := by
    intro k
    induction k with
    | zero => intro _ f _ hf; simp at hf
    | succ k ih =>
      intro hk f hD hf
      have hk' : k < S.length := hk
      have ihk := ih (Nat.le_of_succ_le hk)
      rw [List.take_add_one, List.getElem?_eq_getElem hk'] at hf
      simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.mem_append] at hf
      rcases hf with hf | hf
      · exact ihk f hD hf
      · have hf' : f.2.1 ∈ (S.getD k []).flatten := by rw [getD_of_lt _ _ hk']; exact hf
        exact step k hk' ihk f hD hf'
  intro f hD
  constructor
  · intro hf
    exact (key S.length (Nat.le_refl _) f hD (hNS f hf)).1 hf
  · intro hf
    have hn : f.2.1 ∈ nodes P := by
      have := hdI f hf
      unfold allPairs at this
      rw [List.mem_flatMap] at this
      obtain ⟨_, _, hm⟩ := this
      obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hyeq
      rw [← hyeq.2]; exact hy
    obtain ⟨k, hk, hmem⟩ := node_stratum P S hS hn
    have hm : f.2.1 ∈ (S.take S.length).flatten.flatten := by
      rw [List.take_length]
      obtain ⟨l, hl, hfl⟩ := List.mem_flatten.1 hmem
      exact List.mem_flatten.2 ⟨l, List.mem_flatten.2 ⟨S[k], List.getElem_mem hk, hl⟩, hfl⟩
    exact (key S.length (Nat.le_refl _) f hD hm).2 hf

end DemandProof

/-! ## The demand closure is closed

`demandClose` reaches its fixpoint within its fuel: each round that changes the set adds a pair of
`allPairs`, so at most |scopes| × |nodes| rounds change it. -/
namespace ClosureProof

mutual
theorem demands_pred (keep : Scope → Bool) (vars : List Scope) (s : Scope) :
    ∀ (l : Lit) (b : Bool) (e : Scope × Id), e ∈ Lit.demands keep vars s l →
      e.2 ≠ Eval.Builtin.of ∧ e.2 ∈ (Lit.deps b l).map (·.1)
  | .match_ _, b, e, h => by simp [Lit.demands] at h
  | .cmp _ _ _, b, e, h => by simp [Lit.demands] at h
  | .call p _, b, e, h => by
    simp only [Lit.demands] at h
    split at h
    · simp at h
    · rename_i hp
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨hp, by simp [Lit.deps]⟩
  | .neg bd, b, e, h => by
    simp only [Lit.demands] at h
    simpa [Lit.deps] using demandsL_pred keep vars s bd true e h
  | .or l r, b, e, h => by
    simp only [Lit.demands, List.mem_append] at h
    rcases h with h | h
    · have := demandsL_pred keep vars s l b e h
      exact ⟨this.1, by simp only [Lit.deps, List.map_append, List.mem_append]; exact Or.inl this.2⟩
    · have := demandsL_pred keep vars s r b e h
      exact ⟨this.1, by simp only [Lit.deps, List.map_append, List.mem_append]; exact Or.inr this.2⟩
  | .scoped m bd, b, e, h => by
    simp only [Lit.demands, List.mem_flatMap, List.mem_filter] at h
    obtain ⟨s', _, hd⟩ := h
    simpa [Lit.deps] using demandsL_pred keep vars s' bd b e hd
theorem demandsL_pred (keep : Scope → Bool) (vars : List Scope) (s : Scope) :
    ∀ (ls : List Lit) (b : Bool) (e : Scope × Id), e ∈ Lit.demandsL keep vars s ls →
      e.2 ≠ Eval.Builtin.of ∧ e.2 ∈ (Lit.depsL b ls).map (·.1)
  | [], b, e, h => by simp [Lit.demandsL] at h
  | l :: ls, b, e, h => by
    simp only [Lit.demandsL, List.mem_append] at h
    rcases h with h | h
    · have := demands_pred keep vars s l b e h
      exact ⟨this.1, by simp only [Lit.depsL, List.map_append, List.mem_append]; exact Or.inl this.2⟩
    · have := demandsL_pred keep vars s ls b e h
      exact ⟨this.1, by simp only [Lit.depsL, List.map_append, List.mem_append]; exact Or.inr this.2⟩
end

theorem mem_sortIds {l : List Id} {x : Id} : x ∈ sortIds l ↔ x ∈ l := by
  unfold sortIds
  rw [List.mem_mergeSort, List.mem_eraseDups]

theorem head_mem_nodes {P : List DClause} {c : DClause} (hc : c ∈ P) (hh : c.head ≠ Eval.Builtin.of) :
    c.head ∈ nodes P := by
  unfold nodes
  rw [mem_sortIds, List.mem_append]
  exact Or.inl (List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using hh⟩, rfl⟩)

theorem dep_mem_nodes {P : List DClause} {c : DClause} (hc : c ∈ P) (hh : c.head ≠ Eval.Builtin.of)
    {q : Id} (hq : q ∈ (Lit.depsL false c.body).map (·.1)) : q ∈ nodes P := by
  unfold nodes
  rw [mem_sortIds, List.mem_append]
  right
  obtain ⟨⟨q', n⟩, hqn, rfl⟩ := List.mem_map.1 hq
  refine List.mem_map.2 ⟨(c.head, q', n), ?_, rfl⟩
  unfold edges
  rw [List.mem_flatMap]
  exact ⟨c, hc, by simp only [hh, ite_false]; exact List.mem_map.2 ⟨(q', n), hqn, rfl⟩⟩

theorem ctx_mem_universe {V : List Element} {s : Scope} (h : isContextB V s = true) : s ∈ scopeUniverse V := by
  cases s with
  | all => simp [scopeUniverse]
  | ctx m => exact List.mem_of_mem_tail (LocalProof.ctx_mem_tail h)

theorem mem_allPairs {P : List DClause} {V : List Element} {s : Scope} {q : Id}
    (hs : s ∈ scopeUniverse V) (hq : q ∈ nodes P) : (s, q) ∈ allPairs P V := by
  unfold allPairs
  exact List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨q, hq, rfl⟩⟩

theorem length_allPairs (P : List DClause) (V : List Element) :
    (allPairs P V).length = (scopeUniverse V).length * (nodes P).length := by
  unfold allPairs
  rw [List.length_flatMap]
  simp only [List.length_map]
  exact FuelProof.sum_const _ _

/-- A pair with a Context scope and a predicate other than `of` that has a clause is a pair
of the rule base. -/
theorem pair_mem {P : List DClause} {V : List Element} {d : Scope × Id}
    (hc : isContextB V d.1 = true) {c : DClause} (hcP : c ∈ P) (hh : c.head = d.2)
    (hne : d.2 ≠ Eval.Builtin.of) : d ∈ allPairs P V := by
  have := mem_allPairs (P := P) (ctx_mem_universe hc) (hh ▸ head_mem_nodes hcP (hh ▸ hne) : d.2 ∈ nodes P)
  exact this


section Close
variable (P : List DClause) (V : List Element) (D0 : List (Scope × Id))

/-- What every pair of the closure satisfies. -/
def Inv (D : List (Scope × Id)) : Prop :=
  ∀ d ∈ D, isContextB V d.1 = true ∧ d.2 ≠ Eval.Builtin.of ∧ (d ∈ D0 ∨ d ∈ allPairs P V)

theorem new_inv {D : List (Scope × Id)} (hI : Inv P V D0 D) {d : Scope × Id} (hd : d ∈ D) {c : DClause}
    (hc : c ∈ P) (hh : c.head = d.2) {e : Scope × Id}
    (he : e ∈ Lit.demandsL (isContextB V) (scopeUniverse V).tail d.1 c.body) :
    isContextB V e.1 = true ∧ e.2 ≠ Eval.Builtin.of ∧ (e ∈ D0 ∨ e ∈ allPairs P V) := by
  obtain ⟨hctx, hne, _⟩ := hI d hd
  have hk : ∀ x, isContextB V x = true → isContextB V x = true := fun _ h => h
  have hv : ∀ x ∈ (scopeUniverse V).tail, isContextB V x = true := by
    intro x hx
    simp only [scopeUniverse, List.tail_cons, List.mem_map, List.mem_eraseDups, List.mem_filter] at hx
    obtain ⟨m, ⟨e, ⟨he, hc⟩, rfl⟩, rfl⟩ := hx
    simpa [isContextB] using hc
  have hec := AdomProof.demandsL_ctx hk hv hctx c.body e he
  have hp := demandsL_pred (isContextB V) (scopeUniverse V).tail d.1 c.body false e he
  refine ⟨hec, hp.1, Or.inr ?_⟩
  have hhne : c.head ≠ Eval.Builtin.of := hh ▸ hne
  exact mem_allPairs (ctx_mem_universe hec) (dep_mem_nodes hc hhne hp.2)

def Closed (D : List (Scope × Id)) : Prop :=
  ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 →
    ∀ e ∈ Lit.demandsL (isContextB V) (scopeUniverse V).tail d.1 c.body, e ∈ D

theorem demandClose_closed : ∀ (n : Nat) (D : List (Scope × Id)), D.Nodup → Inv P V D0 D →
    D0.length + (allPairs P V).length < D.length + n →
    (∀ d ∈ D, d ∈ demandClose P (isContextB V) (scopeUniverse V).tail n D) ∧
    Closed P V (demandClose P (isContextB V) (scopeUniverse V).tail n D) ∧
    Inv P V D0 (demandClose P (isContextB V) (scopeUniverse V).tail n D) := by
  intro n
  induction n with
  | zero =>
    intro D hnd hI hlen
    exfalso
    have hsub : ∀ d ∈ D, d ∈ D0 ++ allPairs P V := fun d hd => by
      rcases (hI d hd).2.2 with h | h
      · exact List.mem_append.2 (Or.inl h)
      · exact List.mem_append.2 (Or.inr h)
    have := List.Nodup.length_le_of_subset hnd hsub
    simp only [List.length_append] at this
    omega
  | succ n ih =>
    intro D hnd hI hlen
    rw [demandClose]
    dsimp only
    generalize hD' : (D ++ D.flatMap fun (s, p) =>
      (P.filter (·.head = p)).flatMap fun c => Lit.demandsL (isContextB V) (scopeUniverse V).tail s c.body).eraseDups
      = D'
    have hDD' : ∀ d ∈ D, d ∈ D' := fun d hd => by
      rw [← hD', List.mem_eraseDups]; exact List.mem_append.2 (Or.inl hd)
    have hnew : ∀ d ∈ D, ∀ c ∈ P, c.head = d.2 →
        ∀ e ∈ Lit.demandsL (isContextB V) (scopeUniverse V).tail d.1 c.body, e ∈ D' := by
      intro d hd c hc hh e he
      rw [← hD', List.mem_eraseDups, List.mem_append]
      right
      rw [List.mem_flatMap]
      obtain ⟨s, p⟩ := d
      exact ⟨(s, p), hd, List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hc, by simpa using hh⟩, he⟩⟩
    have hInv' : Inv P V D0 D' := by
      intro e he
      rw [← hD', List.mem_eraseDups, List.mem_append] at he
      rcases he with he | he
      · exact hI e he
      · simp only [List.mem_flatMap] at he
        obtain ⟨⟨s, p⟩, hsp, c, hc, hdd⟩ := he
        have hcm := List.mem_filter.1 hc
        exact new_inv P V D0 hI hsp hcm.1 (by simpa using hcm.2) hdd
    have hnd' : D'.Nodup := hD' ▸ Query.nodup_eraseDups _
    have hle : D.length ≤ D'.length := List.Nodup.length_le_of_subset hnd hDD'
    split
    · rename_i heq
      have hsup := PerfProof.sup_of_len D D' hnd hDD' hnd' (by omega)
      refine ⟨fun d hd => hd, ?_, hI⟩
      intro d hd c hc hh e he
      exact hsup e (hnew d hd c hc hh e he)
    · rename_i hne
      obtain ⟨h1, h2, h3⟩ := ih D' hnd' hInv' (by omega)
      exact ⟨fun d hd => h1 d (hDD' d hd), h2, h3⟩

end Close

theorem demanded_closure (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause)
    (hs : isContextB (view g a) s = true) :
    (∀ d ∈ demanded P g a s goal, isContextB (view g a) d.1 = true) ∧
    (∀ d ∈ demanded P g a s goal, ∀ c ∈ P, c.head = d.2 →
      ∀ e ∈ Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail d.1 c.body,
        e ∈ demanded P g a s goal) ∧
    (∀ d ∈ demanded P g a s goal, ∀ c ∈ P, c.head = d.2 → d ∈ allPairs P (view g a)) := by
  have hk : ∀ x, isContextB (view g a) x = true → isContextB (view g a) x = true := fun _ h => h
  have hv : ∀ x ∈ (scopeUniverse (view g a)).tail, isContextB (view g a) x = true := by
    intro x hx
    simp only [scopeUniverse, List.tail_cons, List.mem_map, List.mem_eraseDups, List.mem_filter] at hx
    obtain ⟨m, ⟨e, ⟨he, hc⟩, rfl⟩, rfl⟩ := hx
    simpa [isContextB] using hc
  have hnd : ((Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail s goal.body).eraseDups).Nodup :=
    Query.nodup_eraseDups _
  have hI0 : Inv P (view g a) ((Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail s goal.body).eraseDups)
      ((Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail s goal.body).eraseDups) := by
    intro d hd
    have hd' := (List.mem_eraseDups).1 hd
    exact ⟨AdomProof.demandsL_ctx hk hv hs _ d hd',
      (demandsL_pred _ _ s goal.body false d hd').1, Or.inl hd⟩
  have hlen : ((Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail s goal.body).eraseDups).length +
      (allPairs P (view g a)).length <
      ((Lit.demandsL (isContextB (view g a)) (scopeUniverse (view g a)).tail s goal.body).eraseDups).length +
      (((scopeUniverse (view g a)).length + 1) * ((nodes P).length + 1) + 1) := by
    rw [length_allPairs]
    have := Nat.mul_le_mul (Nat.le_add_right (scopeUniverse (view g a)).length 1) (Nat.le_add_right (nodes P).length 1)
    omega
  obtain ⟨_, hcl, hinv⟩ := demandClose_closed P (view g a) _ _ _ hnd hI0 hlen
  unfold demanded
  dsimp only
  refine ⟨fun d hd => (hinv d hd).1, hcl, ?_⟩
  intro d hd c hc hh
  exact pair_mem (hinv d hd).1 hc hh (hinv d hd).2.1

end ClosureProof

-- @tg: verifies:: [[openspec:reasoning#Demand-driven evaluation]] {level: proof}
/-- Demand changes cost, not answers: on every demanded pair the naive
evaluator over the demanded pairs agrees with the perfect model (when every predicate has one
arity, which the fuel bound needs). -/
theorem answers_demand (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause) (I : FactSet)
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length) :
    IsContext (view g a) s → IsPerfect P g a I →
    ∀ s' p, (s', p) ∈ demanded P g a s goal →
      ∀ ts, (s', p, ts) ∈ naive P g a (demanded P g a s goal) ↔ (s', p, ts) ∈ I := by
  intro hs hI s' p hd ts
  obtain ⟨S, hS, _⟩ := id hI
  have hStrat := stratify_stratified P S hS
  obtain ⟨hctx, hdc, hDA⟩ := ClosureProof.demanded_closure P g a s goal hs
  exact DemandProof.demand_agree P g a _ I hctx hdc hDA h1 hStrat hI (s', p, ts) hd


/-! ### Proof of `answers_perm`: clause order changes no list `answers` builds

`stratify` reads the rule base through `nodes` (sorted, so equal), the members of
`edges` and reachability; `relax` folds with `max`. `normFacts` and `normTuples` sort
by an injective key, so they depend only on members: `naive` over the demanded
pairs is the same list for both orders, given equal fuel (one arity per predicate
makes `arity`, and so `naiveFuel`, order-free). -/

namespace PermProof
open Metastrudel.Eval (Subst)

theorem pairwise_eraseDups {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop} :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.Pairwise R → l.eraseDups.Pairwise R
  | 0, [], _, _ => by simp
  | n + 1, [], _, _ => by simp
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, x :: xs, h, hp => by
    rw [List.eraseDups_cons, List.pairwise_cons]
    rw [List.pairwise_cons] at hp
    refine ⟨fun y hy => hp.1 y ?_, pairwise_eraseDups n _ ?_ (hp.2.filter _)⟩
    · exact (List.mem_filter.mp (List.mem_eraseDups.mp hy)).1
    · have := List.length_filter_le (fun b => !b == x) xs
      simp at h; omega

/-- Two duplicate-free lists sorted by an antisymmetric order with the same members are equal. -/
theorem eq_of_sorted {α : Type} {le : α → α → Prop} (anti : ∀ a b, le a b → le b a → a = b)
    {l₁ l₂ : List α} (d₁ : l₁.Nodup) (d₂ : l₂.Nodup) (p₁ : l₁.Pairwise le) (p₂ : l₂.Pairwise le)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun a b _ _ => anti a b) p₁ p₂ ((List.perm_ext_iff_of_nodup d₁ d₂).2 h)

/-- Sorting by an injective key and dropping duplicates depends only on the members. -/
theorem canon {α : Type} [BEq α] [LawfulBEq α] (k : α → List Int) (hk : ∀ a b, k a = k b → a = b)
    {l₁ l₂ : List α} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    (l₁.mergeSort fun a b => decide (k a ≤ k b)).eraseDups = (l₂.mergeSort fun a b => decide (k a ≤ k b)).eraseDups := by
  have htr : ∀ a b c : α, decide (k a ≤ k b) = true → decide (k b ≤ k c) = true → decide (k a ≤ k c) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact List.le_trans h1 h2
  have htot : ∀ a b : α, (decide (k a ≤ k b) || decide (k b ≤ k a)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _
  apply eq_of_sorted (le := fun a b => decide (k a ≤ k b) = true)
  · intro a b h1 h2; simp only [decide_eq_true_eq] at h1 h2; exact hk a b (List.le_antisymm h1 h2)
  · exact Query.nodup_eraseDups _
  · exact Query.nodup_eraseDups _
  · exact pairwise_eraseDups _ _ (Nat.le_refl _) (List.pairwise_mergeSort htr htot _)
  · exact pairwise_eraseDups _ _ (Nat.le_refl _) (List.pairwise_mergeSort htr htot _)
  · intro x; simp only [List.mem_eraseDups, List.mem_mergeSort]; exact h x

theorem flatMap_termK_pf : ∀ (a b : List Term) (r₁ r₂ : List Int), a.length = b.length →
    a.flatMap termK ++ r₁ = b.flatMap termK ++ r₂ → a = b ∧ r₁ = r₂
  | [], [], _, _, _, h => by simpa using h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: xs, y :: ys, r₁, r₂, hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := termK_pf x y _ _ h
    obtain ⟨rfl, rfl⟩ := flatMap_termK_pf xs ys r₁ r₂ (by simpa using hl) h'
    exact ⟨rfl, rfl⟩

theorem tupleK_inj (a b : List Term) (h : tupleK a = tupleK b) : a = b := by
  simp only [tupleK, List.cons.injEq] at h
  exact (flatMap_termK_pf a b [] [] (by omega) (by simpa using h.2)).1

theorem tupleK_eq_iff {a b : List Term} : tupleK a = tupleK b ↔ a = b :=
  ⟨tupleK_inj a b, fun h => h ▸ rfl⟩

theorem raw_eq_iff {x y : Id} : ((x.raw : Int) = (y.raw : Int)) ↔ x = y := by
  cases x; cases y; simp only [Id.mk.injEq]; exact Int.natCast_inj

theorem factKey_inj (a b : Scope × Id × List Term) (h : factKey a = factKey b) : a = b := by
  obtain ⟨s, p, ts⟩ := a; obtain ⟨s', p', ts'⟩ := b
  cases s <;> cases s' <;> simp [factKey, scopeK, tupleK_eq_iff, raw_eq_iff] at h ⊢ <;> simp_all

theorem sortIds_congr {l₁ l₂ : List Id} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : sortIds l₁ = sortIds l₂ := by
  have htr : ∀ a b c : Id, decide (a.raw ≤ b.raw) = true → decide (b.raw ≤ c.raw) = true → decide (a.raw ≤ c.raw) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  have htot : ∀ a b : Id, (decide (a.raw ≤ b.raw) || decide (b.raw ≤ a.raw)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  unfold sortIds
  apply eq_of_sorted (le := fun a b : Id => decide (a.raw ≤ b.raw) = true)
  · intro a b h1 h2; simp only [decide_eq_true_eq] at h1 h2; cases a; cases b; simp only [Id.mk.injEq] at *; omega
  · exact (List.mergeSort_perm _ _).nodup_iff.2 (Query.nodup_eraseDups _)
  · exact (List.mergeSort_perm _ _).nodup_iff.2 (Query.nodup_eraseDups _)
  · exact List.pairwise_mergeSort htr htot _
  · exact List.pairwise_mergeSort htr htot _
  · intro x; simp only [List.mem_mergeSort, List.mem_eraseDups]; exact h x

theorem dstar_of {Q Q' : List DClause} (hd : ∀ p q, Dep Q p q → Dep Q' p q) {p q : Id} :
    DependsStar Q p q → DependsStar Q' p q
  | .refl _ => .refl _
  | .step d r => .step (hd _ _ d) (dstar_of hd r)

theorem lookup_map_none {β : Type} (N : List Id) (f : Id → β) (b : Id) (hb : b ∉ N) :
    (N.map fun p => (p, f p)).lookup b = none := by
  induction N with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.map_cons, List.lookup]
    have hne : b ≠ q := fun e => hb (e ▸ List.mem_cons_self)
    have : (b == q) = false := by simpa using hne
    simp only [this]
    exact ih (fun hm => hb (List.mem_cons_of_mem _ hm))

section
variable {P P' : List DClause} (h : P.Perm P')
include h

theorem edges_perm : (edges P).Perm (edges P') := h.flatMap_right _

theorem nodes_eq : nodes P = nodes P' := by
  unfold nodes
  apply sortIds_congr
  intro x
  exact (((h.filter _).map _).append ((edges_perm h).map _)).mem_iff

theorem dep_iff {p q : Id} : Dep P p q ↔ Dep P' p q := by
  unfold Dep; simp only [(edges_perm h).mem_iff]

theorem plus_iff {p x : Id} : Plus P p x ↔ Plus P' p x := by
  constructor
  · rintro ⟨y, hy, hr⟩
    exact ⟨y, (dep_iff h).1 hy, dstar_of (fun _ _ => (dep_iff h).1) hr⟩
  · rintro ⟨y, hy, hr⟩
    exact ⟨y, (dep_iff h).2 hy, dstar_of (fun _ _ => (dep_iff h).2) hr⟩

theorem Rfn_contains (p q : Id) : (Rfn P p).contains q = (Rfn P' p).contains q := by
  by_cases hp : p ∈ nodes P
  · have hp' : p ∈ nodes P' := nodes_eq h ▸ hp
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, List.contains_iff_mem, Rfn_mem P hp, Rfn_mem P' hp', plus_iff h]
  · have hp' : p ∉ nodes P' := nodes_eq h ▸ hp
    unfold Rfn
    rw [lookup_map_none _ _ _ hp, lookup_map_none _ _ _ hp']

theorem compsOf_eq : compsOf P = compsOf P' := by
  unfold compsOf sccs
  rw [nodes_eq h]
  simp only [Rfn_contains h]

end

theorem relax_perm {C : List (List Id)} {E E' : List (Id × Id × Bool)} (hE : E.Perm E') (w : Bool → Nat) :
    ∀ n l, relax (compDeps C E) w n l = relax (compDeps C E') w n l
  | 0, l => rfl
  | n + 1, l => by
    simp only [relax]
    have : (compDeps C E).map (fun ds => ds.foldl (fun m x => max m (l.getD x.1 0 + w x.2)) 0) =
        (compDeps C E').map (fun ds => ds.foldl (fun m x => max m (l.getD x.1 0 + w x.2)) 0) := by
      unfold compDeps
      simp only [List.map_map]
      apply List.map_congr_left
      intro comp _
      simp only [Function.comp]
      apply List.Perm.foldl_eq' (hE.filterMap _)
      intro x _ y _ z
      omega
    rw [this]
    exact relax_perm hE w n _

theorem strataOf_perm {C : List (List Id)} {E E' : List (Id × Id × Bool)} (hE : E.Perm E') :
    strataOf C E = strataOf C E' := by
  unfold strataOf
  simp only [relax_perm hE]

theorem stratify_ok_of {P P' : List DClause} (h : P.Perm P') (S : List (List (List Id))) :
    stratify P = .ok S → stratify P' = .ok S := by
  intro hS
  obtain ⟨hSe, hneg⟩ := stratify_ok_data P S hS
  unfold stratify
  simp only
  split
  · next a b n hf =>
    exfalso
    have hm := (edges_perm h).symm.mem_iff.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    change (n && (a == b || (Rfn P' b).contains a)) = true at hp
    rw [← Rfn_contains h] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hp
    obtain ⟨rfl, hp⟩ := hp
    have := hneg a b hm
    rcases hp with hp | hp
    · exact this.1 hp
    · exact this.2 hp
  · rw [hSe]
    exact congrArg Except.ok ((congrArg (strataOf · (edges P)) (compsOf_eq h)).trans (strataOf_perm (edges_perm h))).symm

section Dom
variable (E : Env) (d' : List Term) (hd : ∀ t, t ∈ d' ↔ t ∈ E.dom)
include hd

theorem termCands_dom (s : Scope) (σ : Subst) (x : DTerm) (q : Term × Subst) :
    q ∈ termCands { E with dom := d' } s σ x ↔ q ∈ termCands E s σ x := by
  unfold termCands
  split
  · exact Iff.rfl
  · simp only [List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, (hd t).1 ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, (hd t).2 ht, rfl⟩
  · exact Iff.rfl

theorem evalOf_dom (s : Scope) (σ : Subst) (args : List DTerm) (σ' : Subst) :
    σ' ∈ evalOf { E with dom := d' } s σ args ↔ σ' ∈ evalOf E s σ args := by
  unfold evalOf
  split
  · rename_i sc x t
    cases sc <;> simp only [List.mem_flatMap, List.mem_filterMap, termCands_dom E d' hd, Prod.exists] <;> rfl
  · exact Iff.rfl

end Dom

mutual
theorem evalLit_dom (E : Env) (d' : List Term) (hd : ∀ t, t ∈ d' ↔ t ∈ E.dom) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (l : Lit) (σ' : Subst), σ' ∈ evalLit { E with dom := d' } b s σ l ↔ σ' ∈ evalLit E b s σ l
  | σ, .match_ m, σ' => Iff.rfl
  | σ, .call p args, σ' => by
    by_cases hof : p = Eval.Builtin.of
    · simp only [evalLit, hof, ite_true]; exact evalOf_dom E d' hd s σ args σ'
    · simp only [evalLit, hof, ite_false]
  | σ, .cmp op a c, σ' => Iff.rfl
  | σ, .neg body, σ' => by
    have hemp := isEmpty_congr (evalLits_dom E d' hd true s σ body)
    simp only [evalLit, hemp]
  | σ, .or l r, σ' => by
    simp only [evalLit, List.mem_append]
    rw [evalLits_dom E d' hd b s σ l σ', evalLits_dom E d' hd b s σ r σ']
  | σ, .scoped m body, σ' => by
    simp only [evalLit]
    cases scopeOf s σ m with
    | none => exact Iff.rfl
    | some s' =>
      simp only
      by_cases hc : isContextB E.V s' = true
      · simp only [hc, ite_true]; exact evalLits_dom E d' hd b s' σ body σ'
      · simp only [hc, ite_false, Bool.false_eq_true]
theorem evalLits_dom (E : Env) (d' : List Term) (hd : ∀ t, t ∈ d' ↔ t ∈ E.dom) (b : Bool) (s : Scope) :
    ∀ (σ : Subst) (ls : List Lit) (σ' : Subst), σ' ∈ evalLits { E with dom := d' } b s σ ls ↔ σ' ∈ evalLits E b s σ ls
  | σ, [], σ' => Iff.rfl
  | σ, l :: ls, σ' => by
    simp only [evalLits, List.mem_flatMap]
    constructor
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_dom E d' hd b s σ l τ).mp hτ, (evalLits_dom E d' hd b s τ ls σ').mp hr⟩
    · rintro ⟨τ, hτ, hr⟩
      exact ⟨τ, (evalLit_dom E d' hd b s σ l τ).mpr hτ, (evalLits_dom E d' hd b s τ ls σ').mpr hr⟩
end

theorem evalClause_dom (E : Env) (d' : List Term) (hd : ∀ t, t ∈ d' ↔ t ∈ E.dom) (s : Scope) (c : DClause)
    (ts : List Term) : ts ∈ evalClause { E with dom := d' } s c ↔ ts ∈ evalClause E s c := by
  unfold evalClause
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨σ, hσ, hm⟩; exact ⟨σ, (evalLits_dom E d' hd false s _ c.body σ).mp hσ, hm⟩
  · rintro ⟨σ, hσ, hm⟩; exact ⟨σ, (evalLits_dom E d' hd false s _ c.body σ).mpr hσ, hm⟩

theorem tpOn_perm {Pc Pc' : List DClause} (hP : ∀ c, c ∈ Pc ↔ c ∈ Pc') (V : List Element) {dom dom' : List Term}
    (hd : ∀ t, t ∈ dom' ↔ t ∈ dom) {D D' : List (Scope × Id)} (hD : ∀ d, d ∈ D ↔ d ∈ D') (lower I : FactSet)
    (f : Scope × Id × List Term) : f ∈ tpOn Pc V dom D lower I ↔ f ∈ tpOn Pc' V dom' D' lower I := by
  simp only [tpOn, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨d, hd0, c, ⟨hc, hh⟩, t, ht, rfl⟩
    exact ⟨d, (hD d).1 hd0, c, ⟨(hP c).1 hc, hh⟩, t, (evalClause_dom ⟨V, dom, I, lower⟩ dom' hd _ c t).mpr ht, rfl⟩
  · rintro ⟨d, hd0, c, ⟨hc, hh⟩, t, ht, rfl⟩
    exact ⟨d, (hD d).2 hd0, c, ⟨(hP c).2 hc, hh⟩, t, (evalClause_dom ⟨V, dom, I, lower⟩ dom' hd _ c t).mp ht, rfl⟩

theorem normFacts_congr {F F' : FactSet} (h : ∀ x, x ∈ F ↔ x ∈ F') : normFacts F = normFacts F' :=
  canon factKey factKey_inj h

theorem normTuples_congr {L L' : List (List Term)} (h : ∀ x, x ∈ L ↔ x ∈ L') : normTuples L = normTuples L' :=
  canon tupleK tupleK_inj h

theorem iter_congr (f f' : FactSet → FactSet) (hf : ∀ J, normFacts (J ++ f J) = normFacts (J ++ f' J)) :
    ∀ n J, iter f n J = iter f' n J
  | 0, _ => rfl
  | n + 1, J => by
    simp only [iter]
    rw [hf J, iter_congr f f' hf n]

theorem adom_perm {P P' : List DClause} (h : P.Perm P') (V : List Element) (t : Term) :
    t ∈ adom P' V ↔ t ∈ adom P V := by
  unfold adom
  simp only [List.mem_eraseDups, List.mem_append, (h.flatMap_right DClause.consts).mem_iff]

theorem naiveWith_perm {P P' : List DClause} (h : P.Perm P') (g : Graph) (a : AsOf) {D D' : List (Scope × Id)}
    (hD : ∀ d, d ∈ D ↔ d ∈ D') (fuel : Nat) : naiveWith P g a D fuel = naiveWith P' g a D' fuel := by
  unfold naiveWith
  cases hS : stratify P with
  | error e =>
    cases hS' : stratify P' with
    | error e' => rfl
    | ok S => rw [stratify_ok_of h.symm S hS'] at hS; cases hS
  | ok S =>
    rw [stratify_ok_of h S hS]
    simp only
    congr 1
    funext lower st
    congr 2
    apply iter_congr
    intro J
    apply normFacts_congr
    intro x
    simp only [List.mem_append]
    exact or_congr Iff.rfl (tpOn_perm (fun c => (h.filter _).mem_iff) (view g a) (adom_perm h (view g a))
      (fun d => by simp only [pairsOn, List.mem_filter, hD d]) lower (lower ++ J) x)

theorem demandClose_perm {P P' : List DClause} (h : P.Perm P') (keep : Scope → Bool) (vars : List Scope) :
    ∀ (n : Nat) (D D' : List (Scope × Id)), D.Nodup → D'.Nodup → (∀ d, d ∈ D ↔ d ∈ D') →
      (demandClose P keep vars n D).Nodup ∧ (demandClose P' keep vars n D').Nodup ∧
        ∀ d, d ∈ demandClose P keep vars n D ↔ d ∈ demandClose P' keep vars n D'
  | 0, _, _, h1, h2, hm => ⟨h1, h2, hm⟩
  | n + 1, D, D', h1, h2, hm => by
    simp only [demandClose]
    generalize hX : (D ++ D.flatMap fun (s, p) =>
      (P.filter (·.head = p)).flatMap fun c => Lit.demandsL keep vars s c.body).eraseDups = X
    generalize hX' : (D' ++ D'.flatMap fun (s, p) =>
      (P'.filter (·.head = p)).flatMap fun c => Lit.demandsL keep vars s c.body).eraseDups = X'
    have nX : X.Nodup := hX ▸ Query.nodup_eraseDups _
    have nX' : X'.Nodup := hX' ▸ Query.nodup_eraseDups _
    have mX : ∀ d, d ∈ X ↔ d ∈ X' := by
      intro d; rw [← hX, ← hX']
      simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_filter, h.mem_iff, hm]
    have lX : X.length = X'.length := ((List.perm_ext_iff_of_nodup nX nX').2 mX).length_eq
    have lD : D.length = D'.length := ((List.perm_ext_iff_of_nodup h1 h2).2 hm).length_eq
    by_cases hc : X.length = D.length
    · have hc' : X'.length = D'.length := by omega
      simp only [hc, hc', ite_true]
      exact ⟨h1, h2, hm⟩
    · have hc' : ¬ X'.length = D'.length := by omega
      simp only [hc, hc', ite_false]
      exact demandClose_perm h keep vars n X X' nX nX' mX

theorem demanded_perm {P P' : List DClause} (h : P.Perm P') (g : Graph) (a : AsOf) (s : Scope) (goal : DClause) :
    (demanded P g a s goal).Nodup ∧ (demanded P' g a s goal).Nodup ∧
      ∀ d, d ∈ demanded P g a s goal ↔ d ∈ demanded P' g a s goal := by
  unfold demanded
  simp only
  rw [nodes_eq h]
  exact demandClose_perm h _ _ _ _ _ (Query.nodup_eraseDups _) (Query.nodup_eraseDups _) (fun _ => Iff.rfl)

theorem arity_perm {P P' : List DClause} (h : P.Perm P')
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length) (p : Id) :
    arity P p = arity P' p := by
  unfold arity
  cases hf : P.find? (·.head = p) with
  | none =>
    cases hf' : P'.find? (·.head = p) with
    | none => rfl
    | some c =>
      exfalso
      have h0 := List.find?_eq_none.1 hf c (h.mem_iff.2 (List.mem_of_find?_eq_some hf'))
      have h2 := List.find?_some hf'
      exact h0 h2
  | some c =>
    cases hf' : P'.find? (·.head = p) with
    | none =>
      exfalso
      have h0 := List.find?_eq_none.1 hf' c (h.mem_iff.1 (List.mem_of_find?_eq_some hf))
      have h2 := List.find?_some hf
      exact h0 h2
    | some c' =>
      have e1 := List.find?_some hf
      have e2 := List.find?_some hf'
      simp only [decide_eq_true_eq] at e1 e2
      simp only [Option.map_some, Option.getD_some]
      exact h1 c (List.mem_of_find?_eq_some hf) c' (h.mem_iff.2 (List.mem_of_find?_eq_some hf')) (e1.trans e2.symm)

theorem naiveFuel_perm {P P' : List DClause} (h : P.Perm P')
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length) (g : Graph) (a : AsOf)
    {D D' : List (Scope × Id)} (hD : D.Perm D') : naiveFuel P g a D = naiveFuel P' g a D' := by
  have hl : (adom P (view g a)).length = (adom P' (view g a)).length :=
    ((List.perm_ext_iff_of_nodup (Query.nodup_eraseDups _) (Query.nodup_eraseDups _)).2
      (fun t => (adom_perm h (view g a) t).symm)).length_eq
  unfold naiveFuel
  rw [hl]
  simp only [arity_perm h h1]
  exact hD.foldl_eq' (fun _ _ _ _ _ => by omega) 0

end PermProof

-- @tg: verifies:: [[openspec:reasoning#Answers are sets]] {level: proof}
/-- Answers do not depend on clause order (when every predicate has one arity, which
makes the fuel bound order-free). -/
theorem answers_perm (P P' : List DClause) (g : Graph) (a : AsOf) (s : Scope) (goal : DClause)
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length) :
    P.Perm P' → answers P g a s goal = answers P' g a s goal := by
  intro h
  obtain ⟨n1, n2, hm⟩ := PermProof.demanded_perm h g a s goal
  have hM : naive P g a (demanded P g a s goal) = naive P' g a (demanded P' g a s goal) := by
    unfold naive
    rw [PermProof.naiveFuel_perm h h1 g a ((List.perm_ext_iff_of_nodup n1 n2).2 hm)]
    exact PermProof.naiveWith_perm h g a hm _
  unfold answers
  simp only [hM]
  split
  · apply PermProof.normTuples_congr
    intro ts
    exact PermProof.evalClause_dom ⟨view g a, adom P' (view g a), _, _⟩ (adom P (view g a))
      (fun t => PermProof.adom_perm h.symm (view g a) t) s goal ts
  · rfl

end Metastrudel.Datalog
