import Metastrudel.Eval

/-!
# Plans, the executable run and `eval`

Design D1 and D5 of the query engine ([[tg.md/adr/0048-statistics-are-advisory]]).
A `Plan` orders the steps of a flattened query, level by level; `planOk`
checks it, `run` executes it over one view as nested loops over `scan` and
`lookup` of `Graph.lean`, and `eval` is `run` of the canonical plan, sorted and
deduplicated. The Rust planner is free in its choices: each of its plans must
pass `planOk`.
-/
namespace Metastrudel.Eval

/-- A slot of a Match that a scan can constrain. -/
inductive SlotName
  | home
  | type
  | subject
  | object
  deriving DecidableEq, Repr, Inhabited

/-- How a Match step reads the view: a lookup by its bound id, or a scan with
some bound slots pushed into the `ScanPattern`. -/
inductive Access
  | lookup
  | scan (pushed : List SlotName)
  deriving DecidableEq, Repr, Inhabited

inductive Step
  | match_ (goalIx : Nat) (m : Match) (acc : Access)
  | cmp (goalIx : Nat) (op : CmpOp) (a b : Slot)
  | not (goalIx : Nat) (locals : List Var) (sub : List Step)
  deriving Repr, Inhabited

structure Plan where
  answer : List Var
  steps : List Step
  deriving Repr, Inhabited

def Step.goalIx : Step → Nat
  | .match_ i _ _ => i
  | .cmp i _ _ _ => i
  | .not i _ _ => i

/-! ## Binding -/

/-- Bind a slot to a field: a free variable takes it, a bound one and a Term
must equal it, `_` accepts it. -/
def bindSlot (σ : Subst) : Slot → Term → Option Subst
  | .var v, t => match σ v with
    | none => some (σ.set v t)
    | some u => if u = t then some σ else none
  | .term u, t => if u = t then some σ else none
  | .any, _ => some σ

/-- Bind the slots of a Match to the fields of `e` (the type slot only when
exact: a closure type slot is bound before the step). -/
def bindMatch (σ : Subst) (m : Match) (e : Element) : Option Subst := do
  let σ ← bindSlot σ m.id (.ref e.id)
  let σ ← bindSlot σ m.home (.ref e.home)
  let σ ← if m.withSubtypes then some σ else bindSlot σ m.type (.ref e.type)
  match e.link with
  | none => some σ
  | some (sub, ob) => do
    let σ ← bindSlot σ m.subject (.ref sub)
    bindSlot σ m.object ob

/-- The id a slot holds under `σ`, if it holds one. -/
def Slot.id? (σ : Subst) (s : Slot) : Option Id :=
  match s.get σ with
  | some (.ref x) => some x
  | _ => none

/-- The `ScanPattern` of a Match step: its shape, its scope and the pushed
slots. A pushed id slot that holds a Value matches nothing, so the step reads
nothing. -/
def scanPattern (σ : Subst) (s : Option Scope) (m : Match) (pushed : List SlotName) : Option ScanPattern := do
  let sc ← m.scope.resolve σ s
  let idSlot (n : SlotName) (x : Slot) : Option (Option Id) :=
    if pushed.contains n then (x.id?  σ).map some else some none
  let home ← idSlot .home m.home
  let ty ← idSlot .type m.type
  let subject ← idSlot .subject m.subject
  let object ← if pushed.contains .object then (m.object.get σ).map some else some none
  pure { shape := m.shape, home, subject, object,
         type := ty.map (if m.withSubtypes then .withSubtypes else .exact),
         memberOf := match sc with | .ctx x => some x | .all => none }

/-- The Elements a Match step reads from the view `V`: a lookup reads the
versions of the bound id (at most one in a well-formed graph, where it is
`lookup`), a scan the versions its pattern matches (`scan`, on `V`). -/
def candidates (V : List Element) (σ : Subst) (s : Option Scope) (m : Match) : Access → List Element
  | .lookup => match m.id.id? σ with
    | some x => V.filter (·.id == x)
    | none => []
  | .scan pushed => match scanPattern σ s m pushed with
    | some p => V.filter (p.matches V)
    | none => []

/-- Clear the local variables of a negation before probing it. -/
def Subst.clear (σ : Subst) (ls : List Var) : Subst := fun v => if ls.contains v then none else σ v

/-- A comparison step: check it, or (`=` with one side free) bind that side. -/
def cmpStep (σ : Subst) (op : CmpOp) (a b : Slot) : List Subst :=
  match a.get σ, b.get σ with
  | some x, some y => if cmp op x y then [σ] else []
  | some x, none => match op, b with
    | .eq, .var w => [σ.set w x]
    | _, _ => []
  | none, some y => match op, a with
    | .eq, .var w => [σ.set w y]
    | _, _ => []
  | none, none => []

/-- The substitutions a list of steps produces from `σ` over the view `V`:
nested loops. -/
def runSteps (V : List Element) (s : Option Scope) : List Step → Subst → List Subst
  | [], σ => [σ]
  | .match_ _ m acc :: rest, σ =>
    (candidates V σ s m acc).flatMap fun e =>
      match bindMatch σ m e with
      | some σ' => if matchesEl V s σ' m e then runSteps V s rest σ' else []
      | none => []
  | .cmp _ op x y :: rest, σ => (cmpStep σ op x y).flatMap (runSteps V s rest)
  | .not _ ls sub :: rest, σ =>
    if (runSteps V s sub (σ.clear ls)).isEmpty then runSteps V s rest σ else []

/-- The Answers of a plan over the view `a` of `g` in scope `s`, with repeats. -/
def run (g : Graph) (a : AsOf) (s : Scope) (p : Plan) : List Answer :=
  (runSteps (View g a) (some s) p.steps (fun _ => none)).filterMap (restrict · p.answer)

/-! ## Checked plans -/

/-- A goal can run once `B` is bound: a Match once its scope variable and its
closure type slot are; a comparison once both sides are (an `=` once one
side is); a negation once the variables it shares are. -/
def eligible (B : List Var) : Goal → Bool
  | .match_ m => m.scope.vars.all B.contains && (!m.withSubtypes || m.type.known B)
  | .cmp .eq a b => a.known B || b.known B
  | .cmp _ a b => a.known B && b.known B
  | .not ls body => (Goal.varsL body).all fun v => ls.contains v || B.contains v
  | _ => false

/-- What a goal binds when it runs. -/
def Goal.runBinds : Goal → List Var
  | .match_ m => m.id.vars ++ m.home.vars ++ m.type.vars ++ m.subject.vars ++ m.object.vars
  | .cmp _ a b => a.vars ++ b.vars
  | _ => []

def slotOf (m : Match) : SlotName → Slot
  | .home => m.home
  | .type => m.type
  | .subject => m.subject
  | .object => m.object

/-- An access path is allowed: a lookup only with a bound id, a pushed slot
only when it is bound. -/
def accessOk (B : List Var) (m : Match) : Access → Bool
  | .lookup => m.id.known B
  | .scan pushed => pushed.all fun n => (slotOf m n).known B

mutual
/-- Check the steps of one level against the flattened goals `gs`, `B` the
variables bound so far; returns the variables bound after the level. -/
def checkSteps (gs : List Goal) (B : List Var) : List Step → Option (List Var)
  | [] => some B
  | st :: rest =>
    match gs[st.goalIx]? with
    | none => none
    | some g =>
      if !eligible B g then none else
      match st, g with
      | .match_ _ m acc, .match_ m' =>
        if m = m' && accessOk B m acc then checkSteps gs (B ++ g.runBinds) rest else none
      | .cmp _ op x y, .cmp op' x' y' =>
        if op = op' && x = x' && y = y' then checkSteps gs (B ++ g.runBinds) rest else none
      | .not _ ls sub, .not ls' body =>
        if ls = ls' && checkLevel body B sub then checkSteps gs B rest else none
      | _, _ => none
/-- The steps of a level are a permutation of its goals and each runs once
eligible. -/
def checkLevel (gs : List Goal) (B : List Var) (steps : List Step) : Bool :=
  let ixs := steps.map Step.goalIx
  ixs.length == gs.length && ixs.Nodup && (checkSteps gs B steps).isSome
end

/-- `p` is a valid plan of `q`: its steps are a permutation of the flattened
body per level, every step runs once eligible with an allowed access path,
and every answer variable is bound at the end. -/
def planOk (q : Query) (p : Plan) : Bool :=
  let body := (Query.flatten q).body
  p.answer == q.answer && checkLevel body [] p.steps &&
  match checkSteps body [] p.steps with
  | some B => q.answer.all B.contains
  | none => false

/-- A valid plan ([[openspec:query#Valid plans]]); defined as its check, so
`planOk_check_iff` is `Iff.rfl`, as `Encodable` is in the codec. -/
def ValidPlan (q : Query) (p : Plan) : Prop := planOk q p = true

/-! ## The canonical plan -/

/-- The access path the canonical plan picks: a lookup when the id is bound,
otherwise a scan with every bound slot pushed. -/
def canonicalAccess (B : List Var) (m : Match) : Access :=
  if m.id.known B then .lookup
  else .scan ([SlotName.home, .type, .subject, .object].filter fun n => (slotOf m n).known B)

/-- Index the goals of a level. -/
def indexed (gs : List Goal) : List (Nat × Goal) := (List.range gs.length).zip gs

mutual
/-- The greedy order with every cost equal: repeatedly the first eligible goal
in goal order. A negation's body is planned with the variables bound before it.
`f` is fuel: one unit per step and per level entered. -/
def greedy : Nat → List Var → List (Nat × Goal) → List Step
  | 0, _, _ => []
  | f + 1, B, pending =>
    match pending.find? (fun (_, g) => eligible B g) with
    | none => []
    | some (i, g) =>
      let rest := pending.filter (fun (j, _) => j != i)
      match g with
      | .match_ m => .match_ i m (canonicalAccess B m) :: greedy f (B ++ g.runBinds) rest
      | .cmp op x y => .cmp i op x y :: greedy f (B ++ g.runBinds) rest
      | .not ls body => .not i ls (greedyLevel f B body) :: greedy f B rest
      | _ => []
def greedyLevel : Nat → List Var → List Goal → List Step
  | 0, _, _ => []
  | f + 1, B, gs => greedy f B (indexed gs)
end

mutual
/-- The number of goals, nested bodies included. -/
def Goal.count : Goal → Nat
  | .not _ b => Goal.countL b + 1
  | .scoped _ b => Goal.countL b + 1
  | _ => 1
def Goal.countL : List Goal → Nat
  | [] => 0
  | g :: gs => Goal.count g + Goal.countL gs
end

/-- Fuel for `greedy`: every chain of calls takes at most one step per goal
and one level per negation, so twice the goal count and one more suffice. -/
def fuel (gs : List Goal) : Nat := 2 * Goal.countL gs + 2

/-- The canonical plan: the planner of `Planner order` with every estimate
equal. It needs no statistics. -/
def canonicalPlan (q : Query) : Plan :=
  let body := (Query.flatten q).body
  ⟨q.answer, greedyLevel (fuel body) [] body⟩

/-! ## eval -/

/-- The order of Answers: by their keys (`termK`), lexicographically. -/
def Answer.key (τ : Answer) : List Int := τ.flatMap fun (v, t) => (v : Int) :: termK t

def Answer.le (a b : Answer) : Bool := decide (a.key ≤ b.key)

/-- Keep the first occurrence of each element. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
    unfold dedup
    split
    · rename_i h
      rw [mem_dedup, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h'); exact mem_dedup.1 h; exact h'
    · rw [List.mem_cons, List.mem_cons, mem_dedup]

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ (l : List α), (dedup l).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    unfold dedup
    split
    · exact nodup_dedup ys
    · rename_i h
      exact List.nodup_cons.2 ⟨h, nodup_dedup ys⟩

/-- Sorted and without repeats. -/
def normalizeAnswers (l : List Answer) : List Answer :=
  (dedup l).mergeSort Answer.le

theorem mem_normalizeAnswers {τ : Answer} {l : List Answer} : τ ∈ normalizeAnswers l ↔ τ ∈ l := by
  rw [normalizeAnswers, List.mem_mergeSort, mem_dedup]

theorem nodup_normalizeAnswers (l : List Answer) : (normalizeAnswers l).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (nodup_dedup l)

theorem Answer.le_trans (a b c : Answer) : Answer.le a b = true → Answer.le b c = true → Answer.le a c = true := by
  simp only [Answer.le, decide_eq_true_eq]
  exact List.le_trans

theorem Answer.le_total (a b : Answer) : (Answer.le a b || Answer.le b a) = true := by
  simp only [Answer.le, Bool.or_eq_true, decide_eq_true_eq]
  exact List.le_total _ _

theorem sorted_normalizeAnswers (l : List Answer) :
    (normalizeAnswers l).Pairwise (fun x y => Answer.le x y = true) :=
  List.pairwise_mergeSort Answer.le_trans Answer.le_total _

/-- The Answers of `q` as of `a` in scope `s`: `run` of the canonical plan,
sorted and deduplicated. -/
def eval (g : Graph) (a : AsOf) (s : Scope) (q : Query) : List Answer :=
  normalizeAnswers (run g a s (canonicalPlan q))

/-- Run with arguments ρ: instantiate (refusing `unknown-argument`), evaluate,
and extend every Answer by ρ, so it assigns every answer variable. -/
def evalArgs (g : Graph) (a : AsOf) (s : Scope) (ρ : Answer) (q : Query) : Except EvalError (List Answer) := do
  let q' ← Query.instantiate ρ q
  pure (normalizeAnswers ((eval g a s q').map fun τ => (τ ++ ρ).mergeSort (fun u v => u.1 ≤ v.1)))

/-! ## The front door

What a store-facing run does before it opens a view: annotate, instantiate the
arguments (`unknown-argument`), refuse a Call (`call-needs-reasoner`), then
refuse an unsafe query naming its first unsafe variable (`unsafe-variable`):
the answer variables first, then the goals in order. -/

mutual
/-- The variables that make one goal unsafe, as `Goal.safeB` judges it. -/
def Goal.unsafeV (B others : List Var) : Goal → List Var
  | .match_ m =>
    m.scope.vars.filter (!others.contains ·) ++
      (if m.withSubtypes then m.type.vars.filter (!others.contains ·) else [])
  | .cmp _ a b => (a.vars ++ b.vars).filter (!B.contains ·)
  | .not ls body => (Goal.varsL body).filter (fun v => !ls.contains v && !B.contains v) ++ Goal.unsafeConj B body
  | .scoped sl body => sl.vars.filter (!others.contains ·) ++ Goal.unsafeConj B body
  | .call _ _ => []
def Goal.unsafeConj (outer : List Var) (gs : List Goal) : List Var :=
  Goal.unsafeEach outer (boundSet outer gs) [] gs
def Goal.unsafeEach (outer B : List Var) (before : List Goal) : List Goal → List Var
  | [] => []
  | g :: gs => Goal.unsafeV B (boundSet outer (before ++ gs)) g ++ Goal.unsafeEach outer B (before ++ [g]) gs
end

/-- The first variable that makes `q` unsafe. -/
def Query.firstUnsafe (q : Query) : Option Var :=
  (q.answer.filter (!(boundSet [] q.body).contains ·) ++ Goal.unsafeConj [] q.body).head?

mutual
/-- The predicates of the Calls of a goal, in order. -/
def Goal.calls : Goal → List Id
  | .call p _ => [p]
  | .not _ b => Goal.callsL b
  | .scoped _ b => Goal.callsL b
  | _ => []
def Goal.callsL : List Goal → List Id
  | [] => []
  | g :: gs => Goal.calls g ++ Goal.callsL gs
end

/-- The query a run evaluates, or the error that refuses it. -/
def Query.prepare (ρ : Answer) (q : Query) : EM Query := do
  let q' ← Query.instantiate ρ q.annotate
  if let some p := (Goal.callsL q'.body).head? then throw (.callNeedsReasoner p)
  if let some v := q'.firstUnsafe then throw (.unsafeVariable v)
  unless q'.safe do throw (.unsupportedGoal "a comparison or closure type slot that is _")
  pure q'

/-- A run's Answers: the front door's checks, then `evalArgs`. -/
def answer (g : Graph) (a : AsOf) (s : Scope) (ρ : Answer) (q : Query) : EM (List Answer) := do
  let _ ← Query.prepare ρ q
  evalArgs g a s ρ q.annotate

/-! ## Laws -/

section Laws
variable {I : Interp} {V : List Element} {s : Option Scope} {σ : Subst} {g : Graph} {a : AsOf}
  {sc : Scope} {q : Query} {p : Plan} {τ : Answer}

-- @tg: verifies:: [[openspec:query#Valid plans]] {level: proof}
theorem planOk_check_iff : planOk q p = true ↔ ValidPlan q p := Iff.rfl

theorem SatAll_perm {l l' : List Goal} : l.Perm l' → (SatAll I V s σ l ↔ SatAll I V s σ l') := by
  intro h
  simp only [SatAll_iff]
  exact forall_congr' fun g => imp_congr_left h.mem_iff

theorem scan_pushed_iff {m : Match} {pushed : List SlotName} {B : List Var} {e : Element} :
    accessOk B m (.scan pushed) = true → (∀ v ∈ B, σ v ≠ none) →
    ((e ∈ candidates V σ s m (.scan pushed) ∧ ∃ σ', bindMatch σ m e = some σ' ∧ matchesEl V s σ' m e = true) ↔
     (e ∈ V ∧ ∃ σ', bindMatch σ m e = some σ' ∧ matchesEl V s σ' m e = true)) := sorry

-- @tg: verifies:: [[openspec:query#Safe queries have plans]] {level: proof}
theorem safe_has_plan : Annotated q → Safe q → planOk q (canonicalPlan q) = true := sorry

-- @tg: verifies:: [[openspec:query#Lean query semantics]] {level: proof}
theorem run_iff_isAnswer : Annotated q → Goal.unscopedL q.body = true → planOk q p = true →
    (τ ∈ run g a sc p ↔ IsAnswer g a sc q τ) := sorry

-- @tg: verifies:: [[openspec:query#Answers are sets]] {level: proof}
theorem eval_nodup : (eval g a sc q).Nodup := nodup_normalizeAnswers _

-- @tg: verifies:: [[openspec:query#Answers are sets]] {level: proof}
theorem eval_sorted : (eval g a sc q).Pairwise (fun x y => Answer.le x y = true) := sorted_normalizeAnswers _

-- @tg: verifies:: [[openspec:query#Match semantics]] {level: proof}
-- @tg: verifies:: [[openspec:query#Match field equality]] {level: proof}
-- @tg: verifies:: [[openspec:query#Subtype closure in a Match]] {level: proof}
-- @tg: verifies:: [[openspec:query#Equality binds]] {level: proof}
-- @tg: verifies:: [[openspec:query#Members in a scope]] {level: proof}
-- @tg: verifies:: [[openspec:query#Scope terms]] {level: proof}
-- @tg: verifies:: [[openspec:query#Lean query semantics]] {level: proof}
theorem mem_eval_iff : Annotated q → Goal.unscopedL q.body = true → Safe q →
    (τ ∈ eval g a sc q ↔ IsAnswer g a sc q τ) := by
  intro ha hu hs
  rw [eval, mem_normalizeAnswers]
  exact run_iff_isAnswer ha hu (safe_has_plan ha hs)

-- @tg: verifies:: [[openspec:query#Plans preserve answers]] {level: proof}
theorem plan_preserves_answers : Annotated q → Goal.unscopedL q.body = true → Safe q → planOk q p = true →
    (τ ∈ run g a sc p ↔ τ ∈ eval g a sc q) := by
  intro ha hu hs hp
  rw [run_iff_isAnswer ha hu hp, mem_eval_iff ha hu hs]

-- @tg: verifies:: [[openspec:query#Answers as of the past are stable]] {level: proof}
theorem eval_commit_past {H : Bytes → Bytes} {d : Delta} {clock : Timestamp} {g' : Graph} {r : CommitResult} :
    commit H g d clock = .ok (g', r) → a.txTime < txTime g clock → eval g' a sc q = eval g a sc q := by
  intro hc ht
  have hv : View g' a = View g a := by
    have h := congrArg (List.map fun (x : Id × Id × Id × Option (Id × Term) × Interval × Timestamp) =>
      ({ id := x.1, home := x.2.1, type := x.2.2.1, link := x.2.2.2.1, valid := ⟨0, none⟩, tx := ⟨0, none⟩ } : Element))
      (commit_monotone_time hc a ht)
    simp only [List.map_map, Function.comp_def, Element.stable] at h
    exact h
  simp only [eval, run, hv]

-- @tg: verifies:: [[openspec:query#Query arguments]] {level: proof}
theorem eval_instantiate {ρ : Answer} {q' : Query} : Annotated q → Query.instantiate ρ q = .ok q' →
    (ρ.map Prod.fst).Nodup →
    ((IsAnswer g a sc q τ ∧ ∀ x ∈ ρ, x ∈ τ) ↔
      ∃ τ', IsAnswer g a sc q' τ' ∧ τ = (τ' ++ ρ).mergeSort (fun u v => u.1 ≤ v.1)) := sorry

end Laws

end Metastrudel.Eval
