import Metastrudel.Eval
import Metastrudel.Perm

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
  /-- A Call reads the finite facts of its predicate in its scope and binds
  its arguments to each tuple. -/
  | call (goalIx : Nat) (pred : Id) (args : List Slot) (scope : ScopeRef)
  deriving Repr, Inhabited

structure Plan where
  answer : List Var
  steps : List Step
  deriving Repr, Inhabited

def Step.goalIx : Step → Nat
  | .match_ i _ _ => i
  | .cmp i _ _ _ => i
  | .not i _ _ => i
  | .call i _ _ _ => i

/-- The tuples a Call may read: the answers of the reasoner, one finite list per
scope and predicate. -/
abbrev Facts := Scope → Id → List (List Term)

/-- No Call has a tuple. -/
def noFacts : Facts := fun _ _ => []

/-- The Interp a finite `Facts` is. -/
def factsI (F : Facts) : Interp := fun sc p ts => ts ∈ F sc p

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

/-- Bind the argument slots of a Call to a tuple, as many slots as terms. -/
def bindArgs (σ : Subst) : List Slot → List Term → Option Subst
  | [], [] => some σ
  | x :: xs, t :: ts => do
    let σ ← bindSlot σ x t
    bindArgs σ xs ts
  | _, _ => none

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
def runSteps (F : Facts) (V : List Element) (s : Option Scope) : List Step → Subst → List Subst
  | [], σ => [σ]
  | .match_ _ m acc :: rest, σ =>
    (candidates V σ s m acc).flatMap fun e =>
      match bindMatch σ m e with
      | some σ' => if matchesEl V s σ' m e then runSteps F V s rest σ' else []
      | none => []
  | .cmp _ op x y :: rest, σ => (cmpStep σ op x y).flatMap (runSteps F V s rest)
  | .not _ ls sub :: rest, σ =>
    if (runSteps F V s sub (σ.clear ls)).isEmpty then runSteps F V s rest σ else []
  | .call _ p as r :: rest, σ =>
    match r.resolve σ s with
    | none => []
    | some sc => (F sc p).flatMap fun ts =>
      match bindArgs σ as ts with
      | some σ' => if as.mapM (·.get σ') = some ts then runSteps F V s rest σ' else []
      | none => []

-- @tg: implements:: [[openspec:query#Plans preserve answers]]
/-- The Answers of a plan over the view `a` of `g` in scope `s`, with repeats,
its Calls reading the finite `F`. -/
def runWith (F : Facts) (g : Graph) (a : AsOf) (s : Scope) (p : Plan) : List Answer :=
  (runSteps F (View g a) (some s) p.steps (fun _ => none)).filterMap (restrict · p.answer)

/-- The Answers of a plan with no Call facts: M3's `run`. -/
def run (g : Graph) (a : AsOf) (s : Scope) (p : Plan) : List Answer := runWith noFacts g a s p

/-! ## Checked plans -/

def slotOf (m : Match) : SlotName → Slot
  | .home => m.home
  | .type => m.type
  | .subject => m.subject
  | .object => m.object

/-- An access path is allowed: a lookup only with a bound id, a pushed slot
only when it is bound. -/
def accessOk (B : List Var) (m : Match) : Access → Bool
  | .lookup => m.id.known B
  | .scan pushed => m.scope.vars.all B.contains && pushed.all fun n => (slotOf m n).known B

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
      | .call _ p as r, .call p' as' r' =>
        if p = p' && as = as' && r = r' then checkSteps gs (B ++ g.runBinds) rest else none
      | _, _ => none
/-- The steps of a level are a permutation of its goals and each runs once
eligible. -/
def checkLevel (gs : List Goal) (B : List Var) (steps : List Step) : Bool :=
  let ixs := steps.map Step.goalIx
  ixs.length == gs.length && ixs.Nodup && (checkSteps gs B steps).isSome
end

-- @tg: implements:: [[openspec:query#Valid plans]]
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
      | .call p as r => .call i p as r :: greedy f (B ++ g.runBinds) rest
      | _ => []
def greedyLevel : Nat → List Var → List Goal → List Step
  | 0, _, _ => []
  | f + 1, B, gs => greedy f B (indexed gs)
end


/-- The canonical plan: the planner of `Planner order` with every estimate
equal. It needs no statistics. -/
def canonicalPlan (q : Query) : Plan :=
  let body := (Query.flatten q).body
  ⟨q.answer, greedyLevel (fuel body) [] body⟩

/-! ## eval -/

/-- The order of Answers: by their keys (`termK`), lexicographically. -/
def Answer.key (τ : Answer) : List Int := τ.flatMap fun (v, t) => (v : Int) :: termK t

def Answer.le (a b : Answer) : Bool := decide (a.key ≤ b.key)

theorem listInt_lt_of_le_of_ne {a b : List Int} (h₁ : a ≤ b) (h₂ : a ≠ b) : a < b :=
  Classical.byContradiction fun hn => h₂ (List.le_antisymm h₁ (List.not_lt.mp hn))

theorem listInt_le_of_lt {a b : List Int} (h : a < b) : a ≤ b :=
  List.not_lt.mpr fun h' => List.lt_irrefl _ (List.lt_trans h h')

theorem listInt_lt_of_lt_of_le {a b c : List Int} (h₁ : a < b) (h₂ : b ≤ c) : a < c :=
  Classical.byContradiction fun hn =>
    have hca : c ≤ a := List.not_lt.mp hn
    have hba : b ≤ a := List.le_trans h₂ hca
    List.lt_irrefl _ (List.le_antisymm (listInt_le_of_lt h₁) hba ▸ h₁)

/-- Two Answers with one key are equal: the key of a binding is its variable
then the prefix-free `termK` of its term. -/
theorem Answer.key_inj : ∀ {a b : Answer}, a.key = b.key → a = b
  | [], [], _ => rfl
  | [], (w, u) :: bs, h => by simp [Answer.key] at h
  | (v, t) :: as, [], h => by simp [Answer.key] at h
  | (v, t) :: as, (w, u) :: bs, h => by
    simp only [Answer.key, List.flatMap_cons, List.cons_append, List.cons.injEq,
      Int.natCast_inj] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h₂⟩ := termK_pf t u _ _ h
    have : as = bs := Answer.key_inj (a := as) (b := bs) (by simpa [Answer.key] using h₂)
    rw [this]

theorem mem_dedupAdj_iff {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ dedupAdj l ↔ x ∈ l
  | [], x => by simp [dedupAdj]
  | [a], x => by simp [dedupAdj]
  | a :: b :: rest, x => by
    have ih := mem_dedupAdj_iff (b :: rest) x
    unfold dedupAdj
    split
    · rename_i h; subst h; rw [ih]; simp
    · simp only [List.mem_cons, ih]

theorem dedupAdj_sublist {α : Type} [DecidableEq α] : ∀ (l : List α), (dedupAdj l).Sublist l
  | [] => by simp [dedupAdj]
  | [a] => by simp [dedupAdj]
  | a :: b :: rest => by
    unfold dedupAdj
    split
    · exact (dedupAdj_sublist (b :: rest)).cons a
    · exact (dedupAdj_sublist (b :: rest)).cons_cons a

/-- Adjacent duplicates removed from a list sorted by `Answer.key` leave keys
strictly increasing. -/
theorem dedupAdj_strict : ∀ (l : List Answer), l.Pairwise (fun x y => Answer.le x y = true) →
    (dedupAdj l).Pairwise (fun x y => x.key < y.key)
  | [], _ => by simp [dedupAdj]
  | [a], _ => by simp [dedupAdj]
  | a :: b :: rest, h => by
    have ih := dedupAdj_strict (b :: rest) (List.pairwise_cons.1 h).2
    unfold dedupAdj
    split
    · exact ih
    · rename_i hne
      refine List.pairwise_cons.2 ⟨fun c hc => ?_, ih⟩
      have hab : a.key ≤ b.key := by
        have := (List.pairwise_cons.1 h).1 b (by simp)
        simpa [Answer.le] using this
      have hab' : a.key < b.key := by
        exact listInt_lt_of_le_of_ne hab fun h' => hne (Answer.key_inj h')
      have hc' := (mem_dedupAdj_iff _ _).1 hc
      rcases List.mem_cons.1 hc' with rfl | hc''
      · exact hab'
      · have := (List.pairwise_cons.1 (List.pairwise_cons.1 h).2).1 c hc''
        simp only [Answer.le, decide_eq_true_eq] at this
        exact listInt_lt_of_lt_of_le hab' this

/-- Sorted and without repeats: sorted by `Answer.key`, adjacent duplicates
removed. Sorting first keeps the reference at O(n log n) in the number of raw
answers, which a membership-based deduplication was not. -/
def normalizeAnswers (l : List Answer) : List Answer :=
  dedupAdj (l.mergeSort Answer.le)

theorem mem_normalizeAnswers {τ : Answer} {l : List Answer} : τ ∈ normalizeAnswers l ↔ τ ∈ l := by
  rw [normalizeAnswers, mem_dedupAdj_iff, List.mem_mergeSort]

theorem Answer.le_trans (a b c : Answer) : Answer.le a b = true → Answer.le b c = true → Answer.le a c = true := by
  simp only [Answer.le, decide_eq_true_eq]
  exact List.le_trans

theorem Answer.le_total (a b : Answer) : (Answer.le a b || Answer.le b a) = true := by
  simp only [Answer.le, Bool.or_eq_true, decide_eq_true_eq]
  exact List.le_total _ _

theorem strict_normalizeAnswers (l : List Answer) :
    (normalizeAnswers l).Pairwise (fun x y => x.key < y.key) :=
  dedupAdj_strict _ (List.pairwise_mergeSort Answer.le_trans Answer.le_total _)

theorem nodup_normalizeAnswers (l : List Answer) : (normalizeAnswers l).Nodup :=
  (strict_normalizeAnswers l).imp fun h e => by subst e; exact List.lt_irrefl _ h

theorem sorted_normalizeAnswers (l : List Answer) :
    (normalizeAnswers l).Pairwise (fun x y => Answer.le x y = true) :=
  (strict_normalizeAnswers l).imp fun h => by simp only [Answer.le, decide_eq_true_eq]; exact listInt_le_of_lt h

-- @tg: implements:: [[openspec:query#Lean query semantics]]
-- @tg: implements:: [[openspec:query#Answers as of the past are stable]] {confidence: partial, note: "through the view as of a"}
/-- The Answers of `q` as of `a` in scope `s`: `run` of the canonical plan,
sorted and deduplicated. -/
def eval (g : Graph) (a : AsOf) (s : Scope) (q : Query) : List Answer :=
  normalizeAnswers (run g a s (canonicalPlan q))

/-- `eval` with the Calls reading the finite facts `F`. -/
def evalWith (F : Facts) (g : Graph) (a : AsOf) (s : Scope) (q : Query) : List Answer :=
  normalizeAnswers (runWith F g a s (canonicalPlan q))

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
  | .scoped sl body => sl.vars.filter (!others.contains ·) ++ Goal.unsafeConj others body
  | .call _ _ sc => sc.vars.filter (!others.contains ·)
def Goal.unsafeConj (outer : List Var) (gs : List Goal) : List Var :=
  Goal.unsafeEach outer (boundSet outer gs) [] gs
def Goal.unsafeEach (outer B : List Var) (before : List Goal) : List Goal → List Var
  | [] => []
  | g :: gs => Goal.unsafeV B (boundSet outer (before ++ gs)) g ++ Goal.unsafeEach outer B (before ++ [g]) gs
end


/-- The first variable that makes `q` unsafe: the answer variables, the goals
in order, then the variable a goal of the flattened body waits for forever. -/
def Query.firstUnsafe (q : Query) : Option Var :=
  (q.answer.filter (!(boundSet [] q.body).contains ·) ++ Goal.unsafeConj [] q.body ++ q.stuck.toList).head?

mutual
/-- The predicates of the Calls of a goal, in order. -/
def Goal.calls : Goal → List Id
  | .call p _ _ => [p]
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

/-! ## Proof helpers for the laws -/

/-! ## Helpers: substitutions -/

/-- `τ` extends `σ`: every variable `σ` binds, `τ` binds to the same Term. -/
def Ext (σ τ : Subst) : Prop := ∀ v t, σ v = some t → τ v = some t

theorem Ext.refl (σ : Subst) : Ext σ σ := fun _ _ h => h
theorem Ext.trans {σ₁ σ₂ σ₃ : Subst} (h₁ : Ext σ₁ σ₂) (h₂ : Ext σ₂ σ₃) : Ext σ₁ σ₃ :=
  fun v t h => h₂ v t (h₁ v t h)

theorem Ext.eq_of_bound {σ τ : Subst} {v : Var} (h : Ext σ τ) (hv : σ v ≠ none) : τ v = σ v := by
  cases hσ : σ v with
  | none => exact absurd hσ hv
  | some t => exact h v t hσ

theorem Slot.get_congr {σ₁ σ₂ : Subst} {x : Slot} (h : ∀ v ∈ x.vars, σ₁ v = σ₂ v) : x.get σ₁ = x.get σ₂ := by
  cases x <;> simp_all [Slot.get, Slot.vars]

theorem Slot.agrees_congr {σ₁ σ₂ : Subst} {x : Slot} {t : Term} (h : ∀ v ∈ x.vars, σ₁ v = σ₂ v) :
    x.agrees σ₁ t = x.agrees σ₂ t := by
  cases x <;> simp_all [Slot.agrees, Slot.vars]

theorem Slot.scope?_congr {σ₁ σ₂ : Subst} {x : Slot} (h : ∀ v ∈ x.vars, σ₁ v = σ₂ v) :
    x.scope? σ₁ = x.scope? σ₂ := by
  unfold Slot.scope?; rw [Slot.get_congr h]

theorem ScopeRef.resolve_congr' {σ₁ σ₂ : Subst} {s : Option Scope} {r : ScopeRef}
    (h : ∀ v ∈ r.vars, σ₁ v = σ₂ v) : r.resolve σ₁ s = r.resolve σ₂ s := by
  cases r with
  | all => rfl
  | slot x => exact Slot.scope?_congr (by simpa [ScopeRef.vars] using h)

theorem matchesEl_congr {V : List Element} {s : Option Scope} {σ₁ σ₂ : Subst} {m : Match} {e : Element}
    (h : ∀ v ∈ m.vars, σ₁ v = σ₂ v) : matchesEl V s σ₁ m e = matchesEl V s σ₂ m e := by
  simp only [Match.vars, List.mem_append] at h
  simp only [matchesEl, typeAgrees]
  rw [ScopeRef.resolve_congr' (fun v hv => h v (.inr hv)),
    Slot.agrees_congr (x := m.id) (fun v hv => h v (.inl (.inl (.inl (.inl (.inl hv)))))),
    Slot.agrees_congr (x := m.home) (fun v hv => h v (.inl (.inl (.inl (.inl (.inr hv)))))),
    Slot.agrees_congr (x := m.type) (fun v hv => h v (.inl (.inl (.inl (.inr hv))))),
    Slot.get_congr (x := m.type) (fun v hv => h v (.inl (.inl (.inl (.inr hv)))))]
  have hs : ∀ t, m.subject.agrees σ₁ t = m.subject.agrees σ₂ t :=
    fun _ => Slot.agrees_congr (fun v hv => h v (.inl (.inl (.inr hv))))
  have ho : ∀ t, m.object.agrees σ₁ t = m.object.agrees σ₂ t :=
    fun _ => Slot.agrees_congr (fun v hv => h v (.inl (.inr hv)))
  simp only [hs, ho]

theorem mapM_get_congr {σ₁ σ₂ : Subst} : ∀ (as : List Slot), (∀ v ∈ as.flatMap Slot.vars, σ₁ v = σ₂ v) →
    as.mapM (·.get σ₁) = as.mapM (·.get σ₂)
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.flatMap_cons, List.mem_append] at h
    simp only [List.mapM_cons]
    rw [Slot.get_congr (fun v hv => h v (.inl hv)), mapM_get_congr as (fun v hv => h v (.inr hv))]

mutual
theorem SatGoal_congr {I : Interp} {V : List Element} : ∀ (g : Goal) {s : Option Scope} {σ₁ σ₂ : Subst},
    (∀ v ∈ g.vars, σ₁ v = σ₂ v) → (SatGoal I V s σ₁ g ↔ SatGoal I V s σ₂ g)
  | .match_ m, s, σ₁, σ₂, h => by
    simp only [SatGoal, SatMatch]
    exact exists_congr fun e => and_congr_right fun _ => by
      rw [matchesEl_congr (by simpa [Goal.vars] using h)]
  | .cmp op a b, s, σ₁, σ₂, h => by
    simp only [Goal.vars, List.mem_append] at h
    simp only [SatGoal]
    rw [Slot.get_congr (x := a) (fun v hv => h v (.inl hv)), Slot.get_congr (x := b) (fun v hv => h v (.inr hv))]
  | .not ls b, s, σ₁, σ₂, h => by
    simp only [Goal.vars] at h
    simp only [SatGoal]
    apply not_congr
    constructor
    · rintro ⟨σ', h1, h2⟩
      refine ⟨fun v => if v ∈ ls then σ' v else σ₂ v, fun v hv => by simp [hv], (SatAll_congr b ?_).1 h2⟩
      intro v hv
      by_cases hl : v ∈ ls
      · simp [hl]
      · simp [hl, h1 v hl, h v hv]
    · rintro ⟨σ', h1, h2⟩
      refine ⟨fun v => if v ∈ ls then σ' v else σ₁ v, fun v hv => by simp [hv], (SatAll_congr b ?_).1 h2⟩
      intro v hv
      by_cases hl : v ∈ ls
      · simp [hl]
      · simp [hl, h1 v hl, h v hv]
  | .scoped sl b, s, σ₁, σ₂, h => by
    simp only [Goal.vars, List.mem_append] at h
    simp only [SatGoal]
    rw [Slot.scope?_congr (fun v hv => h v (.inl hv))]
    exact SatAll_congr b (fun v hv => h v (.inr hv))
  | .call p as sc, s, σ₁, σ₂, h => by
    simp only [Goal.vars, List.mem_append] at h
    simp only [SatGoal]
    rw [ScopeRef.resolve_congr' (fun v hv => h v (.inr hv)), mapM_get_congr as (fun v hv => h v (.inl hv))]
theorem SatAll_congr {I : Interp} {V : List Element} : ∀ (gs : List Goal) {s : Option Scope} {σ₁ σ₂ : Subst},
    (∀ v ∈ Goal.varsL gs, σ₁ v = σ₂ v) → (SatAll I V s σ₁ gs ↔ SatAll I V s σ₂ gs)
  | [], _, _, _, _ => by simp only [SatAll]
  | g :: gs, s, σ₁, σ₂, h => by
    simp only [Goal.varsL, List.mem_append] at h
    simp only [SatAll]
    exact and_congr (SatGoal_congr g (fun v hv => h v (.inl hv))) (SatAll_congr gs (fun v hv => h v (.inr hv)))
end

/-! ## Helpers: negation locals are disjoint from what is outside them -/

mutual
/-- No negation's locals meet `O`, the variables outside it. -/
def LcG (O : Var → Prop) : Goal → Prop
  | .not ls b => (∀ v ∈ ls, ¬ O v) ∧ LcL O b
  | .scoped s b => LcL (fun v => O v ∨ v ∈ s.vars) b
  | _ => True
def LcL (O : Var → Prop) : List Goal → Prop
  | [] => True
  | g :: gs => LcG (fun v => O v ∨ v ∈ Goal.varsL gs) g ∧ LcL (fun v => O v ∨ v ∈ Goal.vars g) gs
end

mutual
theorem LcG_mono : ∀ (g : Goal) {O O' : Var → Prop}, (∀ v, O' v → O v) → LcG O g → LcG O' g
  | .not ls b, O, O', h, hg => by
    simp only [LcG] at hg ⊢
    exact ⟨fun v hv ho => hg.1 v hv (h v ho), LcL_mono b h hg.2⟩
  | .scoped s b, O, O', h, hg => by
    simp only [LcG] at hg ⊢
    exact LcL_mono b (fun v => Or.imp_left (h v)) hg
  | .match_ _, _, _, _, _ => by simp [LcG]
  | .cmp _ _ _, _, _, _, _ => by simp [LcG]
  | .call _ _ _, _, _, _, _ => by simp [LcG]
theorem LcL_mono : ∀ (gs : List Goal) {O O' : Var → Prop}, (∀ v, O' v → O v) → LcL O gs → LcL O' gs
  | [], _, _, _, _ => by simp [LcL]
  | g :: gs, O, O', h, hg => by
    simp only [LcL] at hg ⊢
    exact ⟨LcG_mono g (fun v => Or.imp_left (h v)) hg.1, LcL_mono gs (fun v => Or.imp_left (h v)) hg.2⟩
end

mutual
theorem LcG_annotate : ∀ (o : List Var) (g : Goal), LcG (· ∈ o) (Goal.annotate o g)
  | o, .not _ b => by
    simp only [Goal.annotate, LcG]
    refine ⟨fun v hv ho => ?_, LcL_mono _ (fun v h => Or.inl h) (LcL_annotateL o [] b)⟩
    have := mem_sortVars.1 hv
    simp [List.mem_filter, ho] at this
  | o, .scoped s b => by
    simp only [Goal.annotate, LcG]
    exact LcL_mono _ (fun v h => by simpa using h) (LcL_annotateL (o ++ s.vars) [] b)
  | _, .match_ _ => by simp [Goal.annotate, LcG]
  | _, .cmp _ _ _ => by simp [Goal.annotate, LcG]
  | _, .call _ _ _ => by simp [Goal.annotate, LcG]
theorem LcL_annotateL : ∀ (o before : List Var) (gs : List Goal),
    LcL (fun v => v ∈ o ∨ v ∈ before) (Goal.annotateL o before gs)
  | _, _, [] => by simp [Goal.annotateL, LcL]
  | o, before, g :: gs => by
    simp only [Goal.annotateL, LcL]
    refine ⟨LcG_mono _ ?_ (LcG_annotate (o ++ before ++ Goal.varsL gs) g),
      LcL_mono _ ?_ (LcL_annotateL o (before ++ Goal.vars g) gs)⟩
    · intro v hv; rw [varsL_annotateL] at hv; simp only [List.mem_append]; grind
    · intro v hv; rw [vars_annotate] at hv; simp only [List.mem_append]; grind
end

theorem Annotated.lc {q : Query} (h : Annotated q) : LcL (· ∈ q.answer) q.body := by
  have hb : Goal.annotateL q.answer [] q.body = q.body := by
    have := congrArg Query.body h
    simpa [Query.annotate] using this
  rw [← hb]
  exact LcL_mono _ (fun v hv => .inl hv) (LcL_annotateL q.answer [] q.body)

theorem varsL_append : ∀ (l₁ l₂ : List Goal), Goal.varsL (l₁ ++ l₂) = Goal.varsL l₁ ++ Goal.varsL l₂
  | [], _ => by simp [Goal.varsL]
  | g :: l₁, l₂ => by simp [Goal.varsL, varsL_append l₁ l₂]

theorem mem_varsL {v : Var} : ∀ {gs : List Goal} {g : Goal}, g ∈ gs → v ∈ g.vars → v ∈ Goal.varsL gs
  | g' :: gs, g, hg, hv => by
    simp only [Goal.varsL, List.mem_append]
    rcases List.mem_cons.1 hg with rfl | hg
    · exact .inl hv
    · exact .inr (mem_varsL hg hv)

mutual
theorem vars_flatten : ∀ (r : ScopeRef) (g : Goal) (v : Var), v ∈ Goal.varsL (Goal.flatten r g) → v ∈ g.vars ∨ v ∈ r.vars
  | r, .match_ m, v, hv => by
    simp only [Goal.flatten, Goal.varsL, Goal.vars, Match.vars, List.append_nil, List.mem_append] at hv ⊢
    grind
  | r, .not ls b, v, hv => by
    simp only [Goal.flatten, Goal.varsL, Goal.vars, List.append_nil] at hv ⊢
    exact varsL_flattenL r b v hv
  | r, .scoped s b, v, hv => by
    simp only [Goal.flatten, Goal.vars, List.mem_append] at hv ⊢
    have := varsL_flattenL (.slot s) b v hv
    simp only [ScopeRef.vars] at this
    grind
  | r, .cmp _ _ _, v, hv => by simp only [Goal.flatten, Goal.varsL, List.append_nil] at hv; exact .inl hv
  | r, .call _ _ _, v, hv => by
    simp only [Goal.flatten, Goal.varsL, Goal.vars, List.append_nil, List.mem_append] at hv ⊢
    rcases hv with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
theorem varsL_flattenL : ∀ (r : ScopeRef) (gs : List Goal) (v : Var),
    v ∈ Goal.varsL (Goal.flattenL r gs) → v ∈ Goal.varsL gs ∨ v ∈ r.vars
  | _, [], v, hv => by simp [Goal.flattenL, Goal.varsL] at hv
  | r, g :: gs, v, hv => by
    simp only [Goal.flattenL, varsL_append, List.mem_append] at hv
    simp only [Goal.varsL, List.mem_append]
    rcases hv with hv | hv
    · rcases vars_flatten r g v hv with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases varsL_flattenL r gs v hv with h | h
      · exact .inl (.inr h)
      · exact .inr h
end

theorem LcL_append {O : Var → Prop} : ∀ (l₁ l₂ : List Goal),
    LcL (fun v => O v ∨ v ∈ Goal.varsL l₂) l₁ → LcL (fun v => O v ∨ v ∈ Goal.varsL l₁) l₂ → LcL O (l₁ ++ l₂)
  | [], l₂, _, h₂ => LcL_mono l₂ (fun v hv => .inl hv) h₂
  | x :: l₁, l₂, h₁, h₂ => by
    simp only [LcL, List.cons_append] at h₁ ⊢
    refine ⟨LcG_mono x ?_ h₁.1, ?_⟩
    · intro v hv; rw [varsL_append, List.mem_append] at hv; grind
    · have ih := @LcL_append (fun v => O v ∨ v ∈ Goal.vars x) l₁ l₂
        (LcL_mono l₁ (fun v hv => by grind) h₁.2)
        (LcL_mono l₂ (fun v hv => by simp only [Goal.varsL, List.mem_append] at h₂ ⊢; grind) h₂)
      exact ih

mutual
theorem LcG_flatten : ∀ (g : Goal) {O : Var → Prop} (r : ScopeRef), (∀ v ∈ r.vars, O v) → LcG O g →
    LcL O (Goal.flatten r g)
  | .match_ m, O, r, _, _ => by simp [Goal.flatten, LcL, LcG]
  | .cmp _ _ _, O, r, _, _ => by simp [Goal.flatten, LcL, LcG]
  | .call _ _ _, O, r, _, _ => by simp [Goal.flatten, LcL, LcG]
  | .not ls b, O, r, hr, h => by
    simp only [LcG] at h
    simp only [Goal.flatten, LcL, LcG, Goal.varsL, List.not_mem_nil, or_false, and_true]
    exact ⟨h.1, LcL_flattenL b r hr h.2⟩
  | .scoped s b, O, r, hr, h => by
    simp only [LcG] at h
    simp only [Goal.flatten]
    exact LcL_mono _ (fun v hv => .inl hv) (LcL_flattenL b (.slot s) (fun v hv => .inr hv) h)
theorem LcL_flattenL : ∀ (gs : List Goal) {O : Var → Prop} (r : ScopeRef), (∀ v ∈ r.vars, O v) → LcL O gs →
    LcL O (Goal.flattenL r gs)
  | [], _, _, _, _ => by simp [Goal.flattenL, LcL]
  | g :: gs, O, r, hr, h => by
    simp only [LcL] at h
    simp only [Goal.flattenL]
    apply LcL_append
    · refine LcL_mono _ ?_ (LcG_flatten g r (fun v hv => .inl (hr v hv)) h.1)
      intro v hv
      rcases hv with hv | hv
      · exact .inl hv
      · rcases varsL_flattenL r gs v hv with h' | h'
        · exact .inr h'
        · exact .inl (hr v h')
    · refine LcL_mono _ ?_ (LcL_flattenL gs r (fun v hv => .inl (hr v hv)) h.2)
      intro v hv
      rcases hv with hv | hv
      · exact .inl hv
      · rcases vars_flatten r g v hv with h' | h'
        · exact .inr h'
        · exact .inl (hr v h')
end

/-- `LcL` read per position: the goal at `i` and the variables of the others. -/
def LcIx (O : Var → Prop) (gs : List Goal) : Prop :=
  ∀ (i : Nat) (g : Goal), gs[i]? = some g →
    LcG (fun v => O v ∨ ∃ j : Nat, ∃ h : Goal, j ≠ i ∧ gs[j]? = some h ∧ v ∈ h.vars) g

theorem LcL_ix : ∀ (gs : List Goal) {O : Var → Prop}, LcL O gs → ∀ (i : Nat) (g : Goal), gs[i]? = some g →
    LcG (fun v => O v ∨ ∃ j : Nat, ∃ h : Goal, j ≠ i ∧ gs[j]? = some h ∧ v ∈ h.vars) g
  | [], _, _, _, _, hg => by simp at hg
  | g :: gs, O, h, 0, g', hg => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    subst hg
    simp only [LcL] at h
    refine LcG_mono _ ?_ h.1
    rintro v (hv | ⟨j, h', hj, hj', hv⟩)
    · exact .inl hv
    · cases j with
      | zero => exact absurd rfl hj
      | succ k =>
        simp only [List.getElem?_cons_succ] at hj'
        exact .inr (mem_varsL (List.mem_of_getElem? hj') hv)
  | g :: gs, O, h, i + 1, g', hg => by
    simp only [List.getElem?_cons_succ] at hg
    simp only [LcL] at h
    refine LcG_mono _ ?_ (LcL_ix gs h.2 i g' hg)
    rintro v (hv | ⟨j, h', hj, hj', hv⟩)
    · exact .inl (.inl hv)
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
        subst hj'
        exact .inl (.inr hv)
      | succ k =>
        simp only [List.getElem?_cons_succ] at hj'
        exact .inr ⟨k, h', fun e => hj (by rw [e]), hj', hv⟩


/-! ## Helpers: binding a Match -/

theorem Slot.get_ext {σ τ : Subst} {x : Slot} {t : Term} (h : Ext σ τ) (hx : x.get σ = some t) :
    x.get τ = some t := by
  cases x with
  | var v => exact h v t hx
  | term _ => exact hx
  | any => exact hx

theorem Slot.bound_of_agrees {σ : Subst} {x : Slot} {t : Term} (h : x.agrees σ t = true) :
    ∀ v ∈ x.vars, σ v ≠ none := by
  cases x <;> simp_all [Slot.agrees, Slot.vars]

theorem Slot.get_of_agrees {σ : Subst} {x : Slot} {t : Term} (h : x.agrees σ t = true) (hx : x ≠ .any) :
    x.get σ = some t := by
  cases x <;> simp_all [Slot.agrees, Slot.get]

theorem Slot.id?_of_agrees {σ : Subst} {x : Slot} {y : Id} (h : x.agrees σ (.ref y) = true) (hx : x ≠ .any) :
    x.id? σ = some y := by
  simp [Slot.id?, Slot.get_of_agrees h hx]

theorem resolve_bound {σ : Subst} {s : Option Scope} {r : ScopeRef} {sc : Scope}
    (h : r.resolve σ s = some sc) : ∀ v ∈ r.vars, σ v ≠ none := by
  cases r with
  | all => simp [ScopeRef.vars]
  | slot x =>
    cases x with
    | var w =>
      intro v hv he
      simp only [ScopeRef.vars, Slot.vars, List.mem_singleton] at hv
      subst hv
      simp [ScopeRef.resolve, Slot.scope?, Slot.get, he] at h
    | term _ => simp [ScopeRef.vars, Slot.vars]
    | any => simp [ScopeRef.vars, Slot.vars]

/-- The parts of a true `matchesEl`. -/
theorem matchesEl_parts {V : List Element} {s : Option Scope} {σ : Subst} {m : Match} {e : Element}
    (h : matchesEl V s σ m e = true) :
    (∃ sc, m.scope.resolve σ s = some sc ∧ inScope V sc e.id = true) ∧
    (match m.shape with | none => true | some .atom => e.isAtom | some .link => e.isLink) = true ∧
    m.id.agrees σ (.ref e.id) = true ∧ m.home.agrees σ (.ref e.home) = true ∧
    typeAgrees V σ m e.type = true ∧
    (match e.link with
      | none => m.subject = .any ∧ m.object = .any
      | some (sub, ob) => m.subject.agrees σ (.ref sub) = true ∧ m.object.agrees σ ob = true) := by
  simp only [matchesEl, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨?_, h2, h3, h4, h5, ?_⟩
  · revert h1; cases m.scope.resolve σ s <;> simp
  · revert h6; cases e.link with
    | none => simp
    | some p => obtain ⟨a, b⟩ := p; simp

theorem matchesEl_bound {V : List Element} {s : Option Scope} {σ : Subst} {m : Match} {e : Element}
    (h : matchesEl V s σ m e = true) : ∀ v ∈ m.vars, σ v ≠ none := by
  obtain ⟨⟨sc, hsc, _⟩, _, hid, hhome, hty, hl⟩ := matchesEl_parts h
  intro v hv
  simp only [Match.vars, List.mem_append] at hv
  rcases hv with ((((hv | hv) | hv) | hv) | hv) | hv
  · exact Slot.bound_of_agrees hid v hv
  · exact Slot.bound_of_agrees hhome v hv
  · unfold typeAgrees at hty
    split at hty
    · cases hx : m.type with
      | var w =>
        rw [hx] at hty hv; simp only [Slot.vars, List.mem_singleton] at hv; subst hv
        intro he; simp [Slot.get, he] at hty
      | term _ => rw [hx] at hv; simp [Slot.vars] at hv
      | any => rw [hx] at hv; simp [Slot.vars] at hv
    · exact Slot.bound_of_agrees hty v hv
  · revert hl; cases e.link with
    | none => intro hl; rw [hl.1] at hv; simp [Slot.vars] at hv
    | some p => obtain ⟨a, b⟩ := p; intro hl; exact Slot.bound_of_agrees hl.1 v hv
  · revert hl; cases e.link with
    | none => intro hl; rw [hl.2] at hv; simp [Slot.vars] at hv
    | some p => obtain ⟨a, b⟩ := p; intro hl; exact Slot.bound_of_agrees hl.2 v hv
  · exact resolve_bound hsc v hv

theorem bindSlot_ext {σ σ' : Subst} {x : Slot} {t : Term} (h : bindSlot σ x t = some σ') :
    Ext σ σ' ∧ ∀ v ∈ x.vars, σ' v = some t := by
  cases x with
  | var v =>
    cases hv : σ v with
    | none =>
      simp only [bindSlot, hv, Option.some.injEq] at h; subst h
      refine ⟨fun w u hw => ?_, by simp [Slot.vars, Subst.set]⟩
      simp only [Subst.set]
      split
      · rename_i e; subst e; rw [hv] at hw; cases hw
      · exact hw
    | some u =>
      by_cases hu : u = t
      · subst hu
        simp only [bindSlot, hv, ite_true, Option.some.injEq] at h; subst h
        exact ⟨Ext.refl _, by simp [Slot.vars, hv]⟩
      · simp [bindSlot, hv, hu] at h
  | term u =>
    by_cases hu : u = t
    · subst hu
      simp only [bindSlot, ite_true, Option.some.injEq] at h; subst h
      exact ⟨Ext.refl _, by simp [Slot.vars]⟩
    · simp [bindSlot, hu] at h
  | any =>
    simp only [bindSlot, Option.some.injEq] at h; subst h; exact ⟨Ext.refl _, by simp [Slot.vars]⟩

theorem bindSlot_complete {σ τ : Subst} {x : Slot} {t : Term} (h : x.agrees τ t = true) (he : Ext σ τ) :
    ∃ σ', bindSlot σ x t = some σ' ∧ Ext σ' τ := by
  cases x with
  | var v =>
    simp only [Slot.agrees, beq_iff_eq] at h
    simp only [bindSlot]
    cases hv : σ v with
    | none =>
      refine ⟨_, rfl, fun w u hw => ?_⟩
      simp only [Subst.set] at hw
      split at hw
      · rename_i e; subst e; rw [h]; exact hw
      · exact he w u hw
    | some u =>
      have := he v u hv
      rw [h] at this; simp only [Option.some.injEq] at this; subst this
      exact ⟨σ, by simp, he⟩
  | term u =>
    simp only [Slot.agrees, beq_iff_eq] at h; subst h
    exact ⟨σ, by simp [bindSlot], he⟩
  | any => exact ⟨σ, rfl, he⟩

theorem Slot.bound_of_get {σ : Subst} {x : Slot} {t : Term} (h : x.get σ = some t) : ∀ v ∈ x.vars, σ v ≠ none := by
  cases x <;> simp_all [Slot.get, Slot.vars]

theorem Slot.agrees_of_get {τ : Subst} {x : Slot} {t : Term} (h : x.get τ = some t) : x.agrees τ t = true := by
  cases x <;> simp_all [Slot.get, Slot.agrees]

theorem bindArgs_ext : ∀ {xs : List Slot} {ts : List Term} {σ σ' : Subst}, bindArgs σ xs ts = some σ' →
    Ext σ σ' ∧ ∀ v ∈ xs.flatMap Slot.vars, σ' v ≠ none
  | [], [], σ, σ', h => by
    simp only [bindArgs, Option.some.injEq] at h; subst h; exact ⟨Ext.refl _, by simp⟩
  | [], _ :: _, _, _, h => by simp [bindArgs] at h
  | _ :: _, [], _, _, h => by simp [bindArgs] at h
  | x :: xs, t :: ts, σ, σ', h => by
    simp only [bindArgs, bind, Option.bind] at h
    cases hb : bindSlot σ x t with
    | none => rw [hb] at h; simp at h
    | some σ1 =>
      rw [hb] at h
      obtain ⟨E1, hx⟩ := bindSlot_ext hb
      obtain ⟨E2, hr⟩ := bindArgs_ext h
      refine ⟨E1.trans E2, fun v hv => ?_⟩
      simp only [List.flatMap_cons, List.mem_append] at hv
      rcases hv with hv | hv
      · rw [E2 v t (hx v hv)]; simp
      · exact hr v (by simpa using hv)

theorem bindArgs_complete : ∀ (xs : List Slot) (ts : List Term) {σ τ : Subst}, Ext σ τ →
    xs.mapM (·.get τ) = some ts → ∃ σ', bindArgs σ xs ts = some σ' ∧ Ext σ' τ
  | [], ts, σ, τ, he, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact ⟨σ, rfl, he⟩
  | x :: xs, ts, σ, τ, he, h => by
    simp only [List.mapM_cons, bind, Option.bind, pure] at h
    cases hx : x.get τ with
    | none => rw [hx] at h; simp at h
    | some t =>
      rw [hx] at h
      cases hr : xs.mapM (·.get τ) with
      | none => rw [hr] at h; simp at h
      | some ts' =>
        rw [hr] at h
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨σ1, hb, E1⟩ := bindSlot_complete (Slot.agrees_of_get hx) he
        obtain ⟨σ2, hb2, E2⟩ := bindArgs_complete xs ts' E1 hr
        exact ⟨σ2, by simp only [bindArgs, bind, Option.bind, hb]; exact hb2, E2⟩

theorem mapM_get_bound {σ : Subst} : ∀ {xs : List Slot} {ts : List Term}, xs.mapM (·.get σ) = some ts →
    ∀ v ∈ xs.flatMap Slot.vars, σ v ≠ none
  | [], _, _, v, hv => by simp at hv
  | x :: xs, ts, h, v, hv => by
    simp only [List.mapM_cons, bind, Option.bind, pure] at h
    cases hx : x.get σ with
    | none => rw [hx] at h; simp at h
    | some t =>
      rw [hx] at h
      cases hr : xs.mapM (·.get σ) with
      | none => rw [hr] at h; simp at h
      | some ts' =>
        simp only [List.flatMap_cons, List.mem_append] at hv
        rcases hv with hv | hv
        · exact Slot.bound_of_get hx v hv
        · exact mapM_get_bound hr v (by simpa using hv)

theorem Slot.get_of_known {σ : Subst} {B : List Var} {x : Slot} (hk : x.known B = true)
    (hB : ∀ v ∈ B, σ v ≠ none) : ∃ t, x.get σ = some t := by
  cases x with
  | var v =>
    simp only [Slot.known, List.contains_iff_mem] at hk
    cases h : σ v with
    | none => exact absurd h (hB v hk)
    | some t => exact ⟨t, h⟩
  | term t => exact ⟨t, rfl⟩
  | any => simp [Slot.known] at hk

/-- The link part of `bindMatch`. -/
def linkBind (σ : Subst) (m : Match) : Option (Id × Term) → Option Subst
  | none => some σ
  | some (sub, ob) => (bindSlot σ m.subject (.ref sub)).bind fun σ => bindSlot σ m.object ob

theorem bindMatch_eq (σ : Subst) (m : Match) (e : Element) : bindMatch σ m e =
    (bindSlot σ m.id (.ref e.id)).bind fun σ1 => (bindSlot σ1 m.home (.ref e.home)).bind fun σ2 =>
      (if m.withSubtypes then some σ2 else bindSlot σ2 m.type (.ref e.type)).bind fun σ3 =>
        linkBind σ3 m e.link := by
  rcases e with ⟨id, home, type, _ | ⟨sub, ob⟩, valid, tx⟩ <;> cases hw : m.withSubtypes <;>
    simp [bindMatch, linkBind, hw]

theorem linkBind_ext {σ σ' : Subst} {m : Match} {l : Option (Id × Term)} (h : linkBind σ m l = some σ') :
    Ext σ σ' := by
  cases l with
  | none => simp only [linkBind, Option.some.injEq] at h; subst h; exact Ext.refl _
  | some p =>
    obtain ⟨sub, ob⟩ := p
    simp only [linkBind, Option.bind_eq_some_iff] at h
    obtain ⟨σ5, h5, h6⟩ := h
    exact (bindSlot_ext h5).1.trans (bindSlot_ext h6).1

theorem bindMatch_ext {σ σ' : Subst} {m : Match} {e : Element} (h : bindMatch σ m e = some σ') : Ext σ σ' := by
  simp only [bindMatch_eq, Option.bind_eq_some_iff] at h
  obtain ⟨σ1, h1, σ2, h2, σ3, h3, h4⟩ := h
  have e3 : Ext σ2 σ3 := by
    split at h3
    · simp only [Option.some.injEq] at h3; subst h3; exact Ext.refl _
    · exact (bindSlot_ext h3).1
  exact (bindSlot_ext h1).1.trans ((bindSlot_ext h2).1.trans (e3.trans (linkBind_ext h4)))

theorem Ext.agree {a σ' τ : Subst} {v : Var} {t : Term} (h₁ : Ext a σ') (h₂ : Ext σ' τ) (h : a v = some t) :
    σ' v = τ v := by
  rw [h₁ v t h, h₂ v t (h₁ v t h)]

/-- Binding a Match an extension `τ` satisfies succeeds, stays below `τ`, and
agrees with `τ` on the Match's variables. -/
theorem bindMatch_complete {V : List Element} {s : Option Scope} {σ τ : Subst} {m : Match} {e : Element}
    (hm : matchesEl V s τ m e = true) (he : Ext σ τ)
    (hs : ∀ v ∈ m.scope.vars, σ v ≠ none) (ht : m.withSubtypes = true → ∀ v ∈ m.type.vars, σ v ≠ none) :
    ∃ σ', bindMatch σ m e = some σ' ∧ Ext σ σ' ∧ Ext σ' τ ∧ ∀ v ∈ m.vars, σ' v = τ v := by
  obtain ⟨_, _, hid, hhome, hty, hl⟩ := matchesEl_parts hm
  obtain ⟨σ1, h1, e1⟩ := bindSlot_complete hid he
  obtain ⟨σ2, h2, e2⟩ := bindSlot_complete hhome e1
  have hb : ∀ v ∈ m.vars, τ v ≠ none := matchesEl_bound hm
  -- the type step
  obtain ⟨σ3, h3, e3, E3, B3⟩ : ∃ σ3, (if m.withSubtypes then some σ2 else bindSlot σ2 m.type (.ref e.type)) = some σ3 ∧
      Ext σ3 τ ∧ Ext σ2 σ3 ∧ (m.withSubtypes = false → ∀ v ∈ m.type.vars, σ3 v ≠ none) := by
    cases hw : m.withSubtypes
    · simp only [typeAgrees, hw] at hty
      obtain ⟨σ3, h3, e3⟩ := bindSlot_complete hty e2
      refine ⟨σ3, by simpa using h3, e3, (bindSlot_ext h3).1, fun _ v hv => ?_⟩
      rw [(bindSlot_ext h3).2 v hv]; simp
    · exact ⟨σ2, by simp, e2, Ext.refl _, by simp⟩
  -- the link step
  obtain ⟨σ', h4, e4, E4, B4⟩ : ∃ σ', linkBind σ3 m e.link = some σ' ∧
      Ext σ' τ ∧ Ext σ3 σ' ∧
      ∀ sub ob, e.link = some (sub, ob) → ∀ v ∈ m.subject.vars ++ m.object.vars, σ' v ≠ none := by
    revert hl
    cases e.link with
    | none => intro _; exact ⟨σ3, rfl, e3, Ext.refl _, by simp⟩
    | some p =>
      obtain ⟨sub, ob⟩ := p
      intro hl
      obtain ⟨σ4, h4, e4⟩ := bindSlot_complete hl.1 e3
      obtain ⟨σ5, h5, e5⟩ := bindSlot_complete hl.2 e4
      refine ⟨σ5, by simp [linkBind, h4, h5], e5, (bindSlot_ext h4).1.trans (bindSlot_ext h5).1, ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq, List.mem_append]
      rintro _ _ ⟨rfl, rfl⟩ v (hv | hv)
      · rw [(bindSlot_ext h5).1 v _ ((bindSlot_ext h4).2 v hv)]; simp
      · rw [(bindSlot_ext h5).2 v hv]; simp
  have hbm : bindMatch σ m e = some σ' := by
    simp only [bindMatch_eq, h1, h2, Option.bind_some, h3, h4]
  have E1 : Ext σ σ1 := (bindSlot_ext h1).1
  have E2 : Ext σ1 σ2 := (bindSlot_ext h2).1
  have up : ∀ {a b : Subst} {v : Var}, Ext a b → a v ≠ none → b v ≠ none := by
    intro a b v h hv
    cases ha : a v with
    | none => exact absurd ha hv
    | some t => rw [h v t ha]; simp
  refine ⟨σ', hbm, E1.trans (E2.trans (E3.trans E4)), e4, fun v hv => ?_⟩
  suffices hσ : σ' v ≠ none from (Ext.eq_of_bound e4 hσ).symm
  have from1 : σ1 v ≠ none → σ' v ≠ none := fun h => up E4 (up E3 (up E2 h))
  simp only [Match.vars, List.mem_append] at hv
  rcases hv with ((((hv | hv) | hv) | hv) | hv) | hv
  · exact from1 (by rw [(bindSlot_ext h1).2 v hv]; simp)
  · exact up E4 (up E3 (by rw [(bindSlot_ext h2).2 v hv]; simp))
  · cases hw : m.withSubtypes
    · exact up E4 (B3 hw v hv)
    · exact from1 (up E1 (ht hw v hv))
  · revert hl B4; cases e.link with
    | none => intro hl _; rw [hl.1] at hv; simp [Slot.vars] at hv
    | some p => obtain ⟨a, b⟩ := p; intro _ B4; exact B4 a b rfl v (List.mem_append_left _ hv)
  · revert hl B4; cases e.link with
    | none => intro hl _; rw [hl.2] at hv; simp [Slot.vars] at hv
    | some p => obtain ⟨a, b⟩ := p; intro _ B4; exact B4 a b rfl v (List.mem_append_right _ hv)
  · exact from1 (up E1 (hs v hv))

/-! ## Helpers: the candidates of a Match step -/

theorem mem_candidates {V : List Element} {σ : Subst} {s : Option Scope} {m : Match} {acc : Access} {e : Element}
    (h : e ∈ candidates V σ s m acc) : e ∈ V := by
  cases acc with
  | lookup =>
    simp only [candidates] at h
    split at h
    · exact (List.mem_filter.1 h).1
    · simp at h
  | scan p =>
    simp only [candidates] at h
    split at h
    · exact (List.mem_filter.1 h).1
    · simp at h

theorem Slot.get_eq_of_known {σ τ : Subst} {B : List Var} {x : Slot} (hk : x.known B = true)
    (hB : ∀ v ∈ B, σ v ≠ none) (he : Ext σ τ) : x.get σ = x.get τ := by
  obtain ⟨t, ht⟩ := Slot.get_of_known hk hB
  rw [ht, Slot.get_ext he ht]

theorem Slot.ne_any_of_known {B : List Var} {x : Slot} (hk : x.known B = true) : x ≠ .any := by
  intro h; rw [h] at hk; simp [Slot.known] at hk

theorem Slot.id?_eq_of_get {σ τ : Subst} {x : Slot} (h : x.get σ = x.get τ) : x.id? σ = x.id? τ := by
  simp only [Slot.id?, h]

theorem lookup_complete {V : List Element} {s : Option Scope} {σ τ : Subst} {m : Match} {e : Element}
    {B : List Var} (hk : m.id.known B = true) (hB : ∀ v ∈ B, σ v ≠ none) (he : Ext σ τ)
    (hm : matchesEl V s τ m e = true) (hV : e ∈ V) : e ∈ candidates V σ s m .lookup := by
  obtain ⟨_, _, hid, _⟩ := matchesEl_parts hm
  have h1 : m.id.id? σ = some e.id := by
    rw [Slot.id?_eq_of_get (Slot.get_eq_of_known hk hB he)]
    exact Slot.id?_of_agrees hid (Slot.ne_any_of_known hk)
  simp [candidates, h1, hV]

/-- The Context a scope restricts a scan to. -/
def scopeMember : Scope → Option Id
  | .ctx x => some x
  | .all => none

/-- A scan with bound slots pushed reads every Element a Match step can bind
(the corrected form of `scan_pushed_iff`: the scope variable is bound). -/
theorem scan_complete {V : List Element} {s : Option Scope} {σ τ : Subst} {m : Match} {e : Element}
    {B : List Var} {pushed : List SlotName} (hacc : accessOk B m (.scan pushed) = true)
    (hB : ∀ v ∈ B, σ v ≠ none) (hs : ∀ v ∈ m.scope.vars, σ v ≠ none) (he : Ext σ τ)
    (hm : matchesEl V s τ m e = true) (hV : e ∈ V) : e ∈ candidates V σ s m (.scan pushed) := by
  obtain ⟨⟨sc, hres, hsc⟩, hshape, _, hhome, hty, hl⟩ := matchesEl_parts hm
  simp only [accessOk, Bool.and_eq_true, List.all_eq_true] at hacc
  have kn : ∀ n, pushed.contains n = true → (slotOf m n).known B = true :=
    fun n hn => hacc.2 n (List.contains_iff_mem.1 hn)
  have geq : ∀ n, pushed.contains n = true → (slotOf m n).get σ = (slotOf m n).get τ :=
    fun n hn => Slot.get_eq_of_known (kn n hn) hB he
  have hres' : m.scope.resolve σ s = some sc := by
    rw [ScopeRef.resolve_congr' (fun v hv => (Ext.eq_of_bound he (hs v hv)).symm)]; exact hres
  have fH : pushed.contains .home = true → m.home.id? σ = some e.home := fun hn => by
    rw [Slot.id?_eq_of_get ((show m.home.get σ = m.home.get τ from geq .home hn))]
    exact Slot.id?_of_agrees hhome (Slot.ne_any_of_known ((show m.home.known B = true from kn .home hn)))
  have fT : pushed.contains .type = true → ∃ t, m.type.id? σ = some t ∧
      (if m.withSubtypes then PS.descends V e.type t else e.type == t) = true := fun hn => by
    rw [Slot.id?_eq_of_get ((show m.type.get σ = m.type.get τ from geq .type hn))]
    unfold typeAgrees at hty
    cases hw : m.withSubtypes
    · simp only [hw] at hty
      exact ⟨e.type, Slot.id?_of_agrees hty (Slot.ne_any_of_known ((show m.type.known B = true from kn .type hn))), by simp⟩
    · simp only [hw, ite_true] at hty
      split at hty
      · rename_i t ht
        exact ⟨t, by simp [Slot.id?, ht], by simpa using hty⟩
      · simp at hty
  have fS : pushed.contains .subject = true → ∃ sub ob, e.link = some (sub, ob) ∧ m.subject.id? σ = some sub :=
    fun hn => by
      have hk := Slot.ne_any_of_known ((show m.subject.known B = true from kn .subject hn))
      rw [Slot.id?_eq_of_get ((show m.subject.get σ = m.subject.get τ from geq .subject hn))]
      revert hl; cases e.link with
      | none => intro hl; exact absurd hl.1 hk
      | some p => obtain ⟨a, b⟩ := p; intro hl; exact ⟨a, b, rfl, Slot.id?_of_agrees hl.1 hk⟩
  have fO : pushed.contains .object = true → ∃ sub ob, e.link = some (sub, ob) ∧ m.object.get σ = some ob :=
    fun hn => by
      have hk := Slot.ne_any_of_known ((show m.object.known B = true from kn .object hn))
      rw [show m.object.get σ = m.object.get τ from geq .object hn]
      revert hl; cases e.link with
      | none => intro hl; exact absurd hl.2 hk
      | some p => obtain ⟨a, b⟩ := p; intro hl; exact ⟨a, b, rfl, Slot.get_of_agrees hl.2 hk⟩
  obtain ⟨oh, Hh, ch⟩ : ∃ oh, (if pushed.contains .home = true then Option.map some (m.home.id? σ)
      else some none) = some oh ∧ (oh = none ∨ oh = some e.home) := by
    cases hH : pushed.contains .home
    · exact ⟨none, by simp, .inl rfl⟩
    · exact ⟨some e.home, by simp [fH hH], .inr rfl⟩
  obtain ⟨ot, Ht, ct⟩ : ∃ ot, (if pushed.contains .type = true then Option.map some (m.type.id? σ)
      else some none) = some ot ∧ (ot = none ∨ ∃ t, ot = some t ∧
        (if m.withSubtypes then PS.descends V e.type t else e.type == t) = true) := by
    cases hT : pushed.contains .type
    · exact ⟨none, by simp, .inl rfl⟩
    · obtain ⟨t, h1, h2⟩ := fT hT
      exact ⟨some t, by simp [h1], .inr ⟨t, rfl, h2⟩⟩
  obtain ⟨os, Hs, cs⟩ : ∃ os, (if pushed.contains .subject = true then Option.map some (m.subject.id? σ)
      else some none) = some os ∧ (os = none ∨ ∃ sub ob, e.link = some (sub, ob) ∧ os = some sub) := by
    cases hS : pushed.contains .subject
    · exact ⟨none, by simp, .inl rfl⟩
    · obtain ⟨a, b, h1, h2⟩ := fS hS
      exact ⟨some a, by simp [h2], .inr ⟨a, b, h1, rfl⟩⟩
  obtain ⟨oo, Ho, co⟩ : ∃ oo, (if pushed.contains .object = true then Option.map some (m.object.get σ)
      else some none) = some oo ∧ (oo = none ∨ ∃ sub ob, e.link = some (sub, ob) ∧ oo = some ob) := by
    cases hO : pushed.contains .object
    · exact ⟨none, by simp, .inl rfl⟩
    · obtain ⟨a, b, h1, h2⟩ := fO hO
      exact ⟨some b, by simp [h2], .inr ⟨a, b, h1, rfl⟩⟩
  have hsp : scanPattern σ s m pushed = some (ScanPattern.mk m.shape oh
      (ot.map (if m.withSubtypes then TyFilter.withSubtypes else TyFilter.exact)) os oo
      (scopeMember sc)) := by
    simp only [scanPattern, Option.bind_eq_bind, hres', Option.bind_some, Hh, Ht, Hs]
    split
    · rename_i hO; simp only [hO, ite_true] at Ho; rw [Ho]; cases sc <;> rfl
    · rename_i hO; simp only [hO] at Ho; simp at Ho; subst Ho; cases sc <;> rfl
  simp only [candidates, hsp, List.mem_filter, hV, true_and, ScanPattern.matches, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hshape, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rcases ch with rfl | rfl <;> simp
  · rcases ct with rfl | ⟨t, rfl, ht⟩
    · simp
    · cases hw : m.withSubtypes <;> simp_all
  · rcases cs with rfl | ⟨a, b, hl', rfl⟩
    · simp
    · simp [Element.subject?, hl']
  · rcases co with rfl | ⟨a, b, hl', rfl⟩
    · simp
    · simp [Element.object?, hl']
  · cases sc with
    | ctx y => simpa [scopeMember, inScope] using hsc
    | all => simp [scopeMember]

/-! ## Helpers: comparison steps -/

theorem Ext.set_of_none {σ : Subst} {w : Var} {t : Term} (h : σ w = none) : Ext σ (σ.set w t) := by
  intro v u hv
  simp only [Subst.set]
  split
  · rename_i e; subst e; rw [h] at hv; cases hv
  · exact hv

theorem Ext.set_le {σ τ : Subst} {w : Var} {t : Term} (h : τ w = some t) (he : Ext σ τ) : Ext (σ.set w t) τ := by
  intro v u hv
  simp only [Subst.set] at hv
  split at hv
  · rename_i e; subst e; rw [h]; exact hv
  · exact he v u hv

theorem cmpStep_sound {σ σ' : Subst} {op : CmpOp} {a b : Slot} (h : σ' ∈ cmpStep σ op a b) :
    Ext σ σ' ∧ ∃ x y, a.get σ' = some x ∧ b.get σ' = some y ∧ cmp op x y = true := by
  unfold cmpStep at h
  cases ha : a.get σ with
  | some x =>
    cases hb : b.get σ with
    | some y =>
      simp only [ha, hb] at h
      split at h
      · rename_i hc
        simp only [List.mem_singleton] at h; subst h
        exact ⟨Ext.refl _, x, y, ha, hb, hc⟩
      · simp at h
    | none =>
      simp only [ha, hb] at h
      cases op <;> cases b <;> simp at h
      rename_i w
      subst h
      have hw : σ w = none := hb
      have E := Ext.set_of_none (t := x) hw
      exact ⟨E, x, x, Slot.get_ext E ha, by simp [Slot.get, Subst.set], by simp [cmp]⟩
  | none =>
    cases hb : b.get σ with
    | some y =>
      simp only [ha, hb] at h
      cases op <;> cases a <;> simp at h
      rename_i w
      subst h
      have hw : σ w = none := ha
      have E := Ext.set_of_none (t := y) hw
      exact ⟨E, y, y, by simp [Slot.get, Subst.set], Slot.get_ext E hb, by simp [cmp]⟩
    | none => simp [ha, hb] at h

theorem cmpStep_complete {σ τ : Subst} {B : List Var} {op : CmpOp} {a b : Slot} {x y : Term}
    (hel : eligible B (.cmp op a b) = true) (hB : ∀ v ∈ B, σ v ≠ none) (he : Ext σ τ)
    (hx : a.get τ = some x) (hy : b.get τ = some y) (hc : cmp op x y = true) :
    ∃ σ' ∈ cmpStep σ op a b, Ext σ' τ := by
  have hk : (op = .eq → a.known B = true ∨ b.known B = true) ∧
      (op ≠ .eq → a.known B = true ∧ b.known B = true) := by
    cases op <;> simp_all [eligible]
  have ga : ∀ t, a.get σ = some t → t = x := fun t ht => by
    rw [Slot.get_ext he ht] at hx; exact Option.some.inj hx
  have gb : ∀ t, b.get σ = some t → t = y := fun t ht => by
    rw [Slot.get_ext he ht] at hy; exact Option.some.inj hy
  unfold cmpStep
  cases ha : a.get σ with
  | some x' =>
    obtain rfl := ga x' ha
    cases hb : b.get σ with
    | some y' =>
      obtain rfl := gb y' hb
      exact ⟨σ, by simp [hc], he⟩
    | none =>
      by_cases ho : op = .eq
      · subst ho
        have hxy : x' = y := by simpa [cmp] using hc
        subst hxy
        cases b with
        | var w => exact ⟨σ.set w x', by simp, Ext.set_le hy he⟩
        | term t => simp [Slot.get] at hb
        | any => simp [Slot.get] at hy
      · obtain ⟨t, ht⟩ := Slot.get_of_known (hk.2 ho).2 hB
        rw [ht] at hb; cases hb
  | none =>
    cases hb : b.get σ with
    | some y' =>
      obtain rfl := gb y' hb
      by_cases ho : op = .eq
      · subst ho
        have hxy : x = y' := by simpa [cmp] using hc
        subst hxy
        cases a with
        | var w => exact ⟨σ.set w x, by simp, Ext.set_le hx he⟩
        | term t => simp [Slot.get] at ha
        | any => simp [Slot.get] at hx
      · obtain ⟨t, ht⟩ := Slot.get_of_known (hk.2 ho).1 hB
        rw [ht] at ha; cases ha
    | none =>
      by_cases ho : op = .eq
      · rcases hk.1 ho with h | h
        · obtain ⟨t, ht⟩ := Slot.get_of_known h hB; rw [ht] at ha; cases ha
        · obtain ⟨t, ht⟩ := Slot.get_of_known h hB; rw [ht] at hb; cases hb
      · obtain ⟨t, ht⟩ := Slot.get_of_known (hk.2 ho).1 hB
        rw [ht] at ha; cases ha

/-! ## Helpers: checked steps -/

theorem checkSteps_nil {gs : List Goal} {B B' : List Var} (h : checkSteps gs B [] = some B') : B' = B := by
  rw [checkSteps.eq_def] at h; simp only [Option.some.injEq] at h; exact h.symm

theorem checkSteps_match {gs : List Goal} {B B' : List Var} {i : Nat} {m : Match} {acc : Access} {rest : List Step}
    (h : checkSteps gs B (.match_ i m acc :: rest) = some B') :
    gs[i]? = some (.match_ m) ∧ eligible B (.match_ m) = true ∧ accessOk B m acc = true ∧
      checkSteps gs (B ++ (Goal.match_ m).runBinds) rest = some B' := by
  rw [checkSteps.eq_def] at h
  simp only [Step.goalIx] at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i hel
      cases g <;> simp at h
      rename_i m'
      obtain ⟨⟨rfl, ha⟩, h⟩ := h
      exact ⟨hg, by simpa using hel, ha, h⟩

theorem checkSteps_cmp {gs : List Goal} {B B' : List Var} {i : Nat} {op : CmpOp} {x y : Slot} {rest : List Step}
    (h : checkSteps gs B (.cmp i op x y :: rest) = some B') :
    gs[i]? = some (.cmp op x y) ∧ eligible B (.cmp op x y) = true ∧
      checkSteps gs (B ++ (Goal.cmp op x y).runBinds) rest = some B' := by
  rw [checkSteps.eq_def] at h
  simp only [Step.goalIx] at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i hel
      cases g <;> simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      exact ⟨hg, by simpa using hel, h⟩

theorem checkSteps_call {gs : List Goal} {B B' : List Var} {i : Nat} {p : Id} {as : List Slot} {r : ScopeRef}
    {rest : List Step} (h : checkSteps gs B (.call i p as r :: rest) = some B') :
    gs[i]? = some (.call p as r) ∧ eligible B (.call p as r) = true ∧
      checkSteps gs (B ++ (Goal.call p as r).runBinds) rest = some B' := by
  rw [checkSteps.eq_def] at h
  simp only [Step.goalIx] at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i hel
      cases g <;> simp at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      exact ⟨hg, by simpa using hel, h⟩

theorem checkSteps_not {gs : List Goal} {B B' : List Var} {i : Nat} {ls : List Var} {sub rest : List Step}
    (h : checkSteps gs B (.not i ls sub :: rest) = some B') :
    ∃ body, gs[i]? = some (.not ls body) ∧ eligible B (.not ls body) = true ∧ checkLevel body B sub = true ∧
      checkSteps gs B rest = some B' := by
  rw [checkSteps.eq_def] at h
  simp only [Step.goalIx] at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i hel
      cases g <;> simp at h
      rename_i body
      obtain ⟨⟨rfl, hl⟩, h⟩ := h
      exact ⟨body, hg, by simpa using hel, hl, h⟩

theorem checkLevel_iff {gs : List Goal} {B : List Var} {sts : List Step} :
    checkLevel gs B sts = true ↔ (sts.map Step.goalIx).length = gs.length ∧ (sts.map Step.goalIx).Nodup ∧
      ∃ B', checkSteps gs B sts = some B' := by
  rw [checkLevel.eq_def]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isSome_iff_exists, and_assoc]

theorem checkSteps_valid : ∀ (sts : List Step) {gs : List Goal} {B B' : List Var},
    checkSteps gs B sts = some B' → ∀ st ∈ sts, st.goalIx < gs.length
  | [], _, _, _, _ => by simp
  | .match_ i m acc :: rest, gs, B, B', h => by
    obtain ⟨hg, -, -, h⟩ := checkSteps_match h
    intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact (List.getElem?_eq_some_iff.1 hg).1
    · exact checkSteps_valid rest h st hst
  | .cmp i op x y :: rest, gs, B, B', h => by
    obtain ⟨hg, -, h⟩ := checkSteps_cmp h
    intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact (List.getElem?_eq_some_iff.1 hg).1
    · exact checkSteps_valid rest h st hst
  | .not i ls sub :: rest, gs, B, B', h => by
    obtain ⟨_, hg, -, -, h⟩ := checkSteps_not h
    intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact (List.getElem?_eq_some_iff.1 hg).1
    · exact checkSteps_valid rest h st hst
  | .call i p as r :: rest, gs, B, B', h => by
    obtain ⟨hg, -, h⟩ := checkSteps_call h
    intro st hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact (List.getElem?_eq_some_iff.1 hg).1
    · exact checkSteps_valid rest h st hst

theorem nodup_length_le : ∀ {l s : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ s) → l.length ≤ s.length
  | [], _, _, _ => by simp
  | x :: l, s, hn, hs => by
    rw [List.nodup_cons] at hn
    have hx : x ∈ s := hs x (by simp)
    have h' := nodup_length_le (s := s.erase x) hn.2 (fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (by subst e; exact hy))).2 (hs y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hx] at h'
    have : 0 < s.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem mem_of_nodup_cover {l : List Nat} {n : Nat} (hn : l.Nodup) (hl : ∀ x ∈ l, x < n) (hlen : l.length = n) :
    ∀ i < n, i ∈ l := by
  intro i hi
  apply Classical.byContradiction
  intro hni
  have h := nodup_length_le (s := (List.range n).erase i) hn (fun x hx =>
    (List.mem_erase_of_ne (fun e => hni (by subst e; exact hx))).2 (List.mem_range.2 (hl x hx)))
  rw [List.length_erase_of_mem (List.mem_range.2 hi), List.length_range] at h
  omega

/-- A checked level's steps run each goal of the level exactly when its
conjunction holds. -/
theorem satAll_steps {I : Interp} {V : List Element} {s : Option Scope} {σ : Subst} {gs : List Goal}
    {B : List Var} {sts : List Step} (hl : checkLevel gs B sts = true) :
    SatAll I V s σ gs ↔ ∀ st ∈ sts, ∀ g, gs[st.goalIx]? = some g → SatGoal I V s σ g := by
  obtain ⟨hlen, hnd, B', hc⟩ := checkLevel_iff.1 hl
  have hv := checkSteps_valid sts hc
  rw [SatAll_iff]
  constructor
  · intro h st _ g hg
    exact h g (List.mem_of_getElem? hg)
  · intro h g hg
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hg
    have hlt : i < gs.length := (List.getElem?_eq_some_iff.1 hi).1
    have hmem := mem_of_nodup_cover hnd (fun x hx => by
      obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hx; exact hv st hst) (by simpa using hlen) i hlt
    obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hmem
    exact h st hst g hi

theorem SatGoal_not_congr {I : Interp} {V : List Element} {s : Option Scope} {σ₁ σ₂ : Subst} {ls : List Var}
    {body : List Goal} (h : ∀ v ∈ Goal.varsL body, v ∉ ls → σ₁ v = σ₂ v) :
    SatGoal I V s σ₁ (.not ls body) ↔ SatGoal I V s σ₂ (.not ls body) := by
  have key : ∀ {σa σb : Subst}, (∀ v ∈ Goal.varsL body, v ∉ ls → σa v = σb v) →
      (∃ σ' : Subst, (∀ v, v ∉ ls → σ' v = σa v) ∧ SatAll I V s σ' body) →
      (∃ σ' : Subst, (∀ v, v ∉ ls → σ' v = σb v) ∧ SatAll I V s σ' body) := by
    intro σa σb h ⟨σ', h1, h2⟩
    refine ⟨fun v => if v ∈ ls ∨ v ∈ Goal.varsL body then σ' v else σb v, fun v hv => ?_,
      (SatAll_congr body (fun v hv => by simp [hv])).1 h2⟩
    by_cases hb : v ∈ Goal.varsL body
    · simp [hb, h1 v hv, h v hb hv]
    · simp [hb, hv]
  simp only [SatGoal]
  exact not_congr ⟨key h, key (fun v hv hl => (h v hv hl).symm)⟩

/-! ## The run of a checked level -/

theorem runBinds_sub_vars {g : Goal} {v : Var} (h : v ∈ g.runBinds) : v ∈ g.vars := by
  cases g with
  | match_ m =>
    simp only [Goal.runBinds, Goal.vars, Match.vars, List.mem_append] at h ⊢
    exact .inl h
  | cmp _ _ _ => simpa [Goal.runBinds, Goal.vars] using h
  | call _ as sc => simp only [Goal.runBinds] at h; simp only [Goal.vars, List.mem_append]; exact .inl h
  | _ => simp [Goal.runBinds] at h

theorem matchesEl_runBinds {V : List Element} {s : Option Scope} {σ : Subst} {m : Match} {e : Element}
    (h : matchesEl V s σ m e = true) : ∀ v ∈ (Goal.match_ m).runBinds, σ v ≠ none :=
  fun v hv => matchesEl_bound h v (runBinds_sub_vars hv)

/-- The binding invariant of a level: every variable bound before the
remaining steps is outside, or a variable of a goal already run. -/
def LevelInv (O : Var → Prop) (gs : List Goal) (B : List Var) (ixs : List Nat) : Prop :=
  ∀ v ∈ B, O v ∨ ∃ j : Nat, ∃ h : Goal, j ∉ ixs ∧ gs[j]? = some h ∧ v ∈ h.vars

theorem LevelInv.step {O : Var → Prop} {gs : List Goal} {B : List Var} {i : Nat} {ixs : List Nat} {g : Goal}
    (h : LevelInv O gs B (i :: ixs)) (hi : i ∉ ixs) (hg : gs[i]? = some g) :
    LevelInv O gs (B ++ g.runBinds) ixs := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · rcases h v hv with h | ⟨j, h', hj, hj', hv'⟩
    · exact .inl h
    · exact .inr ⟨j, h', fun e => hj (List.mem_cons_of_mem _ e), hj', hv'⟩
  · exact .inr ⟨i, g, hi, hg, runBinds_sub_vars hv⟩

theorem LevelInv.tail {O : Var → Prop} {gs : List Goal} {B : List Var} {i : Nat} {ixs : List Nat}
    (h : LevelInv O gs B (i :: ixs)) : LevelInv O gs B ixs := by
  intro v hv
  rcases h v hv with h | ⟨j, h', hj, hj', hv'⟩
  · exact .inl h
  · exact .inr ⟨j, h', fun e => hj (List.mem_cons_of_mem _ e), hj', hv'⟩

/-- Soundness and completeness of `runSteps` over one checked level. -/
theorem level_ok {F : Facts} {V : List Element} {s : Option Scope} :
    ∀ (sts : List Step) (gs : List Goal) (O : Var → Prop) (B B' : List Var),
    checkSteps gs B sts = some B' → (sts.map Step.goalIx).Nodup → LcIx O gs →
    LevelInv O gs B (sts.map Step.goalIx) →
    (∀ σ σ'', (∀ v ∈ B, σ v ≠ none) → σ'' ∈ runSteps F V s sts σ →
        Ext σ σ'' ∧ (∀ v ∈ B', σ'' v ≠ none) ∧ ∀ st ∈ sts, ∀ g, gs[st.goalIx]? = some g → SatGoal (factsI F) V s σ'' g) ∧
    (∀ σ τ, (∀ v ∈ B, σ v ≠ none) → Ext σ τ → (∀ st ∈ sts, ∀ g, gs[st.goalIx]? = some g → SatGoal (factsI F) V s τ g) →
        ∃ σ'' ∈ runSteps F V s sts σ, Ext σ'' τ ∧ (∀ v ∈ B', σ'' v ≠ none))
  | [], gs, O, B, B', hc, _, _, _ => by
    have := checkSteps_nil hc; subst this
    refine ⟨fun σ σ'' hB h => ?_, fun σ τ hB he _ => ⟨σ, by simp [runSteps], he, hB⟩⟩
    simp only [runSteps, List.mem_singleton] at h; subst h
    exact ⟨Ext.refl _, hB, by simp⟩
  | .match_ i m acc :: rest, gs, O, B, B', hc, hnd, hlc, hinv => by
    obtain ⟨hg, hel, hacc, hc'⟩ := checkSteps_match hc
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨Srest, Crest⟩ := level_ok (F := F) (V := V) (s := s) rest gs O _ B' hc' hnd.2 hlc
      (LevelInv.step hinv hnd.1 hg)
    refine ⟨fun σ σ'' hB h => ?_, fun σ τ hB he hsat => ?_⟩
    · rw [runSteps.eq_2, List.mem_flatMap] at h
      obtain ⟨e, hce, h⟩ := h
      split at h
      · rename_i σ' hbm
        split at h
        · rename_i hme
          have E := bindMatch_ext hbm
          have hB' : ∀ v ∈ B ++ (Goal.match_ m).runBinds, σ' v ≠ none := by
            intro v hv
            rcases List.mem_append.1 hv with hv | hv
            · rw [Ext.eq_of_bound E (hB v hv)]; exact hB v hv
            · exact matchesEl_runBinds hme v hv
          obtain ⟨E', hb, hs⟩ := Srest σ' σ'' hB' h
          refine ⟨E.trans E', hb, fun st hst g hg' => ?_⟩
          rcases List.mem_cons.1 hst with rfl | hst
          · simp only [Step.goalIx] at hg'
            rw [hg] at hg'; cases hg'
            refine ⟨e, mem_candidates hce, ?_⟩
            rw [matchesEl_congr (fun v hv => Ext.eq_of_bound E' (matchesEl_bound hme v hv))]
            exact hme
          · exact hs st hst g hg'
        · simp at h
      · simp at h
    · obtain ⟨e, heV, hme⟩ := hsat _ (List.mem_cons_self) _ hg
      simp only [eligible, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true,
        Bool.not_eq_true'] at hel
      have hs : ∀ v ∈ m.scope.vars, σ v ≠ none := fun v hv => hB v (hel.1 v hv)
      have ht : m.withSubtypes = true → ∀ v ∈ m.type.vars, σ v ≠ none := by
        intro hw v hv
        rcases hel.2 with h | h
        · rw [hw] at h; cases h
        · cases hx : m.type with
          | var w =>
            rw [hx] at h hv; simp only [Slot.vars, List.mem_singleton] at hv; subst hv
            simp only [Slot.known, List.contains_iff_mem] at h
            exact hB v h
          | term _ => rw [hx] at hv; simp [Slot.vars] at hv
          | any => rw [hx] at hv; simp [Slot.vars] at hv
      obtain ⟨σ', hbm, E1, E2, hag⟩ := bindMatch_complete hme he hs ht
      have hme' : matchesEl V s σ' m e = true := by rw [matchesEl_congr hag]; exact hme
      have hce : e ∈ candidates V σ s m acc := by
        cases acc with
        | lookup => exact lookup_complete hacc hB he hme heV
        | scan p => exact scan_complete hacc hB hs he hme heV
      have hB' : ∀ v ∈ B ++ (Goal.match_ m).runBinds, σ' v ≠ none := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · rw [Ext.eq_of_bound E1 (hB v hv)]; exact hB v hv
        · exact matchesEl_runBinds hme' v hv
      obtain ⟨σ'', hmem, E3, hb⟩ := Crest σ' τ hB' E2 (fun st hst g hg' => hsat st (List.mem_cons_of_mem _ hst) g hg')
      refine ⟨σ'', ?_, E3, hb⟩
      rw [runSteps.eq_2, List.mem_flatMap]
      exact ⟨e, hce, by simp only [hbm, hme', ite_true]; exact hmem⟩
  | .cmp i op x y :: rest, gs, O, B, B', hc, hnd, hlc, hinv => by
    obtain ⟨hg, hel, hc'⟩ := checkSteps_cmp hc
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨Srest, Crest⟩ := level_ok (F := F) (V := V) (s := s) rest gs O _ B' hc' hnd.2 hlc
      (LevelInv.step hinv hnd.1 hg)
    have bound' : ∀ σ σ', (∀ v ∈ B, σ v ≠ none) → σ' ∈ cmpStep σ op x y →
        Ext σ σ' ∧ ∀ v ∈ B ++ (Goal.cmp op x y).runBinds, σ' v ≠ none := by
      intro σ σ' hB h
      obtain ⟨E, a, b, ha, hb, _⟩ := cmpStep_sound h
      refine ⟨E, fun v hv => ?_⟩
      simp only [Goal.runBinds, List.mem_append] at hv
      rcases hv with hv | hv | hv
      · rw [Ext.eq_of_bound E (hB v hv)]; exact hB v hv
      · exact Slot.bound_of_get ha v hv
      · exact Slot.bound_of_get hb v hv
    refine ⟨fun σ σ'' hB h => ?_, fun σ τ hB he hsat => ?_⟩
    · rw [runSteps.eq_3, List.mem_flatMap] at h
      obtain ⟨σ', h1, h2⟩ := h
      obtain ⟨E, hB'⟩ := bound' σ σ' hB h1
      obtain ⟨_, a, b, ha, hb, hcmp⟩ := cmpStep_sound h1
      obtain ⟨E', hb', hs⟩ := Srest σ' σ'' hB' h2
      refine ⟨E.trans E', hb', fun st hst g hg' => ?_⟩
      rcases List.mem_cons.1 hst with rfl | hst
      · simp only [Step.goalIx] at hg'
        rw [hg] at hg'; cases hg'
        exact ⟨a, b, Slot.get_ext E' ha, Slot.get_ext E' hb, hcmp⟩
      · exact hs st hst g hg'
    · obtain ⟨a, b, ha, hb, hcmp⟩ := hsat _ (List.mem_cons_self) _ hg
      obtain ⟨σ', h1, E2⟩ := cmpStep_complete hel hB he ha hb hcmp
      obtain ⟨_, hB'⟩ := bound' σ σ' hB h1
      obtain ⟨σ'', hmem, E3, hb'⟩ := Crest σ' τ hB' E2 (fun st hst g hg' => hsat st (List.mem_cons_of_mem _ hst) g hg')
      exact ⟨σ'', by rw [runSteps.eq_3, List.mem_flatMap]; exact ⟨σ', h1, hmem⟩, E3, hb'⟩
  | .not i ls sub :: rest, gs, O, B, B', hc, hnd, hlc, hinv => by
    obtain ⟨body, hg, hel, hcl, hc'⟩ := checkSteps_not hc
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨Srest, Crest⟩ := level_ok (F := F) (V := V) (s := s) rest gs O B B' hc' hnd.2 hlc hinv.tail
    -- the inner level
    obtain ⟨_, hnd', Bs, hcs⟩ := checkLevel_iff.1 hcl
    have hlg := hlc i _ hg
    simp only [LcG] at hlg
    have hdis : ∀ v ∈ B, v ∉ ls := by
      intro v hv hl
      apply hlg.1 v hl
      rcases hinv v hv with h | ⟨j, h', hj, hj', hv'⟩
      · exact .inl h
      · exact .inr ⟨j, h', fun e => hj (by rw [e]; exact List.mem_cons_self), hj', hv'⟩
    obtain ⟨Ssub, Csub⟩ := level_ok (F := F) (V := V) (s := s) sub body _ B Bs hcs hnd' (LcL_ix body hlg.2)
      (fun v hv => .inl (by
        rcases hinv v hv with h | ⟨j, h', hj, hj', hv'⟩
        · exact .inl h
        · exact .inr ⟨j, h', fun e => hj (by rw [e]; exact List.mem_cons_self), hj', hv'⟩))
    simp only [eligible, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hel
    have key : ∀ σ, (∀ v ∈ B, σ v ≠ none) →
        ((runSteps F V s sub (σ.clear ls)).isEmpty = true ↔ SatGoal (factsI F) V s σ (.not ls body)) := by
      intro σ hB
      have hBc : ∀ v ∈ B, σ.clear ls v ≠ none := by
        intro v hv; simp only [Subst.clear, List.contains_iff_mem, hdis v hv, ite_false]; exact hB v hv
      constructor
      · intro hE
        simp only [SatGoal]
        rintro ⟨σ', h1, h2⟩
        have Ec : Ext (σ.clear ls) σ' := by
          intro v t hv
          simp only [Subst.clear, List.contains_iff_mem] at hv
          split at hv
          · cases hv
          · rename_i hl; rw [h1 v hl]; exact hv
        obtain ⟨σ''', hmem, _⟩ := Csub (σ.clear ls) σ' hBc Ec ((satAll_steps hcl).1 h2)
        rw [List.isEmpty_iff] at hE
        rw [hE] at hmem; simp at hmem
      · intro hS
        apply Classical.byContradiction
        intro hE
        obtain ⟨σ''', hmem⟩ : ∃ x, x ∈ runSteps F V s sub (σ.clear ls) := by
          cases hr : runSteps F V s sub (σ.clear ls) with
          | nil => rw [hr] at hE; simp at hE
          | cons x _ => exact ⟨x, by simp⟩
        obtain ⟨Ec, _, hsat⟩ := Ssub (σ.clear ls) σ''' hBc hmem
        have hall := (satAll_steps hcl).2 hsat
        simp only [SatGoal] at hS
        apply hS
        refine ⟨fun v => if v ∈ ls then σ''' v else σ v, fun v hv => by simp [hv], ?_⟩
        refine (SatAll_congr body (fun v hv => ?_)).1 hall
        by_cases hl : v ∈ ls
        · simp [hl]
        · have hvB : v ∈ B := by
            rcases hel v hv with h | h
            · exact absurd h hl
            · exact h
          simp only [hl, ite_false]
          have hc : σ.clear ls v = σ v := by simp [Subst.clear, hl]
          rw [← hc]
          exact Ext.eq_of_bound Ec (hBc v hvB)
    have transfer : ∀ σ σ', (∀ v ∈ B, σ v ≠ none) → Ext σ σ' →
        (SatGoal (factsI F) V s σ (.not ls body) ↔ SatGoal (factsI F) V s σ' (.not ls body)) := by
      intro σ σ' hB E
      apply SatGoal_not_congr
      intro v hv hl
      have hvB : v ∈ B := by
        rcases hel v hv with h | h
        · exact absurd h hl
        · exact h
      exact (Ext.eq_of_bound E (hB v hvB)).symm
    refine ⟨fun σ σ'' hB h => ?_, fun σ τ hB he hsat => ?_⟩
    · rw [runSteps.eq_4] at h
      split at h
      · rename_i hE
        obtain ⟨E', hb', hs⟩ := Srest σ σ'' hB h
        refine ⟨E', hb', fun st hst g hg' => ?_⟩
        rcases List.mem_cons.1 hst with rfl | hst
        · simp only [Step.goalIx] at hg'
          rw [hg] at hg'; cases hg'
          exact (transfer σ σ'' hB E').1 ((key σ hB).1 hE)
        · exact hs st hst g hg'
      · simp at h
    · have hS := hsat _ (List.mem_cons_self) _ hg
      have hE := (key σ hB).2 ((transfer σ τ hB he).2 hS)
      obtain ⟨σ'', hmem, E3, hb'⟩ := Crest σ τ hB he (fun st hst g hg' => hsat st (List.mem_cons_of_mem _ hst) g hg')
      exact ⟨σ'', by rw [runSteps.eq_4]; simp only [hE, ite_true]; exact hmem, E3, hb'⟩
  | .call i p as r :: rest, gs, O, B, B', hc, hnd, hlc, hinv => by
    obtain ⟨hg, hel, hc'⟩ := checkSteps_call hc
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨Srest, Crest⟩ := level_ok (F := F) (V := V) (s := s) rest gs O _ B' hc' hnd.2 hlc
      (LevelInv.step hinv hnd.1 hg)
    have hsc : ∀ v ∈ r.vars, v ∈ B := by
      intro v hv
      have hel' := hel
      simp only [eligible, List.all_eq_true, List.contains_iff_mem] at hel'
      exact hel' v hv
    refine ⟨fun σ σ'' hB h => ?_, fun σ τ hB he hsat => ?_⟩
    · rw [runSteps.eq_5] at h
      split at h
      · simp at h
      · rename_i sc hres
        rw [List.mem_flatMap] at h
        obtain ⟨ts, hts, h⟩ := h
        split at h
        · rename_i σ' hba
          split at h
          · rename_i hm
            obtain ⟨E, -⟩ := bindArgs_ext hba
            have hB2 : ∀ v ∈ B ++ (Goal.call p as r).runBinds, σ' v ≠ none := by
              intro v hv
              rcases List.mem_append.1 hv with hv | hv
              · rw [Ext.eq_of_bound E (hB v hv)]; exact hB v hv
              · exact mapM_get_bound hm v (by simpa [Goal.runBinds] using hv)
            obtain ⟨E', hb, hs⟩ := Srest σ' σ'' hB2 h
            refine ⟨E.trans E', hb, fun st hst g hg' => ?_⟩
            rcases List.mem_cons.1 hst with rfl | hst
            · simp only [Step.goalIx] at hg'
              rw [hg] at hg'; cases hg'
              refine ⟨sc, ts, ?_, ?_, hts⟩
              · rw [← hres]
                exact ScopeRef.resolve_congr' (fun v hv => by
                  rw [Ext.eq_of_bound E' (by rw [Ext.eq_of_bound E (hB v (hsc v hv))]; exact hB v (hsc v hv)),
                    Ext.eq_of_bound E (hB v (hsc v hv))])
              · rw [← hm]
                exact mapM_get_congr as (fun v hv => Ext.eq_of_bound E' (mapM_get_bound hm v hv))
            · exact hs st hst g hg'
          · simp at h
        · simp at h
    · obtain ⟨sc, ts, hres, hmap, hts⟩ := hsat _ (List.mem_cons_self) _ hg
      have hres' : r.resolve σ s = some sc := by
        rw [← hres]
        exact ScopeRef.resolve_congr' (fun v hv => (Ext.eq_of_bound he (hB v (hsc v hv))).symm)
      obtain ⟨σ', hba, E2⟩ := bindArgs_complete as ts he hmap
      obtain ⟨E1, hbd⟩ := bindArgs_ext hba
      have hm : as.mapM (·.get σ') = some ts := by
        rw [← hmap]
        exact mapM_get_congr as (fun v hv => (Ext.eq_of_bound E2 (hbd v hv)).symm)
      have hB2 : ∀ v ∈ B ++ (Goal.call p as r).runBinds, σ' v ≠ none := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · rw [Ext.eq_of_bound E1 (hB v hv)]; exact hB v hv
        · exact mapM_get_bound hm v (by simpa [Goal.runBinds] using hv)
      obtain ⟨σ'', hmem, E3, hb⟩ := Crest σ' τ hB2 E2 (fun st hst g hg' => hsat st (List.mem_cons_of_mem _ hst) g hg')
      refine ⟨σ'', ?_, E3, hb⟩
      rw [runSteps.eq_5, hres']
      simp only
      rw [List.mem_flatMap]
      exact ⟨ts, hts, by simp only [hba, hm, ite_true]; exact hmem⟩
termination_by sts => sizeOf sts

theorem mapM_option_congr {α β : Type} {f g : α → Option β} : ∀ (l : List α), (∀ x ∈ l, f x = g x) →
    l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons]
    rw [h x List.mem_cons_self, mapM_option_congr l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem restrict_congr {σ τ : Subst} {ans : List Var} (hb : ∀ v ∈ ans, σ v ≠ none) (he : Ext σ τ) :
    restrict σ ans = restrict τ ans := by
  unfold restrict
  exact mapM_option_congr _ (fun v hv => by rw [Ext.eq_of_bound he (hb v (mem_sortVars.1 hv))])

theorem runWith_iff_isAnswerI {F : Facts} {g : Graph} {a : AsOf} {sc : Scope} {q : Query} {p : Plan} {τ : Answer} :
    Annotated q → Goal.unscopedL q.body = true → planOk q p = true →
    (τ ∈ runWith F g a sc p ↔ IsAnswerI (factsI F) g a sc q τ) := by
  intro ha hu hp
  simp only [planOk, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hans, hcl⟩, hfin⟩ := hp
  obtain ⟨_, hnd, B', hc⟩ := checkLevel_iff.1 hcl
  rw [hc] at hfin
  simp only [List.all_eq_true, List.contains_iff_mem] at hfin
  have hlc : LcIx (· ∈ q.answer) (Query.flatten q).body :=
    LcL_ix _ (LcL_flattenL q.body .all (by simp [ScopeRef.vars]) ha.lc)
  obtain ⟨S, C⟩ := level_ok (F := F) (V := View g a) (s := some sc) p.steps _ (· ∈ q.answer) [] B'
    hc hnd hlc (by simp [LevelInv])
  have hflat : ∀ σ, SatAll (factsI F) (View g a) (some sc) σ q.body ↔
      ∀ st ∈ p.steps, ∀ g', (Query.flatten q).body[st.goalIx]? = some g' →
        SatGoal (factsI F) (View g a) (some sc) σ g' := fun σ => by
    rw [← satAll_steps hcl]
    exact (flattenL_sat q.body (r := .all) hu (Annotated.localsFree ha)).symm
  unfold runWith IsAnswerI
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨σ'', hmem, hr⟩
    obtain ⟨_, _, hsat⟩ := S (fun _ => none) σ'' (by simp) hmem
    exact ⟨σ'', (hflat σ'').2 hsat, hans ▸ hr⟩
  · rintro ⟨σ, hsat, hr⟩
    obtain ⟨σ'', hmem, E, hb⟩ := C (fun _ => none) σ (by simp) (fun v t h => by simp at h) ((hflat σ).1 hsat)
    refine ⟨σ'', hmem, ?_⟩
    rw [hans, restrict_congr (fun v hv => hb v (hfin v hv)) E]
    exact hr

theorem factsI_noFacts : factsI noFacts = noCalls := by
  funext sc p ts
  simp [factsI, noFacts, noCalls]

theorem run_iff_isAnswer' {g : Graph} {a : AsOf} {sc : Scope} {q : Query} {p : Plan} {τ : Answer} :
    Annotated q → Goal.unscopedL q.body = true → planOk q p = true →
    (τ ∈ run g a sc p ↔ IsAnswer g a sc q τ) := by
  intro ha hu hp
  have := runWith_iff_isAnswerI (F := noFacts) (g := g) (a := a) (sc := sc) (τ := τ) ha hu hp
  rw [factsI_noFacts] at this
  exact this

/-! ## Helpers: instantiation -/

theorem lookup_mem {ρ : Answer} {v : Var} {t : Term} : ρ.lookup v = some t → (v, t) ∈ ρ := by
  induction ρ with
  | nil => simp [List.lookup]
  | cons x ρ ih =>
    obtain ⟨k, u⟩ := x
    intro h
    by_cases hk : v = k
    · subst hk; simp [List.lookup] at h; subst h; simp
    · have : (v == k) = false := by simpa using hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_isSome_of_mem {ρ : Answer} {v : Var} : v ∈ ρ.map Prod.fst → (ρ.lookup v).isSome := by
  induction ρ with
  | nil => simp
  | cons x ρ ih =>
    obtain ⟨k, u⟩ := x
    intro h
    by_cases hk : v = k
    · subst hk; simp [List.lookup]
    · have : (v == k) = false := by simpa using hk
      simp only [List.lookup, this]
      simp only [List.map_cons, List.mem_cons, hk, false_or] at h
      exact ih h

theorem lookup_of_mem {ρ : Answer} {x : Var × Term} (hn : (ρ.map Prod.fst).Nodup) (hx : x ∈ ρ) :
    ρ.lookup x.1 = some x.2 := by
  induction ρ with
  | nil => simp at hx
  | cons y ρ ih =>
    obtain ⟨k, u⟩ := y
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [List.lookup]
    · have hk : x.1 ≠ k := fun e => hn.1 (e ▸ List.mem_map_of_mem hx)
      have : (x.1 == k) = false := by simpa using hk
      simp only [List.lookup, this]
      exact ih hn.2 hx

theorem Slot.inst_get {ρ : Answer} {σ : Subst} (hρ : ∀ v t, ρ.lookup v = some t → σ v = some t) (x : Slot) :
    (x.inst ρ).get σ = x.get σ := by
  cases x with
  | var v =>
    cases h : ρ.lookup v with
    | none => simp [Slot.inst, h]
    | some t => simp [Slot.inst, h, Slot.get, hρ v t h]
  | term _ => rfl
  | any => rfl

theorem Slot.inst_agrees {ρ : Answer} {σ : Subst} (hρ : ∀ v t, ρ.lookup v = some t → σ v = some t) (x : Slot)
    (t : Term) : (x.inst ρ).agrees σ t = x.agrees σ t := by
  cases x with
  | var v =>
    cases h : ρ.lookup v with
    | none => simp [Slot.inst, h]
    | some u => simp [Slot.inst, h, Slot.agrees, hρ v u h]
  | term _ => rfl
  | any => rfl

theorem Slot.inst_any {ρ : Answer} (x : Slot) : (x.inst ρ == .any) = (x == .any) := by
  cases x with
  | var v => cases h : ρ.lookup v <;> simp only [Slot.inst, h] <;> rfl
  | term _ => rfl
  | any => rfl

theorem Slot.inst_scope? {ρ : Answer} {σ : Subst} (hρ : ∀ v t, ρ.lookup v = some t → σ v = some t) (x : Slot) :
    (x.inst ρ).scope? σ = x.scope? σ := by
  simp only [Slot.scope?, Slot.inst_get hρ]

theorem ScopeRef.resolve_inst {σ : Subst} {ρ : Answer} (hρ : ∀ v t, ρ.lookup v = some t → σ v = some t)
    (sc : ScopeRef) (s : Option Scope) : (sc.inst ρ).resolve σ s = sc.resolve σ s := by
  cases sc with
  | all => rfl
  | slot x => simp only [ScopeRef.inst, ScopeRef.resolve, Slot.inst_scope? hρ]

theorem matchesEl_inst {V : List Element} {s : Option Scope} {ρ : Answer} {σ : Subst}
    (hρ : ∀ v t, ρ.lookup v = some t → σ v = some t) (m : Match) (e : Element) :
    matchesEl V s σ (m.inst ρ) e = matchesEl V s σ m e := by
  have hr : (m.inst ρ).scope.resolve σ s = m.scope.resolve σ s := by
    simp only [Match.inst]
    cases m.scope with
    | all => rfl
    | slot x => simp only [ScopeRef.inst, ScopeRef.resolve, Slot.inst_scope? hρ]
  simp only [matchesEl, typeAgrees, hr]
  simp only [Match.inst, Slot.inst_agrees hρ, Slot.inst_get hρ, Slot.inst_any]

theorem mapM_inst {ρ : Answer} {σ : Subst} (hρ : ∀ v t, ρ.lookup v = some t → σ v = some t) :
    ∀ (as : List Slot), (as.map (·.inst ρ)).mapM (·.get σ) = as.mapM (·.get σ)
  | [] => rfl
  | a :: as => by simp only [List.map_cons, List.mapM_cons, Slot.inst_get hρ, mapM_inst hρ as]

mutual
theorem SatGoal_inst {I : Interp} {V : List Element} {ρ : Answer} : ∀ (g : Goal) {s : Option Scope}
    {σ : Subst} {O : Var → Prop}, (∀ v t, ρ.lookup v = some t → σ v = some t) →
    (∀ v, (ρ.lookup v).isSome → O v) → LcG O g →
    (SatGoal I V s σ (g.inst ρ) ↔ SatGoal I V s σ g)
  | .match_ m, s, σ, O, hρ, _, _ => by
    simp only [Goal.inst, SatGoal, SatMatch, matchesEl_inst hρ]
  | .cmp op a b, s, σ, O, hρ, _, _ => by
    simp only [Goal.inst, SatGoal, Slot.inst_get hρ]
  | .call p as sc, s, σ, O, hρ, _, _ => by
    simp only [Goal.inst, SatGoal, mapM_inst hρ, ScopeRef.resolve_inst hρ]
  | .scoped sl b, s, σ, O, hρ, hO, hl => by
    simp only [LcG] at hl
    simp only [Goal.inst, SatGoal, Slot.inst_scope? hρ]
    exact SatAll_inst b hρ (fun v hv => .inl (hO v hv)) hl
  | .not ls b, s, σ, O, hρ, hO, hl => by
    simp only [LcG] at hl
    simp only [Goal.inst, SatGoal]
    apply not_congr
    apply exists_congr
    intro σ'
    apply and_congr_right
    intro h1
    apply SatAll_inst b (fun v t ht => ?_) hO hl.2
    have hv : v ∉ ls := fun hl' => hl.1 v hl' (hO v (by simp [ht]))
    rw [h1 v hv]; exact hρ v t ht
theorem SatAll_inst {I : Interp} {V : List Element} {ρ : Answer} : ∀ (gs : List Goal) {s : Option Scope}
    {σ : Subst} {O : Var → Prop}, (∀ v t, ρ.lookup v = some t → σ v = some t) →
    (∀ v, (ρ.lookup v).isSome → O v) → LcL O gs →
    (SatAll I V s σ (Goal.instL ρ gs) ↔ SatAll I V s σ gs)
  | [], _, _, _, _, _, _ => by simp only [Goal.instL, SatAll]
  | g :: gs, s, σ, O, hρ, hO, hl => by
    simp only [LcL] at hl
    simp only [Goal.instL, SatAll]
    exact and_congr (SatGoal_inst g hρ (fun v hv => .inl (hO v hv)) hl.1)
      (SatAll_inst gs hρ (fun v hv => .inl (hO v hv)) hl.2)
end

theorem Slot.vars_inst {ρ : Answer} {v : Var} (x : Slot) (h : v ∈ (x.inst ρ).vars) : ρ.lookup v = none := by
  cases x with
  | var w =>
    cases hw : ρ.lookup w with
    | none => simp [Slot.inst, hw, Slot.vars] at h; subst h; exact hw
    | some t => simp [Slot.inst, hw, Slot.vars] at h
  | term _ => simp [Slot.inst, Slot.vars] at h
  | any => simp [Slot.inst, Slot.vars] at h

theorem ScopeRef.vars_inst {ρ : Answer} {v : Var} (sc : ScopeRef) (h : v ∈ (sc.inst ρ).vars) :
    ρ.lookup v = none := by
  cases sc with
  | all => simp [ScopeRef.inst, ScopeRef.vars] at h
  | slot x => exact Slot.vars_inst x (by simpa [ScopeRef.inst, ScopeRef.vars] using h)

mutual
theorem vars_inst {ρ : Answer} {v : Var} : ∀ (g : Goal), v ∈ (g.inst ρ).vars → ρ.lookup v = none
  | .match_ m, h => by
    simp only [Goal.inst, Goal.vars, Match.vars, Match.inst, List.mem_append] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · exact Slot.vars_inst _ h
    · exact Slot.vars_inst _ h
    · exact Slot.vars_inst _ h
    · exact Slot.vars_inst _ h
    · exact Slot.vars_inst _ h
    · cases hs : m.scope with
      | all => rw [hs] at h; simp [ScopeRef.inst, ScopeRef.vars] at h
      | slot x => rw [hs] at h; exact Slot.vars_inst x (by simpa [ScopeRef.inst, ScopeRef.vars] using h)
  | .cmp _ a b, h => by
    simp only [Goal.inst, Goal.vars, List.mem_append] at h
    rcases h with h | h
    · exact Slot.vars_inst _ h
    · exact Slot.vars_inst _ h
  | .call _ as sc, h => by
    simp only [Goal.inst, Goal.vars, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with h | h
    · obtain ⟨_, ⟨x, _, rfl⟩, h⟩ := h
      exact Slot.vars_inst x h
    · exact ScopeRef.vars_inst sc h
  | .not _ b, h => by
    simp only [Goal.inst, Goal.vars] at h
    exact varsL_instL b h
  | .scoped sl b, h => by
    simp only [Goal.inst, Goal.vars, List.mem_append] at h
    rcases h with h | h
    · exact Slot.vars_inst _ h
    · exact varsL_instL b h
theorem varsL_instL {ρ : Answer} {v : Var} : ∀ (gs : List Goal), v ∈ Goal.varsL (Goal.instL ρ gs) → ρ.lookup v = none
  | [], h => by simp [Goal.instL, Goal.varsL] at h
  | g :: gs, h => by
    simp only [Goal.instL, Goal.varsL, List.mem_append] at h
    rcases h with h | h
    · exact vars_inst g h
    · exact varsL_instL gs h
end

/-! ## Helpers: Answers as sorted lists -/

theorem mapM_bind_spec {σ : Subst} : ∀ (l : List Var) (τ : Answer),
    l.mapM (fun v => (σ v).map (v, ·)) = some τ → τ.map Prod.fst = l ∧ ∀ x ∈ τ, σ x.1 = some x.2
  | [], τ, h => by simp at h; subst h; simp
  | v :: l, τ, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨t, ht, rfl⟩, τ', hτ', rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_bind_spec l τ' hτ'
    refine ⟨by simp [h1], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ht
    · exact h2 x hx

theorem mapM_bind_exists {σ : Subst} : ∀ (l : List Var), (∀ v ∈ l, σ v ≠ none) →
    ∃ τ, l.mapM (fun v => (σ v).map (v, ·)) = some τ
  | [], _ => ⟨[], rfl⟩
  | v :: l, h => by
    obtain ⟨τ', hτ'⟩ := mapM_bind_exists l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    cases hv : σ v with
    | none => exact absurd hv (h v List.mem_cons_self)
    | some t => exact ⟨(v, t) :: τ', by simp [List.mapM_cons, hv, hτ']⟩

theorem nodup_foldl_dedup : ∀ (l init : List Var), init.Nodup →
    (l.foldl (fun acc w => if acc.contains w then acc else acc ++ [w]) init).Nodup
  | [], _, h => h
  | w :: ws, init, h => by
    rw [List.foldl_cons]
    apply nodup_foldl_dedup ws
    split
    · exact h
    · rename_i hw
      rw [List.nodup_append]
      refine ⟨h, by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      intro e; subst e; exact hw (List.contains_iff_mem.2 ha)

theorem sortVars_strict (l : List Var) : (sortVars l).Pairwise (· < ·) := by
  unfold sortVars
  have hs := List.pairwise_mergeSort (le := fun a b : Var => decide (a ≤ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact Nat.le_trans h1 h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _)
    (l.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) [])
  have hn : (List.mergeSort (l.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) [])
      (fun a b : Var => decide (a ≤ b))).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (nodup_foldl_dedup l [] List.nodup_nil)
  refine (hs.and hn).imp ?_
  intro a b ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1; exact Nat.lt_of_le_of_ne h1 h2

theorem restrict_spec {σ : Subst} {ans : List Var} {τ : Answer} (h : restrict σ ans = some τ) :
    τ.Pairwise (fun x y => x.1 < y.1) ∧ ∀ x, x ∈ τ ↔ x.1 ∈ ans ∧ σ x.1 = some x.2 := by
  obtain ⟨h1, h2⟩ := mapM_bind_spec _ _ h
  refine ⟨?_, fun x => ⟨fun hx => ⟨mem_sortVars.1 (h1 ▸ List.mem_map_of_mem hx), h2 x hx⟩, fun ⟨hx, hσ⟩ => ?_⟩⟩
  · have := sortVars_strict ans
    rw [← h1, List.pairwise_map] at this
    exact this
  · have : x.1 ∈ τ.map Prod.fst := h1 ▸ mem_sortVars.2 hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 this
    have h3 := h2 y hy
    rw [hyx, hσ] at h3
    have hxy : y = x := Prod.ext hyx (Option.some.inj h3).symm
    rw [← hxy]; exact hy

theorem restrict_exists {σ : Subst} {ans : List Var} (h : ∀ v ∈ ans, σ v ≠ none) :
    ∃ τ, restrict σ ans = some τ :=
  mapM_bind_exists _ (fun v hv => h v (mem_sortVars.1 hv))

theorem eq_of_strict : ∀ (l₁ l₂ : Answer), l₁.Pairwise (fun x y => x.1 < y.1) → l₂.Pairwise (fun x y => x.1 < y.1) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by simpa using (h y).2 List.mem_cons_self
  | x :: _, [], _, _, h => by simpa using (h x).1 List.mem_cons_self
  | x :: xs, y :: ys, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hxy : x = y := by
      apply Classical.byContradiction
      intro hne
      have hx := (h x).1 List.mem_cons_self
      have hy := (h y).2 List.mem_cons_self
      rcases List.mem_cons.1 hx with e | hx
      · exact hne e
      rcases List.mem_cons.1 hy with e | hy
      · exact hne e.symm
      exact Nat.lt_asymm (h₂.1 x hx) (h₁.1 y hy)
    subst hxy
    rw [eq_of_strict xs ys h₁.2 h₂.2 (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)]
    · have := (h z).1 (List.mem_cons_of_mem _ hz)
      rcases List.mem_cons.1 this with e | h'
      · subst e; exact absurd (h₁.1 _ hz) (Nat.lt_irrefl _)
      · exact h'
    · have := (h z).2 (List.mem_cons_of_mem _ hz)
      rcases List.mem_cons.1 this with e | h'
      · subst e; exact absurd (h₂.1 _ hz) (Nat.lt_irrefl _)
      · exact h'

theorem mergeSort_strict {L : Answer} (hn : (L.map Prod.fst).Nodup) :
    (L.mergeSort (fun u v => u.1 ≤ v.1)).Pairwise (fun x y => x.1 < y.1) := by
  have hs := List.pairwise_mergeSort (le := fun u v : Var × Term => decide (u.1 ≤ v.1))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact Nat.le_trans h1 h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total _ _) L
  have hn' : ((L.mergeSort (fun u v => u.1 ≤ v.1)).map Prod.fst).Nodup :=
    ((List.mergeSort_perm _ _).map Prod.fst).nodup_iff.2 hn
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at hn'
  refine (hs.and hn').imp ?_
  intro a b ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1; exact Nat.lt_of_le_of_ne h1 h2

theorem restrict_bound {σ : Subst} {ans : List Var} {τ : Answer} (h : restrict σ ans = some τ) :
    ∀ v ∈ ans, σ v ≠ none := by
  obtain ⟨h1, h2⟩ := mapM_bind_spec _ _ h
  intro v hv
  have : v ∈ τ.map Prod.fst := h1 ▸ mem_sortVars.2 hv
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 this
  rw [h2 y hy]; simp

theorem restrict_keys {σ : Subst} {ans : List Var} {τ : Answer} (h : restrict σ ans = some τ) :
    (τ.map Prod.fst).Nodup ∧ ∀ v ∈ τ.map Prod.fst, v ∈ ans := by
  obtain ⟨h1, _⟩ := mapM_bind_spec _ _ h
  refine ⟨?_, fun v hv => mem_sortVars.1 (h1 ▸ hv)⟩
  rw [h1, List.nodup_iff_pairwise_ne]
  exact (sortVars_strict ans).imp (fun h e => by subst e; exact Nat.lt_irrefl _ h)

theorem eval_instantiate' {g : Graph} {a : AsOf} {sc : Scope} {q : Query} {τ : Answer} {ρ : Answer} {q' : Query} :
    Annotated q → Query.instantiate ρ q = .ok q' → (ρ.map Prod.fst).Nodup →
    ((IsAnswer g a sc q τ ∧ ∀ x ∈ ρ, x ∈ τ) ↔
      ∃ τ', IsAnswer g a sc q' τ' ∧ τ = (τ' ++ ρ).mergeSort (fun u v => u.1 ≤ v.1)) := by
  intro ha hq hn
  unfold Query.instantiate at hq
  split at hq
  · cases hq
  rename_i hf
  simp only [Except.ok.injEq] at hq
  subst hq
  have hρans : ∀ x ∈ ρ, x.1 ∈ q.answer := by
    intro x hx
    have := List.find?_eq_none.1 hf x hx
    simpa using this
  have hdom : ∀ v, (ρ.lookup v).isSome → v ∈ q.answer := by
    intro v hv
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hv
    exact hρans _ (lookup_mem ht)
  have hlc := ha.lc
  have hkeys : ∀ {σ' : Subst} {τ' : Answer},
      restrict σ' (q.answer.filter fun v => (ρ.lookup v).isNone) = some τ' → ((τ' ++ ρ).map Prod.fst).Nodup := by
    intro σ' τ' h
    obtain ⟨k1, k2⟩ := restrict_keys h
    rw [List.map_append, List.nodup_append]
    refine ⟨k1, hn, fun x hx y hy e => ?_⟩
    subst e
    have h1 := (List.mem_filter.1 (k2 x hx)).2
    have h2 := lookup_isSome_of_mem hy
    simp only [Option.isNone_iff_eq_none] at h1
    rw [h1] at h2; cases h2
  unfold IsAnswer IsAnswerI
  constructor
  · rintro ⟨⟨σ, hsat, hr⟩, hsub⟩
    have hρσ : ∀ v t, ρ.lookup v = some t → σ v = some t :=
      fun v t ht => (((restrict_spec hr).2 _).1 (hsub _ (lookup_mem ht))).2
    have hsat' := (SatAll_inst (I := noCalls) (V := View g a) (s := some sc) q.body hρσ hdom hlc).2 hsat
    obtain ⟨τ', hτ'⟩ := restrict_exists (σ := σ) (ans := q.answer.filter fun v => (ρ.lookup v).isNone)
      (fun v hv => restrict_bound hr v (List.mem_filter.1 hv).1)
    refine ⟨τ', ⟨σ, hsat', hτ'⟩, ?_⟩
    apply eq_of_strict _ _ (restrict_spec hr).1 (mergeSort_strict (hkeys hτ'))
    intro x
    rw [List.mem_mergeSort, List.mem_append, (restrict_spec hr).2, (restrict_spec hτ').2]
    constructor
    · rintro ⟨h1, h2⟩
      cases hl : ρ.lookup x.1 with
      | none => exact .inl ⟨List.mem_filter.2 ⟨h1, by simp [hl]⟩, h2⟩
      | some t =>
        have h3 := hρσ _ _ hl
        rw [h2] at h3
        have hx : x = (x.1, t) := Prod.ext rfl (Option.some.inj h3)
        rw [hx]; exact .inr (lookup_mem hl)
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨(List.mem_filter.1 h1).1, h2⟩
      · exact ⟨hρans x h, hρσ _ _ (lookup_of_mem hn h)⟩
  · rintro ⟨τ', ⟨σ', hsat, hr⟩, rfl⟩
    let σ : Subst := fun v => match ρ.lookup v with | some t => some t | none => σ' v
    have hσn : ∀ v, ρ.lookup v = none → σ v = σ' v := fun v h => by simp [σ, h]
    have hρσ : ∀ v t, ρ.lookup v = some t → σ v = some t := fun v t h => by simp [σ, h]
    have hsat1 : SatAll noCalls (View g a) (some sc) σ (Goal.instL ρ q.body) :=
      (SatAll_congr _ (fun v hv => hσn v (varsL_instL q.body hv))).2 hsat
    have hsat2 := (SatAll_inst (I := noCalls) (V := View g a) (s := some sc) q.body hρσ hdom hlc).1 hsat1
    have hbound : ∀ v ∈ q.answer, σ v ≠ none := by
      intro v hv
      cases hl : ρ.lookup v with
      | none =>
        rw [hσn v hl]
        exact restrict_bound hr v (List.mem_filter.2 ⟨hv, by simp [hl]⟩)
      | some t => rw [hρσ v t hl]; simp
    obtain ⟨τ0, h0⟩ := restrict_exists hbound
    have heq : τ0 = (τ' ++ ρ).mergeSort (fun u v => u.1 ≤ v.1) := by
      apply eq_of_strict _ _ (restrict_spec h0).1 (mergeSort_strict (hkeys hr))
      intro x
      rw [List.mem_mergeSort, List.mem_append, (restrict_spec h0).2, (restrict_spec hr).2]
      constructor
      · rintro ⟨h1, h2⟩
        cases hl : ρ.lookup x.1 with
        | none =>
          rw [hσn _ hl] at h2
          exact .inl ⟨List.mem_filter.2 ⟨h1, by simp [hl]⟩, h2⟩
        | some t =>
          have h3 := hρσ _ _ hl
          rw [h2] at h3
          have hx : x = (x.1, t) := Prod.ext rfl (Option.some.inj h3)
          rw [hx]; exact .inr (lookup_mem hl)
      · rintro (⟨h1, h2⟩ | h)
        · have hl := (List.mem_filter.1 h1).2
          simp only [Option.isNone_iff_eq_none] at hl
          exact ⟨(List.mem_filter.1 h1).1, by rw [hσn _ hl]; exact h2⟩
        · exact ⟨hρans x h, hρσ _ _ (lookup_of_mem hn h)⟩
    refine ⟨⟨σ, hsat2, heq ▸ h0⟩, fun x hx => ?_⟩
    rw [List.mem_mergeSort]
    exact List.mem_append_right _ hx


/-! ## Helpers: the canonical plan schedules a call-free safe query -/

mutual
/-- No `_` where a goal needs a value: a closure type slot, the sides of a comparison. -/
def AnyOk : Goal → Prop
  | .match_ m => m.withSubtypes = true → m.type ≠ .any
  | .cmp _ a b => a ≠ .any ∧ b ≠ .any
  | .not _ b => AnyOkL b
  | .scoped _ b => AnyOkL b
  | .call _ _ _ => True
def AnyOkL : List Goal → Prop
  | [] => True
  | g :: gs => AnyOk g ∧ AnyOkL gs
end

mutual
/-- A flattened goal the planner can schedule: a Match, a comparison or a
negation, with no `_` where a value is needed. -/
def Sched : Goal → Prop
  | .match_ m => m.withSubtypes = true → m.type ≠ .any
  | .cmp _ a b => a ≠ .any ∧ b ≠ .any
  | .not _ b => SchedL b
  | .call _ _ _ => True
  | _ => False
def SchedL : List Goal → Prop
  | [] => True
  | g :: gs => Sched g ∧ SchedL gs
end

theorem SchedL_append : ∀ (l₁ l₂ : List Goal), SchedL l₁ → SchedL l₂ → SchedL (l₁ ++ l₂)
  | [], _, _, h => h
  | g :: l₁, l₂, h₁, h₂ => by
    simp only [SchedL, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, SchedL_append l₁ l₂ h₁.2 h₂⟩

theorem SchedL_mem : ∀ {gs : List Goal} {g : Goal}, SchedL gs → g ∈ gs → Sched g
  | g' :: gs, g, h, hg => by
    simp only [SchedL] at h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h.1
    · exact SchedL_mem h.2 hg

mutual
theorem sched_flatten : ∀ (g : Goal) (r : ScopeRef), AnyOk g → SchedL (Goal.flatten r g)
  | .match_ m, r, h => by simp only [AnyOk] at h; simp only [Goal.flatten, SchedL, Sched, and_true]; exact h
  | .cmp _ a b, r, h => by simp only [AnyOk] at h; simp [Goal.flatten, SchedL, Sched, h]
  | .not ls b, r, h => by
    simp only [AnyOk] at h
    simp only [Goal.flatten, SchedL, Sched, and_true]
    exact schedL_flattenL b r h
  | .scoped s b, r, h => by
    simp only [AnyOk] at h
    exact schedL_flattenL b (.slot s) h
  | .call _ _ _, _, _ => by simp [Goal.flatten, SchedL, Sched]
theorem schedL_flattenL : ∀ (gs : List Goal) (r : ScopeRef), AnyOkL gs → SchedL (Goal.flattenL r gs)
  | [], _, _ => by simp [Goal.flattenL, SchedL]
  | g :: gs, r, h => by
    simp only [AnyOkL] at h
    exact SchedL_append _ _ (sched_flatten g r h.1) (schedL_flattenL gs r h.2)
end

mutual
theorem SafeGoal_anyOk : ∀ (g : Goal) {o : List Var} {gs rest : List Goal}, SafeGoal o gs rest g → AnyOk g
  | .match_ m, _, _, _, h => by
    simp only [SafeGoal] at h
    simp only [AnyOk]
    exact fun hw => (h.2 hw).1
  | .cmp _ a b, _, _, _, h => by
    simp only [SafeGoal] at h
    simp only [AnyOk]
    exact ⟨h.2.1, h.2.2⟩
  | .not _ b, _, _, _, h => by
    simp only [SafeGoal, SafeConj] at h
    simp only [AnyOk]
    exact SafeEach_anyOk b h.2
  | .scoped _ b, _, _, _, h => by
    simp only [SafeGoal, SafeConj] at h
    simp only [AnyOk]
    exact SafeEach_anyOk b h.2.2
  | .call _ _ _, _, _, _, _ => by simp [AnyOk]
theorem SafeEach_anyOk : ∀ (l : List Goal) {o : List Var} {gs before : List Goal}, SafeEach o gs before l → AnyOkL l
  | [], _, _, _, _ => by simp [AnyOkL]
  | g :: l, _, _, _, h => by
    simp only [SafeEach] at h
    simp only [AnyOkL]
    exact ⟨SafeGoal_anyOk g h.1, SafeEach_anyOk l h.2⟩
end

theorem count_pos (g : Goal) : 1 ≤ Goal.count g := by
  cases g <;> simp [Goal.count]

theorem countL_filter : ∀ (P : List (Nat × Goal)) {i : Nat} {g : Goal}, (i, g) ∈ P → (P.map Prod.fst).Nodup →
    Goal.countL (P.map Prod.snd) = Goal.count g +
      Goal.countL ((P.filter (fun x => x.1 != i)).map Prod.snd)
  | [], _, _, h, _ => by simp at h
  | (j, h') :: P, i, g, hm, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hj : j = i
    · subst hj
      rcases List.mem_cons.1 hm with e | hm
      · simp only [Prod.mk.injEq] at e; obtain ⟨-, rfl⟩ := e
        have : P.filter (fun x => x.1 != j) = P := by
          apply List.filter_eq_self.2
          intro x hx
          have : x.1 ≠ j := fun e => hn.1 (e ▸ List.mem_map_of_mem hx)
          simpa using this
        simp [Goal.countL, this]
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) hm) hn.1
    · rcases List.mem_cons.1 hm with e | hm
      · simp only [Prod.mk.injEq] at e; exact absurd e.1.symm hj
      · have ih := countL_filter P hm hn.2
        have hb : (j != i) = true := by simpa using hj
        simp only [List.map_cons, Goal.countL, List.filter_cons, hb, ite_true]
        omega

theorem filter_fst_perm {P : List (Nat × Goal)} {i : Nat} (hi : i ∈ P.map Prod.fst) (hn : (P.map Prod.fst).Nodup) :
    (P.map Prod.fst).Perm (i :: (P.filter (fun x => x.1 != i)).map Prod.fst) := by
  have h1 := List.perm_cons_erase hi
  rw [hn.erase_eq_filter, List.filter_map] at h1
  exact h1

theorem accessOk_canonical (B : List Var) (m : Match) (he : eligible B (.match_ m) = true) :
    accessOk B m (canonicalAccess B m) = true := by
  have hsc : m.scope.vars.all B.contains = true := by
    simp only [eligible, Bool.and_eq_true] at he; exact he.1
  unfold canonicalAccess
  split
  · rename_i h; simpa [accessOk] using h
  · simp only [accessOk, hsc, Bool.true_and]; simp

theorem waitsFor_ne_nil {B : List Var} {g : Goal} (hs : Sched g) (he : eligible B g = false) :
    Goal.waitsFor B g ≠ [] := by
  intro hw
  cases g with
  | match_ m =>
    simp only [Sched] at hs
    simp only [Goal.waitsFor, List.filter_eq_nil_iff, List.mem_append, Bool.not_eq_true',
      Bool.not_eq_false] at hw
    simp only [eligible, Bool.and_eq_false_iff, List.all_eq_false, List.contains_iff_mem,
      Bool.or_eq_false_iff] at he
    rcases he with ⟨v, hv, hn⟩ | ⟨hw', hk⟩
    · have := hw v (.inl hv); simp_all
    · replace hw' : m.withSubtypes = true := by simpa using hw'
      cases ht : m.type with
      | var v =>
        have := hw v (.inr (by simp [hw', ht, Slot.vars]))
        rw [ht] at hk; simp_all [Slot.known]
      | term _ => rw [ht] at hk; simp [Slot.known] at hk
      | any => exact hs hw' ht
  | cmp op a b =>
    simp only [Sched] at hs
    simp only [Goal.waitsFor, List.filter_eq_nil_iff, List.mem_append, Bool.not_eq_true',
      Bool.not_eq_false] at hw
    have ka : a.known B = false → False := fun hk => by
      cases a with
      | var v => have := hw v (.inl (by simp [Slot.vars])); simp_all [Slot.known]
      | term _ => simp [Slot.known] at hk
      | any => exact hs.1 rfl
    have kb : b.known B = false → False := fun hk => by
      cases b with
      | var v => have := hw v (.inr (by simp [Slot.vars])); simp_all [Slot.known]
      | term _ => simp [Slot.known] at hk
      | any => exact hs.2 rfl
    cases op <;> simp only [eligible, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at he
    · exact ka he.1
    all_goals rcases he with h | h; exact ka h; exact kb h
  | not ls b =>
    simp only [Goal.waitsFor, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true'] at hw
    simp only [eligible, List.all_eq_false] at he
    obtain ⟨v, hv, h⟩ := he
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h
    exact hw v hv ⟨by simpa using (not_or.1 h).1, by simpa using (not_or.1 h).2⟩
  | «scoped» _ _ => simp [Sched] at hs
  | call p as r =>
    simp only [Goal.waitsFor, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false] at hw
    simp only [eligible, List.all_eq_false, List.contains_iff_mem] at he
    obtain ⟨v, hv, hn⟩ := he
    have := hw v hv
    simp_all

theorem indexed_fst (gs : List Goal) : (indexed gs).map Prod.fst = List.range gs.length :=
  List.map_fst_zip (by simp)

theorem indexed_snd (gs : List Goal) : (indexed gs).map Prod.snd = gs :=
  List.map_snd_zip (by simp)

theorem indexed_get {gs : List Goal} {p : Nat × Goal} (h : p ∈ indexed gs) : gs[p.1]? = some p.2 := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h
  rw [indexed, List.getElem?_zip_eq_some] at hk
  obtain ⟨h1, h2⟩ := hk
  have hlt : k < gs.length := by
    have := (List.getElem?_eq_some_iff.1 h1).1; simpa using this
  rw [List.getElem?_range hlt] at h1
  rw [← Option.some.inj h1]; exact h2

theorem greedy_ok : ∀ (f : Nat),
    (∀ (gs : List Goal) (B : List Var) (P : List (Nat × Goal)),
      stuckGoals f B P = none → 2 * Goal.countL (P.map Prod.snd) ≤ f → (∀ p ∈ P, Sched p.2) →
      (P.map Prod.fst).Nodup → (∀ p ∈ P, gs[p.1]? = some p.2) →
      ∃ B', checkSteps gs B (greedy f B P) = some B' ∧ (∀ v ∈ B, v ∈ B') ∧
        (∀ p ∈ P, ∀ v ∈ p.2.runBinds, v ∈ B') ∧ ((greedy f B P).map Step.goalIx).Perm (P.map Prod.fst)) ∧
    (∀ (B : List Var) (gs : List Goal), stuckLevel f B gs = none → 2 * Goal.countL gs + 1 ≤ f → SchedL gs →
      checkLevel gs B (greedyLevel f B gs) = true ∧
        ∃ B', checkSteps gs B (greedyLevel f B gs) = some B' ∧ ∀ g ∈ gs, ∀ v ∈ g.runBinds, v ∈ B')
  | 0 => by
    refine ⟨fun gs B P _ hc _ _ _ => ?_, fun B gs _ hc _ => by omega⟩
    have hP : P = [] := by
      cases P with
      | nil => rfl
      | cons p P =>
        simp only [List.map_cons, Goal.countL] at hc
        have := count_pos p.2; omega
    subst hP
    refine ⟨B, by simp [greedy, checkSteps.eq_def], fun v hv => hv, by simp, by simp [greedy]⟩
  | f + 1 => by
    obtain ⟨G, L⟩ := greedy_ok f
    refine ⟨fun gs B P hst hc hs hn hg => ?_, fun B gs hst hc hs => ?_⟩
    · rw [stuckGoals.eq_def] at hst
      simp only at hst
      rw [greedy.eq_def]
      simp only
      cases hf : P.find? (fun x => match x with | (_, g) => eligible B g) with
      | none =>
        rw [hf] at hst
        simp only at hst ⊢
        cases P with
        | nil => exact ⟨B, by simp [checkSteps.eq_def], fun v hv => hv, by simp, by simp⟩
        | cons p P =>
          exfalso
          obtain ⟨j, g⟩ := p
          simp only [List.head?_cons, Option.bind_some] at hst
          have hel : eligible B g = false := by
            have := List.find?_eq_none.1 hf (j, g) List.mem_cons_self
            simpa using this
          exact waitsFor_ne_nil (hs _ List.mem_cons_self) hel (List.head?_eq_none_iff.1 hst)
      | some p =>
        obtain ⟨i, g⟩ := p
        rw [hf] at hst
        simp only at hst ⊢
        have hmem : (i, g) ∈ P := List.mem_of_find?_eq_some hf
        have hel : eligible B g = true := by simpa using List.find?_some hf
        have hgi : gs[i]? = some g := hg _ hmem
        have hcnt := countL_filter P hmem hn
        have hperm := filter_fst_perm (List.mem_map_of_mem (f := Prod.fst) hmem) hn
        have hn' : ((P.filter fun x => x.1 != i).map Prod.fst).Nodup := by
          have := hn.filter (fun x => x != i); rw [List.filter_map] at this; exact this
        have hg' : ∀ p ∈ P.filter (fun x => x.1 != i), gs[p.1]? = some p.2 :=
          fun p hp => hg p (List.mem_filter.1 hp).1
        have hs' : ∀ p ∈ P.filter (fun x => x.1 != i), Sched p.2 := fun p hp => hs p (List.mem_filter.1 hp).1
        have hsplit : ∀ p ∈ P, p = (i, g) ∨ p ∈ P.filter (fun x => x.1 != i) := by
          intro p hp
          by_cases hpi : p.1 = i
          · left
            have := hg p hp
            rw [hpi, hgi] at this
            exact Prod.ext hpi (Option.some.inj this).symm
          · right; exact List.mem_filter.2 ⟨hp, by simpa using hpi⟩
        have hsg := hs _ hmem
        cases g with
        | match_ m =>
          obtain ⟨B'', h1, h2, h3, h4⟩ := G gs (B ++ (Goal.match_ m).runBinds) _ hst
            (by simp only [Goal.count] at hcnt; omega) hs' hn' hg'
          refine ⟨B'', ?_, fun v hv => h2 v (List.mem_append_left _ hv), ?_, ?_⟩
          · rw [checkSteps.eq_def]
            simp only [Step.goalIx, hgi, hel, Bool.not_true, Bool.false_eq_true, ite_false, decide_true,
              accessOk_canonical B m hel, Bool.and_self, ite_true]
            exact h1
          · intro p hp v hv
            rcases hsplit p hp with rfl | hp'
            · exact h2 v (List.mem_append_right _ hv)
            · exact h3 p hp' v hv
          · simp only [List.map_cons, Step.goalIx]
            exact (h4.cons i).trans hperm.symm
        | cmp op x y =>
          obtain ⟨B'', h1, h2, h3, h4⟩ := G gs (B ++ (Goal.cmp op x y).runBinds) _ hst
            (by simp only [Goal.count] at hcnt; omega) hs' hn' hg'
          refine ⟨B'', ?_, fun v hv => h2 v (List.mem_append_left _ hv), ?_, ?_⟩
          · rw [checkSteps.eq_def]
            simp only [Step.goalIx, hgi, hel, Bool.not_true, Bool.false_eq_true, ite_false, decide_true,
              Bool.and_self, ite_true]
            exact h1
          · intro p hp v hv
            rcases hsplit p hp with rfl | hp'
            · exact h2 v (List.mem_append_right _ hv)
            · exact h3 p hp' v hv
          · simp only [List.map_cons, Step.goalIx]
            exact (h4.cons i).trans hperm.symm
        | not ls body =>
          simp only at hst ⊢
          simp only [Sched] at hsg
          cases hb : stuckLevel f B body with
          | some _ => rw [hb] at hst; simp at hst
          | none =>
            rw [hb] at hst
            simp only [Option.orElse_none] at hst
            simp only [Goal.count] at hcnt
            obtain ⟨hl1, -⟩ := L B body hb (by omega) hsg
            obtain ⟨B'', h1, h2, h3, h4⟩ := G gs B _ hst (by omega) hs' hn' hg'
            refine ⟨B'', ?_, h2, ?_, ?_⟩
            · rw [checkSteps.eq_def]
              simp only [Step.goalIx, hgi, hel, Bool.not_true, Bool.false_eq_true, ite_false, decide_true,
                hl1, Bool.and_self, ite_true]
              exact h1
            · intro p hp v hv
              rcases hsplit p hp with rfl | hp'
              · simp [Goal.runBinds] at hv
              · exact h3 p hp' v hv
            · simp only [List.map_cons, Step.goalIx]
              exact (h4.cons i).trans hperm.symm
        | «scoped» _ _ => simp [Sched] at hsg
        | call p as r =>
          obtain ⟨B'', h1, h2, h3, h4⟩ := G gs (B ++ (Goal.call p as r).runBinds) _ hst
            (by simp only [Goal.count] at hcnt; omega) hs' hn' hg'
          refine ⟨B'', ?_, fun v hv => h2 v (List.mem_append_left _ hv), ?_, ?_⟩
          · rw [checkSteps.eq_def]
            simp only [Step.goalIx, hgi, hel, Bool.not_true, Bool.false_eq_true, ite_false, decide_true,
              Bool.and_self, ite_true]
            exact h1
          · intro p hp v hv
            rcases hsplit p hp with rfl | hp'
            · exact h2 v (List.mem_append_right _ hv)
            · exact h3 p hp' v hv
          · simp only [List.map_cons, Step.goalIx]
            exact (h4.cons i).trans hperm.symm
    · rw [stuckLevel.eq_def] at hst
      simp only at hst
      rw [greedyLevel.eq_def]
      simp only
      obtain ⟨B', h1, -, h3, h4⟩ := G gs B (indexed gs) hst (by rw [indexed_snd]; omega)
        (fun p hp => SchedL_mem hs (by rw [← indexed_snd gs]; exact List.mem_map_of_mem hp))
        (by rw [indexed_fst]; exact List.nodup_range) (fun p hp => indexed_get hp)
      rw [indexed_fst] at h4
      refine ⟨checkLevel_iff.2 ⟨by rw [h4.length_eq]; simp, h4.nodup_iff.2 List.nodup_range, B', h1⟩, B', h1, ?_⟩
      intro g hg v hv
      rw [← indexed_snd gs] at hg
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      exact h3 p hp v hv

mutual
theorem binds_flatten : ∀ (g : Goal) (r : ScopeRef) {v : Var}, v ∈ Goal.binds g →
    ∃ g' ∈ Goal.flatten r g, v ∈ g'.runBinds
  | .match_ m, r, v, h => ⟨_, List.mem_singleton_self _, by simpa [Goal.binds, Goal.runBinds] using h⟩
  | .scoped s b, r, v, h => by
    simp only [Goal.binds] at h
    exact bindsL_flattenL b (.slot s) h
  | .cmp _ _ _, _, _, h => by simp [Goal.binds] at h
  | .not _ _, _, _, h => by simp [Goal.binds] at h
  | .call p as sc, r, v, h => ⟨_, List.mem_singleton_self _, by simpa [Goal.binds, Goal.runBinds] using h⟩
theorem bindsL_flattenL : ∀ (gs : List Goal) (r : ScopeRef) {v : Var}, v ∈ Goal.bindsL gs →
    ∃ g' ∈ Goal.flattenL r gs, v ∈ g'.runBinds
  | [], _, _, h => by simp [Goal.bindsL] at h
  | g :: gs, r, v, h => by
    simp only [Goal.bindsL, List.mem_append] at h
    simp only [Goal.flattenL, List.mem_append]
    rcases h with h | h
    · obtain ⟨g', h1, h2⟩ := binds_flatten g r h; exact ⟨g', .inl h1, h2⟩
    · obtain ⟨g', h1, h2⟩ := bindsL_flattenL gs r h; exact ⟨g', .inr h1, h2⟩
end

mutual
theorem eqs_flatten : ∀ (g : Goal) (r : ScopeRef) {a b : Slot}, (a, b) ∈ Goal.eqs g →
    Goal.cmp .eq a b ∈ Goal.flatten r g
  | .cmp op x y, r, a, b, h => by
    cases op <;> simp [Goal.eqs] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Goal.flatten]
  | .scoped s c, r, a, b, h => by
    simp only [Goal.eqs] at h
    exact eqsL_flattenL c (.slot s) h
  | .match_ _, _, _, _, h => by simp [Goal.eqs] at h
  | .not _ _, _, _, _, h => by simp [Goal.eqs] at h
  | .call _ _ _, _, _, _, h => by simp [Goal.eqs] at h
theorem eqsL_flattenL : ∀ (gs : List Goal) (r : ScopeRef) {a b : Slot}, (a, b) ∈ Goal.eqsL gs →
    Goal.cmp .eq a b ∈ Goal.flattenL r gs
  | [], _, _, _, h => by simp [Goal.eqsL] at h
  | g :: gs, r, a, b, h => by
    simp only [Goal.eqsL, List.mem_append] at h
    simp only [Goal.flattenL, List.mem_append]
    rcases h with h | h
    · exact .inl (eqs_flatten g r h)
    · exact .inr (eqsL_flattenL gs r h)
end

theorem bound_runBinds {gs : List Goal} {v : Var} (h : Bound [] gs v) :
    ∃ g ∈ Goal.flattenL .all gs, v ∈ g.runBinds := by
  cases h with
  | outer h => simp at h
  | match_ h => exact bindsL_flattenL gs .all h
  | eqL h _ _ => exact ⟨_, eqsL_flattenL gs .all h, by simp [Goal.runBinds, Slot.vars]⟩
  | eqR h _ _ => exact ⟨_, eqsL_flattenL gs .all h, by simp [Goal.runBinds, Slot.vars]⟩

/-- The canonical plan of a safe query is valid, a Call or not. -/
theorem safe_has_plan {q : Query} : Annotated q → Safe q → planOk q (canonicalPlan q) = true := by
  intro _ hs
  obtain ⟨hans, hsafe, hst⟩ := hs
  have hsch : SchedL (Query.flatten q).body := by
    simp only [SafeConj] at hsafe
    exact schedL_flattenL q.body .all (SafeEach_anyOk q.body hsafe)
  obtain ⟨hl, B', h1, h2⟩ := (greedy_ok _).2 [] _ hst (by unfold fuel; omega) hsch
  simp only [planOk, canonicalPlan, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨hl, ?_⟩
  rw [h1]
  simp only [List.all_eq_true, List.contains_iff_mem]
  intro v hv
  obtain ⟨g, hg, hv'⟩ := bound_runBinds (hans v hv)
  exact h2 g hg v hv'


/-- `scan_pushed_iff` with the scope variable bound before the step, as
`eligible` guarantees; without it the statement is false (see the report on
`scan_pushed_iff`). -/
theorem scan_pushed_iff_of_scope {V : List Element} {s : Option Scope} {σ : Subst} {m : Match}
    {pushed : List SlotName} {B : List Var} {e : Element} :
    accessOk B m (.scan pushed) = true → (∀ v ∈ B, σ v ≠ none) → (∀ v ∈ m.scope.vars, σ v ≠ none) →
    ((e ∈ candidates V σ s m (.scan pushed) ∧ ∃ σ', bindMatch σ m e = some σ' ∧ matchesEl V s σ' m e = true) ↔
     (e ∈ V ∧ ∃ σ', bindMatch σ m e = some σ' ∧ matchesEl V s σ' m e = true)) := by
  intro hacc hB hs
  constructor
  · rintro ⟨hc, h⟩; exact ⟨mem_candidates hc, h⟩
  · rintro ⟨hV, σ', hb, hm⟩
    exact ⟨scan_complete hacc hB hs (bindMatch_ext hb) hm hV, σ', hb, hm⟩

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

-- A checked scan has its scope variables bound (`accessOk`), so the pushed
-- pattern resolves the scope as the Match does.
theorem scan_pushed_iff {m : Match} {pushed : List SlotName} {B : List Var} {e : Element} :
    accessOk B m (.scan pushed) = true → (∀ v ∈ B, σ v ≠ none) →
    ((e ∈ candidates V σ s m (.scan pushed) ∧ ∃ σ', bindMatch σ m e = some σ' ∧ matchesEl V s σ' m e = true) ↔
     (e ∈ V ∧ ∃ σ', bindMatch σ m e = some σ' ∧ matchesEl V s σ' m e = true)) := by
  intro hacc hB
  have hs : ∀ v ∈ m.scope.vars, σ v ≠ none := by
    have h := hacc
    simp only [accessOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    exact fun v hv => hB v (h.1 v hv)
  exact scan_pushed_iff_of_scope hacc hB hs

-- @tg: verifies:: [[openspec:query#Safe queries have plans]] {level: proof}

-- @tg: verifies:: [[openspec:query#Lean query semantics]] {level: proof}
theorem run_iff_isAnswer : Annotated q → Goal.unscopedL q.body = true → planOk q p = true →
    (τ ∈ run g a sc p ↔ IsAnswer g a sc q τ) :=
  run_iff_isAnswer'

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
-- @tg: verifies:: [[openspec:query#Lean query semantics#Reference agrees with the Prop]] {level: proof}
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

theorem evalWith_noFacts : evalWith noFacts g a sc q = eval g a sc q := rfl

theorem mem_evalWith_iff {F : Facts} : Annotated q → Goal.unscopedL q.body = true → Safe q →
    (τ ∈ evalWith F g a sc q ↔ IsAnswerI (factsI F) g a sc q τ) := by
  intro ha hu hs
  rw [evalWith, mem_normalizeAnswers]
  exact runWith_iff_isAnswerI ha hu (safe_has_plan ha hs)

-- @tg: verifies:: [[openspec:query#Plans preserve answers]] {level: proof}
/-- A valid plan has the answers of the canonical plan when the Calls read finite
facts: `plan_preserves_answers` is the case of no facts. -/
theorem plan_preserves_answers_calls {F : Facts} : Annotated q → Goal.unscopedL q.body = true → Safe q →
    planOk q p = true → (τ ∈ runWith F g a sc p ↔ τ ∈ evalWith F g a sc q) := by
  intro ha hu hs hp
  rw [runWith_iff_isAnswerI ha hu hp, mem_evalWith_iff ha hu hs]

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
  simp only [eval, run, runWith, hv]

-- @tg: verifies:: [[openspec:query#Query arguments]] {level: proof}
theorem eval_instantiate {ρ : Answer} {q' : Query} : Annotated q → Query.instantiate ρ q = .ok q' →
    (ρ.map Prod.fst).Nodup →
    ((IsAnswer g a sc q τ ∧ ∀ x ∈ ρ, x ∈ τ) ↔
      ∃ τ', IsAnswer g a sc q' τ' ∧ τ = (τ' ++ ρ).mergeSort (fun u v => u.1 ≤ v.1)) :=
  eval_instantiate'

end Laws

end Metastrudel.Eval
