import Metastrudel.Check.Frame
import Metastrudel.CompactionLemmas

/-!
# The ElpiChecker's violations

Task 1.2 of `add-certified-checking` (design D2, [[tg.md/adr/0060-commit-mode-fails-closed]]).
The FastChecker hands over the External obligations of a commit; the ElpiChecker judges the
commit-mode ones with a `Judge` and reports one violation per obligation that does not hold.
The obligations are a set: `elpiViolations` takes a list only for computation, and its result
does not depend on the order or the repetitions of the list. The sum of the budgets of the
commit-mode obligations is capped at `maxCommitSteps` for the whole commit; over the cap every
commit-mode obligation is reported `external-budget` without being judged.

The proofs hold for every `Judge`. The Rust ElpiChecker mirrors this function.
-/
namespace Metastrudel.Check

open Metastrudel Metastrudel.Typing

/-- The fuel of an Obligation. -/
def budgetOf (o : Obligation) : Nat :=
  match o.mode with
  | .commit n => n
  | .offline n => n

def isCommit (o : Obligation) : Bool :=
  match o.mode with
  | .commit _ => true
  | .offline _ => false

/-- The aggregate cap per commit (ADR 0088). -/
def maxCommitSteps : Nat := 50000000

/-- A list without repeats, with the same members. -/
def dedupL {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedupL l else a :: dedupL l

theorem mem_dedupL {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ dedupL l ↔ x ∈ l
  | [], x => by simp [dedupL]
  | a :: l, x => by
    unfold dedupL
    by_cases h : a ∈ l
    · rw [if_pos h, mem_dedupL l x]
      constructor
      · exact List.mem_cons_of_mem _
      · intro hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact hx
    · rw [if_neg h]
      simp [mem_dedupL l x]

theorem nodup_dedupL {α : Type} [DecidableEq α] : ∀ (l : List α), (dedupL l).Nodup
  | [] => by simp [dedupL]
  | a :: l => by
    unfold dedupL
    by_cases h : a ∈ l
    · rw [if_pos h]; exact nodup_dedupL l
    · rw [if_neg h]
      exact List.nodup_cons.2 ⟨fun hm => h ((mem_dedupL l a).1 hm), nodup_dedupL l⟩

/-- The commit-mode obligations, as a set. -/
def commitObs (os : List Obligation) : List Obligation := (dedupL os).filter isCommit

/-- The sum of the budgets over the duplicate-free set of commit-mode obligations. -/
def commitSum (os : List Obligation) : Nat := ((commitObs os).map budgetOf).sum

-- @tg: implements:: [[openspec:certified-checking#Checking violation granularity]]
/-- One violation of an obligation: its carrier, then its refined type and checking predicate
sorted by id, and its Context. -/
def obViolation (r : CheckerRuleId) (o : Obligation) : Violation :=
  ⟨.checker "elpi", .checker r, o.carrier :: sortIds [o.refined, o.pred], some o.ctx⟩

def outcomeRule : Outcome → Option CheckerRuleId
  | .holds => none
  | .fails => some .externalFails
  | .budget => some .externalBudget
  | .error => some .externalError

/-- The violations before normalising. -/
def elpiRaw (J : FJudge) (g : Graph) (os : List Obligation) : List Violation :=
  if commitSum os > maxCommitSteps then (commitObs os).map (obViolation .externalBudget)
  else (commitObs os).filterMap fun o => (outcomeRule (judgeOn J g o)).map (obViolation · o)

-- @tg: implements:: [[openspec:certified-checking#Aggregate commit budget]]
-- @tg: implements:: [[openspec:certified-checking#Commit-mode judgment]]
def elpiViolations (J : FJudge) (g : Graph) (os : List Obligation) : List Violation :=
  sortViolations (elpiRaw J g os)

/-! ## Violations of one source -/

/-- Two violations of one source with the same key are equal. -/
theorem key_inj_src {a b : Violation} (hs : a.source = b.source) (h : a.key = b.key) : a = b := by
  obtain ⟨sa, ra, ea, ca⟩ := a
  obtain ⟨sb, rb, eb, cb⟩ := b
  simp only at hs
  subst hs
  simp only [Violation.key, List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
    List.cons_append, List.cons.injEq] at h
  obtain ⟨hr, h⟩ := h
  have hr' : ra = rb := CL.RuleRef.index_inj (by omega)
  subst hr'
  cases ca with
  | none =>
    cases cb with
    | none =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      rw [CL.map_raw_inj _ _ h]
    | some y => simp at h
  | some x =>
    cases cb with
    | none => simp at h
    | some y =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hxy, h⟩ := h
      have hxy' : x = y := by
        cases x; cases y; simp only [Id.mk.injEq] at *; omega
      subst hxy'
      rw [CL.map_raw_inj _ _ h]

/-- A list of violations of one source, sorted by key, is strictly ordered once adjacent repeats
are removed. -/
theorem dedupAdj_sorted_src : ∀ (l : List Violation),
    l.Pairwise (fun a b => decide (a.key ≤ b.key) = true) →
    (∀ a ∈ l, ∀ b ∈ l, a.source = b.source) → (dedupAdj l).Pairwise CL.VLt
  | [], _, _ => by simp [dedupAdj]
  | [a], _, _ => by simp [dedupAdj]
  | a :: b :: rest, hp, hk => by
    have ih := dedupAdj_sorted_src (b :: rest) (List.pairwise_cons.1 hp).2
      (fun x hx y hy => hk x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    simp only [dedupAdj]
    split
    · exact ih
    · rename_i hab
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih⟩
      have hx' := CL.mem_dedupAdj_iff' _ _ |>.1 hx
      have hax : a.key ≤ x.key := by simpa using (List.pairwise_cons.1 hp).1 x hx'
      refine ⟨hax, fun hxa => ?_⟩
      subst hxa
      rcases List.mem_cons.1 hx' with rfl | hr
      · exact hab rfl
      · have hbx : b.key ≤ a.key := by simpa using (List.pairwise_cons.1 (List.pairwise_cons.1 hp).2).1 a hr
        have hab' : a.key ≤ b.key := by simpa using (List.pairwise_cons.1 hp).1 b (by simp)
        exact hab (key_inj_src (hk a (by simp) b (by simp)) (List.le_antisymm hab' hbx))

theorem sortViolations_sorted_src (L : List Violation)
    (hk : ∀ a ∈ L, ∀ b ∈ L, a.source = b.source) : (sortViolations L).Pairwise CL.VLt := by
  unfold sortViolations
  apply dedupAdj_sorted_src
  · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact List.le_trans h1 h2)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _) L
  · intro a ha b hb
    exact hk a ((List.mergeSort_perm L _).mem_iff.1 ha) b ((List.mergeSort_perm L _).mem_iff.1 hb)

theorem VLt_irrefl (a : Violation) : ¬ CL.VLt a a := fun h => h.2 rfl

/-- Normalising two lists with the same members of one source gives one list. -/
theorem sortViolations_ext {l l' : List Violation}
    (hk : ∀ a ∈ l ++ l', ∀ b ∈ l ++ l', a.source = b.source) (h : ∀ x, x ∈ l ↔ x ∈ l') :
    sortViolations l = sortViolations l' := by
  have hl : ∀ a ∈ l, ∀ b ∈ l, a.source = b.source :=
    fun a ha b hb => hk a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
  have hl' : ∀ a ∈ l', ∀ b ∈ l', a.source = b.source :=
    fun a ha b hb => hk a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)
  have s1 := sortViolations_sorted_src l hl
  have s2 := sortViolations_sorted_src l' hl'
  have n1 : (sortViolations l).Nodup := List.nodup_iff_pairwise_ne.mpr (s1.imp fun h => h.2)
  have n2 : (sortViolations l').Nodup := List.nodup_iff_pairwise_ne.mpr (s2.imp fun h => h.2)
  have hp : (sortViolations l).Perm (sortViolations l') := by
    rw [List.perm_ext_iff_of_nodup n1 n2]
    intro x
    rw [CL.mem_sortViolations_iff, CL.mem_sortViolations_iff]
    exact h x
  refine List.Perm.eq_of_pairwise ?_ s1 s2 hp
  intro a b ha hb hab hba
  exact key_inj_src (hk a (List.mem_append_left _ ((CL.mem_sortViolations_iff).1 ha)) b
    (List.mem_append_right _ ((CL.mem_sortViolations_iff).1 hb))) (List.le_antisymm hab.1 hba.1)

/-! ## The four laws of `elpiViolations` -/

theorem mem_commitObs {os : List Obligation} {o : Obligation} :
    o ∈ commitObs os ↔ o ∈ os ∧ isCommit o = true := by
  simp [commitObs, List.mem_filter, mem_dedupL]

theorem nodup_commitObs (os : List Obligation) : (commitObs os).Nodup :=
  (nodup_dedupL os).filter _

/-- The commit-mode set, and so its budget sum, depends on the members only. -/
theorem commitSum_congr {os os' : List Obligation} (h : ∀ o, o ∈ os ↔ o ∈ os') :
    commitSum os = commitSum os' := by
  unfold commitSum
  have hp : (commitObs os).Perm (commitObs os') := by
    rw [List.perm_ext_iff_of_nodup (nodup_commitObs _) (nodup_commitObs _)]
    intro o
    rw [mem_commitObs, mem_commitObs, h o]
  exact (hp.map budgetOf).sum_nat

/-- Every raw violation has source `checker("elpi")`. -/
theorem elpiRaw_source (J : FJudge) (g : Graph) (os : List Obligation) :
    ∀ v ∈ elpiRaw J g os, v.source = .checker "elpi" := by
  intro v h
  unfold elpiRaw at h
  split at h
  · obtain ⟨o, _, rfl⟩ := List.mem_map.1 h
    rfl
  · obtain ⟨o, _, hv⟩ := List.mem_filterMap.1 h
    obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.1 hv
    rfl

theorem sortViolations_eq_nil' (L : List Violation) : sortViolations L = [] ↔ L = [] := by
  constructor
  · intro h
    apply List.eq_nil_iff_forall_not_mem.2
    intro v hv
    have := CL.mem_sortViolations_iff.2 hv
    rw [h] at this
    cases this
  · intro h
    apply List.eq_nil_iff_forall_not_mem.2
    intro v hv
    rw [CL.mem_sortViolations_iff, h] at hv
    cases hv

-- @tg: verifies:: [[openspec:certified-checking#External obligations]] {level: proof}
-- @tg: verifies:: [[openspec:certified-checking#Fuel is counted per obligation]] {level: proof}
/-- The result is a function of the set of obligations: order and repetition do not matter. -/
theorem elpiViolations_perm {J : FJudge} {g : Graph} {os os' : List Obligation}
    (h : ∀ o, o ∈ os ↔ o ∈ os') : elpiViolations J g os = elpiViolations J g os' := by
  have hs := commitSum_congr h
  have hm : ∀ o, o ∈ commitObs os ↔ o ∈ commitObs os' := fun o => by
    rw [mem_commitObs, mem_commitObs, h o]
  unfold elpiViolations
  apply sortViolations_ext
  · intro a ha b hb
    have key : ∀ x ∈ elpiRaw J g os ++ elpiRaw J g os', x.source = .checker "elpi" := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact elpiRaw_source J g os x hx
      · exact elpiRaw_source J g os' x hx
    rw [key a ha, key b hb]
  · intro x
    unfold elpiRaw
    rw [hs]
    split
    · simp only [List.mem_map, hm]
    · simp only [List.mem_filterMap, hm]

-- @tg: verifies:: [[openspec:certified-checking#Checking violation granularity]] {level: proof}
/-- Violations are sorted by key and without repeats: a normalised set. -/
theorem elpiViolations_sorted_nodup (J : FJudge) (g : Graph) (os : List Obligation) :
    (elpiViolations J g os).Pairwise CL.VLt ∧ (elpiViolations J g os).Nodup := by
  have hs : (elpiViolations J g os).Pairwise CL.VLt :=
    sortViolations_sorted_src _ fun a ha b hb => by
      rw [elpiRaw_source J g os a ha, elpiRaw_source J g os b hb]
  exact ⟨hs, List.nodup_iff_pairwise_ne.mpr (hs.imp fun h => h.2)⟩

-- @tg: verifies:: [[openspec:certified-checking#Commit-mode judgment]] {level: proof}
-- @tg: verifies:: [[openspec:certified-checking#Offline obligations do not block commit]] {level: proof}
/-- No violation exactly when every commit-mode obligation holds within the cap; offline
obligations never make a violation. -/
theorem elpiViolations_nil_iff {J : FJudge} {g : Graph} {os : List Obligation} :
    elpiViolations J g os = [] ↔
      (commitSum os ≤ maxCommitSteps ∧ ∀ o ∈ os, isCommit o = true → judgeOn J g o = .holds) := by
  unfold elpiViolations
  rw [sortViolations_eq_nil']
  unfold elpiRaw
  by_cases hc : commitSum os > maxCommitSteps
  · rw [if_pos hc]
    constructor
    · intro h
      have : commitObs os = [] := List.map_eq_nil_iff.1 h
      have h0 : commitSum os = 0 := by simp [commitSum, this]
      omega
    · intro h; omega
  · rw [if_neg hc]
    constructor
    · intro h
      refine ⟨by omega, fun o ho hco => ?_⟩
      have hm : o ∈ commitObs os := mem_commitObs.2 ⟨ho, hco⟩
      apply Classical.byContradiction
      intro hne
      have hsome : (outcomeRule (judgeOn J g o)).isSome = true := by
        cases hj : judgeOn J g o <;> simp_all [outcomeRule]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
      have hmem : obViolation r o ∈
          (commitObs os).filterMap fun o => (outcomeRule (judgeOn J g o)).map (obViolation · o) :=
        List.mem_filterMap.2 ⟨o, hm, by simp [hr]⟩
      rw [h] at hmem
      cases hmem
    · rintro ⟨_, h⟩
      apply List.eq_nil_iff_forall_not_mem.2
      intro v hv
      obtain ⟨o, hm, hv⟩ := List.mem_filterMap.1 hv
      obtain ⟨hmo, hco⟩ := mem_commitObs.1 hm
      rw [h o hmo hco] at hv
      simp [outcomeRule] at hv

-- @tg: verifies:: [[openspec:certified-checking#Aggregate commit budget]] {level: proof}
/-- Over the cap, every commit-mode obligation is reported `external-budget` and nothing else
is: no obligation is judged. -/
theorem elpiViolations_cap {J : FJudge} {g : Graph} {os : List Obligation}
    (h : commitSum os > maxCommitSteps) :
    (∀ v ∈ elpiViolations J g os, v.rule = .checker .externalBudget) ∧
    (∀ o ∈ os, isCommit o = true → obViolation .externalBudget o ∈ elpiViolations J g os) := by
  unfold elpiViolations elpiRaw
  rw [if_pos h]
  refine ⟨fun v hv => ?_, fun o ho hco => ?_⟩
  · rw [CL.mem_sortViolations_iff] at hv
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 hv
    rfl
  · rw [CL.mem_sortViolations_iff]
    exact List.mem_map.2 ⟨o, mem_commitObs.2 ⟨ho, hco⟩, rfl⟩

/-! ## Examples -/

namespace ElpiExamples

def ob (n : Nat) (m : ExtMode) : Obligation :=
  ⟨⟨900⟩, m, ⟨1⟩, ⟨n⟩, .ref ⟨n⟩, ⟨800⟩⟩

def jFails : FJudge := fun _ _ => .fails
def jHolds : FJudge := fun _ _ => .holds
def jErr : FJudge := fun _ _ => .error
/-- A judge that gives the budget outcome to every obligation, as a judge with no fuel does. -/
def jBudget : FJudge := fun _ o => if budgetOf o == 0 then .budget else .holds

def names (vs : List Violation) : List String := vs.map (·.rule.name)

-- @tg: verifies:: [[openspec:certified-checking#Commit-mode judgment]] {level: unit}
#guard names (elpiViolations jFails [] [ob 5 (.commit 10)]) == ["external-fails"]
#guard names (elpiViolations jErr [] [ob 5 (.commit 10)]) == ["external-error"]
#guard (elpiViolations jHolds [] [ob 5 (.commit 10)]).isEmpty
-- @tg: verifies:: [[openspec:certified-checking#Offline obligations do not block commit]] {level: unit}
#guard (elpiViolations jFails [] [ob 5 (.offline 10)]).isEmpty
-- a judge with no fuel answers `budget`: commit 0 is an `external-budget` violation
#guard names (elpiViolations jBudget [] [ob 5 (.commit 0)]) == ["external-budget"]
-- @tg: verifies:: [[openspec:certified-checking#Fuel is counted per obligation]] {level: unit}
-- the same obligation twice, and in another order, is the same set
#guard elpiViolations jFails [] [ob 5 (.commit 10), ob 6 (.commit 10), ob 5 (.commit 10)] ==
  elpiViolations jFails [] [ob 6 (.commit 10), ob 5 (.commit 10)]
-- @tg: verifies:: [[openspec:certified-checking#Checking violation granularity]] {level: unit}
-- carrier first, then the refined type and the predicate sorted by id; the Context
#guard (elpiViolations jFails [] [ob 5 (.commit 10)]).map (·.elements) == [[⟨5⟩, ⟨800⟩, ⟨900⟩]]
#guard (elpiViolations jFails [] [ob 5 (.commit 10)]).map (·.context) == [some ⟨1⟩]
-- @tg: verifies:: [[openspec:certified-checking#Aggregate commit budget]] {level: unit}
-- over the cap every commit-mode obligation is `external-budget`, even when the judge would hold
#guard names (elpiViolations jHolds [] [ob 5 (.commit maxCommitSteps), ob 6 (.commit 1)]) ==
  ["external-budget", "external-budget"]
#guard (elpiViolations jHolds [] [ob 5 (.commit maxCommitSteps)]).isEmpty
-- offline fuel is not counted against the commit cap
#guard (elpiViolations jHolds [] [ob 5 (.commit 1), ob 6 (.offline maxCommitSteps)]).isEmpty

end ElpiExamples

end Metastrudel.Check
