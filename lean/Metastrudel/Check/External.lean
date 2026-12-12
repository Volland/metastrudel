import Metastrudel.Typing
import Metastrudel.FastCheck
import Metastrudel.CompactionLemmas

/-!
# External predicates: the mode, its shape rule, and the judge interface

Design D1 and D2 of `add-certified-checking` (task 1.1). Everything is total.

An External predicate is a prelude Link `R ─external→ p` (id 34) with exactly one
`chk:mode` Link whose object is the Str `commit N` or `offline N`. M1's `Typing.parseMode`
accepts any decimal after the keyword; `Check.parseMode` is the grammar of design D1: one
ASCII space, no sign, no leading zero, `N` inside the bounds of its kind. `externalShape.check`
is the rule `metastrudel-tx` runs on a commit (the kernel does not interpret `chk:`).

The `chk:mode` link type's id is assigned with the `chk:` table (task 2.2), so the shape rule
takes it as a parameter.
-/
namespace Metastrudel
namespace Check

open Typing

/-- The largest fuel budget of a commit-mode External predicate. -/
def maxCommitFuel : Nat := 10000000

/-- The largest fuel budget of an offline-mode External predicate. -/
def maxOfflineFuel : Nat := 1000000000

/-- `N := [1-9][0-9]*`: decimal digits, no sign, no leading zero (so `N ≥ 1`). -/
def parseFuel? (b : List UInt8) : Option Nat :=
  match b with
  | [] => none
  | c :: _ => if c == 48 then none else parseNat? b

/-- The mode grammar of design D1: `commit N` with `1 ≤ N ≤ 10,000,000`, or `offline N` with
`1 ≤ N ≤ 1,000,000,000`; one ASCII space, case-sensitive keyword, nothing else. -/
def parseMode (v : Value) : Option ExtMode :=
  match v with
  | .str b =>
    if b.take 7 == "commit ".toUTF8.toList then
      (parseFuel? (b.drop 7)).bind fun n => if n ≤ maxCommitFuel then some (.commit n) else none
    else if b.take 8 == "offline ".toUTF8.toList then
      (parseFuel? (b.drop 8)).bind fun n => if n ≤ maxOfflineFuel then some (.offline n) else none
    else none
  | _ => none

/-- The mode the FastChecker records in an Obligation: a missing or unparsable mode (a store
written without `metastrudel-tx`, ADR 0064) is `commit 0`, which the ElpiChecker reports as
`external-budget` without solving. -/
def modeOf (v : Option Value) : ExtMode :=
  (v.bind parseMode).getD (.commit 0)

/-- What a judge answers for one Obligation (design D2). -/
inductive Outcome
  | holds
  | fails
  | budget
  | error
  deriving DecidableEq, Repr, BEq, Hashable

/-- A judge answers from the judging view of an Obligation alone (design D3); `F` is the
type of Frames (task 1.4), so this module does not depend on it. -/
abbrev Judge (F : Type) := F → Obligation → Outcome

/-! ## The shape rule -/

/-- The live `chk:mode` Links on the External Link `l` (`modeTy` is the id of `chk:mode`). -/
def modeLinks (S : List Element) (modeTy : Id) (l : Element) : List Element :=
  S.filter fun m => m.type == modeTy && m.subject? == some l.id

/-- A `chk:mode` Link whose object is a Str that parses as a mode. -/
def modeOk (m : Element) : Bool :=
  match m.object? with
  | some (.val v) => (parseMode v).isSome
  | _ => false

/-- The delta touches `l`: it asserts `l` or one of its `chk:mode` Links, or retracts one. -/
def touches (c : Cand) (modeTy : Id) (l : Element) : Bool :=
  c.N.any (fun m => m.id == l.id || (m.type == modeTy && m.subject? == some l.id)) ||
  c.G.any (fun m => c.C.contains m.id && m.type == modeTy && m.subject? == some l.id)

/-- Every live `external` Link the delta touches. -/
def externalsTouched (c : Cand) (modeTy : Id) : List Element :=
  c.P.filter fun l => l.type == extLinkType && l.link.isSome && touches c modeTy l

/-- Each touched `external` Link has exactly one `chk:mode` Link, and its mode parses. -/
def ExternalShape (c : Cand) (modeTy : Id) : Prop :=
  ∀ l ∈ externalsTouched c modeTy, ∃ m, modeLinks c.P modeTy l = [m] ∧ modeOk m = true

/-- The Bool check `metastrudel-tx` mirrors (`externalShape.check`). -/
def externalShape.check (c : Cand) (modeTy : Id) : Bool :=
  (externalsTouched c modeTy).all fun l =>
    match modeLinks c.P modeTy l with
    | [m] => modeOk m
    | _ => false

-- @tg: verifies:: [[openspec:certified-checking#External predicate mode]] {level: proof}
theorem externalShape_check_iff {c : Cand} {modeTy : Id} :
    externalShape.check c modeTy = true ↔ ExternalShape c modeTy := by
  unfold externalShape.check ExternalShape
  rw [List.all_eq_true]
  refine forall_congr' fun l => imp_congr_right fun _ => ?_
  cases h : modeLinks c.P modeTy l with
  | nil => simp
  | cons m rest =>
    cases rest with
    | nil => simp
    | cons m' rest' => simp

/-! ## Scenarios of "External predicate mode" -/

private def str (s : String) : Value := .str s.toUTF8.toList

#guard parseMode (str "commit 1000") == some (.commit 1000)
#guard parseMode (str "offline 1000000") == some (.offline 1000000)
#guard parseMode (str "commit 10000000") == some (.commit 10000000)
#guard parseMode (str "commit 10000001") == none      -- above the commit maximum
#guard parseMode (str "offline 1000000000") == some (.offline 1000000000)
#guard parseMode (str "offline 1000000001") == none
#guard parseMode (str "offline") == none              -- bare, no limit
#guard parseMode (str "commit 01000") == none         -- leading zero
#guard parseMode (str "commit 0") == none
#guard parseMode (str "Commit 1000") == none          -- case-sensitive
#guard parseMode (str "commit  1000") == none         -- exactly one space
#guard parseMode (str "commit 1000 ") == none         -- no trailing space
#guard parseMode (str "commit +5") == none
#guard parseMode (.int 5) == none

#guard modeOf none == .commit 0                       -- missing
#guard modeOf (some (str "fast")) == .commit 0        -- unparsable
#guard modeOf (some (str "commit 0")) == .commit 0
#guard modeOf (some (str "offline 7")) == .offline 7


/-! ## The ElpiChecker's violations (design D2) -/

/-- The aggregate cap on the budgets of a commit's commit-mode obligations (ADR 0088). -/
def maxCommitSteps : Nat := 50000000

/-- Every violation of the ElpiChecker has this source. -/
def elpiSource : Source := .checker "elpi"

/-- The violation of an Obligation: primary element the carrier, related the refined type and
the checking predicate (sorted), in the obligation's Context. -/
def obViolation (r : TxRuleId) (o : Obligation) : Violation :=
  ⟨elpiSource, .tx r, o.carrier :: sortIds [o.refined, o.pred], some o.ctx⟩

def isCommit (o : Obligation) : Bool :=
  match o.mode with
  | .commit _ => true
  | .offline _ => false

def budgetOf (o : Obligation) : Nat :=
  match o.mode with
  | .commit n => n
  | .offline n => n

/-- The commit-mode obligations of `os` as a set (two derivations of one obligation are one). -/
def commitObs (os : List Obligation) : List Obligation :=
  os.eraseDups.filter isCommit

/-- The summed budget of the commit-mode obligations, each counted once. -/
def commitSum (os : List Obligation) : Nat :=
  ((commitObs os).map budgetOf).sum

/-- The violation, if any, that a judge's answer gives an obligation. -/
def outcomeViolation (o : Obligation) : Outcome → Option Violation
  | .holds => none
  | .fails => some (obViolation .externalFails o)
  | .budget => some (obViolation .externalBudget o)
  | .error => some (obViolation .externalError o)

/-- The violations the ElpiChecker reports for `os` over `g`. `fr g o` is the judging view
(`frame`, task 1.4). Over the cap, no obligation is judged and each is `external-budget`, so the
result does not depend on the order of `os`. -/
def elpiRaw {F : Type} (J : Judge F) (fr : Graph → Obligation → F) (g : Graph)
    (os : List Obligation) : List Violation :=
  if commitSum os > maxCommitSteps then (commitObs os).map (obViolation .externalBudget)
  else (commitObs os).filterMap fun o => outcomeViolation o (J (fr g o) o)

/-- The violation set the ElpiChecker reports: `elpiRaw`, sorted and without duplicates. -/
def elpiViolations {F : Type} (J : Judge F) (fr : Graph → Obligation → F) (g : Graph)
    (os : List Obligation) : List Violation :=
  sortViolations (elpiRaw J fr g os)

/-! ### Sorting violations of one source -/

theorem key_inj_src {a b : Violation} (hs : a.source = b.source) (h : a.key = b.key) : a = b := by
  obtain ⟨sa, ra, ea, ca⟩ := a
  obtain ⟨sb, rb, eb, cb⟩ := b
  simp only at hs
  subst hs
  simp only [Violation.key, List.append_assoc] at h
  have h := List.append_cancel_left h
  simp only [List.singleton_append, List.cons.injEq] at h
  obtain ⟨hr, h⟩ := h
  have hr' : ra = rb := CL.RuleRef.index_inj (by omega)
  subst hr'
  cases ca with
  | none =>
    cases cb with
    | none =>
      have h3 : ea.map (fun i => (i.raw : Int)) = eb.map (fun i => (i.raw : Int)) := by
        simpa using h
      rw [CL.map_raw_inj _ _ h3]
    | some y => simp at h
  | some x =>
    cases cb with
    | none => simp at h
    | some y =>
      have h2 : (x.raw : Int) = (y.raw : Int) ∧
          ea.map (fun i => (i.raw : Int)) = eb.map (fun i => (i.raw : Int)) := by
        simpa using h
      obtain ⟨hxy, h3⟩ := h2
      have hxy' : x.raw = y.raw := by exact_mod_cast hxy
      have : x = y := by cases x; cases y; simp only at hxy'; rw [hxy']
      subst this
      rw [CL.map_raw_inj _ _ h3]

theorem dedupAdj_sorted_src (s : Source) : ∀ (l : List Violation),
    l.Pairwise (fun a b => decide (a.key ≤ b.key) = true) → (∀ a ∈ l, a.source = s) →
    (dedupAdj l).Pairwise CL.VLt
  | [], _, _ => by simp [dedupAdj]
  | [a], _, _ => by simp [dedupAdj]
  | a :: b :: rest, hp, hk => by
    have ih := dedupAdj_sorted_src s (b :: rest) (List.pairwise_cons.1 hp).2
      (fun x hx => hk x (by simp [hx]))
    simp only [dedupAdj]
    split
    · exact ih
    · rename_i hab
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih⟩
      have hx' := mem_dedupAdj _ _ hx
      have hax : a.key ≤ x.key := by simpa using (List.pairwise_cons.1 hp).1 x hx'
      refine ⟨hax, fun hxa => ?_⟩
      subst hxa
      rcases List.mem_cons.1 hx' with rfl | hr
      · exact hab rfl
      · have hbx : b.key ≤ a.key := by
          simpa using (List.pairwise_cons.1 (List.pairwise_cons.1 hp).2).1 a hr
        have hab' : a.key ≤ b.key := by simpa using (List.pairwise_cons.1 hp).1 b (by simp)
        exact hab (key_inj_src (by rw [hk a (by simp), hk b (by simp)]) (List.le_antisymm hab' hbx))

theorem sortViolations_sorted_src {s : Source} (L : List Violation) (hk : ∀ a ∈ L, a.source = s) :
    (sortViolations L).Pairwise CL.VLt := by
  unfold sortViolations
  apply dedupAdj_sorted_src s
  · exact List.pairwise_mergeSort
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact List.le_trans h1 h2)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _) L
  · intro a ha; exact hk a ((List.mergeSort_perm L _).mem_iff.1 ha)

theorem eq_of_VLt_src {s : Source} {l₁ l₂ : List Violation} (hk₁ : ∀ a ∈ l₁, a.source = s)
    (hk₂ : ∀ a ∈ l₂, a.source = s) (h₁ : l₁.Pairwise CL.VLt) (h₂ : l₂.Pairwise CL.VLt)
    (hm : ∀ v, v ∈ l₁ ↔ v ∈ l₂) : l₁ = l₂ := by
  have nd₁ : l₁.Nodup := h₁.imp (fun h => h.2)
  have nd₂ : l₂.Nodup := h₂.imp (fun h => h.2)
  apply List.Perm.eq_of_pairwise (le := CL.VLt) _ h₁ h₂ ((List.perm_ext_iff_of_nodup nd₁ nd₂).2 hm)
  intro a b ha hb hab hba
  exact absurd (key_inj_src (by rw [hk₁ a ha, hk₂ b hb]) (List.le_antisymm hab.1 hba.1)) hab.2

/-- Sorting depends only on the members, for violations of one source. -/
theorem sortViolations_perm_src {s : Source} {L L' : List Violation} (hk : ∀ a ∈ L, a.source = s)
    (hp : L.Perm L') : sortViolations L = sortViolations L' := by
  apply eq_of_VLt_src (s := s)
  · intro a ha; exact hk a (CL.mem_sortViolations_iff.1 ha)
  · intro a ha; exact hk a (hp.mem_iff.2 (CL.mem_sortViolations_iff.1 ha))
  · exact sortViolations_sorted_src L hk
  · exact sortViolations_sorted_src L' (fun a ha => hk a (hp.mem_iff.2 ha))
  · intro v; rw [CL.mem_sortViolations_iff, CL.mem_sortViolations_iff]; exact hp.mem_iff

/-! ### The laws -/

theorem nodup_eraseDups' {α} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have := nodup_eraseDups' (as.filter fun b => !b == a)
    refine List.nodup_cons.2 ⟨?_, this⟩
    intro hm
    simp [List.mem_eraseDups] at hm
termination_by l => l.length
decreasing_by simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) as; omega

theorem commitObs_perm {os os' : List Obligation} (h : os.Perm os') :
    (commitObs os).Perm (commitObs os') := by
  unfold commitObs
  apply List.Perm.filter
  have nd := nodup_eraseDups' os
  have nd' := nodup_eraseDups' os'
  exact (List.perm_ext_iff_of_nodup nd nd').2 fun x => by
    rw [List.mem_eraseDups, List.mem_eraseDups]; exact h.mem_iff

theorem commitSum_perm {os os' : List Obligation} (h : os.Perm os') : commitSum os = commitSum os' :=
  ((commitObs_perm h).map budgetOf).sum_nat

theorem mem_commitObs {os : List Obligation} {o : Obligation} :
    o ∈ commitObs os ↔ o ∈ os ∧ isCommit o = true := by
  unfold commitObs
  rw [List.mem_filter, List.mem_eraseDups]

theorem obViolation_source (r : TxRuleId) (o : Obligation) : (obViolation r o).source = elpiSource :=
  rfl

theorem elpiRaw_source {F : Type} {J : Judge F} {fr : Graph → Obligation → F} {g : Graph}
    {os : List Obligation} : ∀ v ∈ elpiRaw J fr g os, v.source = elpiSource := by
  intro v hv
  unfold elpiRaw at hv
  split at hv
  · obtain ⟨o, -, rfl⟩ := List.mem_map.1 hv
    rfl
  · obtain ⟨o, -, hx⟩ := List.mem_filterMap.1 hv
    cases hj : J (fr g o) o <;> simp [outcomeViolation, hj] at hx <;> subst hx <;> rfl

-- @tg: verifies:: [[openspec:certified-checking#External obligations]] {level: proof}
-- @tg: verifies:: [[openspec:certified-checking#Fuel is counted per obligation]] {level: proof}
theorem elpiViolations_perm {F : Type} {J : Judge F} {fr : Graph → Obligation → F} {g : Graph}
    {os os' : List Obligation} (h : os.Perm os') :
    elpiViolations J fr g os = elpiViolations J fr g os' := by
  have hc := commitObs_perm h
  have hs := commitSum_perm h
  unfold elpiViolations elpiRaw
  rw [← hs]
  split
  · apply sortViolations_perm_src (s := elpiSource)
    · intro a ha
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 ha
      rfl
    · exact hc.map _
  · apply sortViolations_perm_src (s := elpiSource)
    · intro a ha
      obtain ⟨o, -, hx⟩ := List.mem_filterMap.1 ha
      cases hj : J (fr g o) o <;> simp [outcomeViolation, hj] at hx <;> subst hx <;> rfl
    · exact hc.filterMap _

-- @tg: verifies:: [[openspec:certified-checking#Checking violation granularity]] {level: proof}
theorem elpiViolations_sorted_nodup {F : Type} {J : Judge F} {fr : Graph → Obligation → F}
    {g : Graph} {os : List Obligation} :
    (elpiViolations J fr g os).Pairwise CL.VLt ∧ (elpiViolations J fr g os).Nodup :=
  have hp : (elpiViolations J fr g os).Pairwise CL.VLt :=
    sortViolations_sorted_src _ elpiRaw_source
  ⟨hp, hp.imp (fun h => h.2)⟩

-- @tg: verifies:: [[openspec:certified-checking#Commit-mode judgment]] {level: proof}
-- @tg: verifies:: [[openspec:certified-checking#Offline obligations do not block commit]] {level: proof}
theorem elpiViolations_nil_iff {F : Type} {J : Judge F} {fr : Graph → Obligation → F} {g : Graph}
    {os : List Obligation} :
    elpiViolations J fr g os = [] ↔ (commitSum os ≤ maxCommitSteps ∧
      ∀ o ∈ os, isCommit o = true → J (fr g o) o = .holds) := by
  have hnil : ∀ L : List Violation, sortViolations L = [] ↔ L = [] := fun L => by
    constructor
    · intro h; cases L with
      | nil => rfl
      | cons x xs =>
        have : x ∈ sortViolations (x :: xs) := CL.mem_sortViolations_iff.2 (by simp)
        rw [h] at this; cases this
    · intro h; subst h; simp [sortViolations, dedupAdj]
  unfold elpiViolations elpiRaw
  rw [hnil]
  split
  · rename_i hc
    constructor
    · intro h
      exfalso
      have hne : commitObs os ≠ [] := by
        intro he
        have : commitSum os = 0 := by simp [commitSum, he]
        unfold maxCommitSteps at hc; omega
      exact hne (List.map_eq_nil_iff.1 h)
    · intro hh; exact absurd hh.1 (by omega)
  · rename_i hc
    constructor
    · intro h
      refine ⟨by omega, fun o ho hco => ?_⟩
      have hmem : o ∈ commitObs os := mem_commitObs.2 ⟨ho, hco⟩
      by_cases hj0 : J (fr g o) o = .holds
      · exact hj0
      exfalso
      have : (outcomeViolation o (J (fr g o) o)).isSome = true := by
        cases hj : J (fr g o) o <;> simp [outcomeViolation, hj] at hj0 ⊢
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 this
      have := (List.mem_filterMap (f := fun o => outcomeViolation o (J (fr g o) o))).2 ⟨o, hmem, hv⟩
      rw [h] at this; cases this
    · intro hh
      have hall := hh.2
      apply List.eq_nil_iff_forall_not_mem.2
      intro v hv
      obtain ⟨o, ho, hx⟩ := List.mem_filterMap.1 hv
      obtain ⟨hos, hco⟩ := mem_commitObs.1 ho
      rw [hall o hos hco] at hx
      simp [outcomeViolation] at hx

-- @tg: verifies:: [[openspec:certified-checking#Aggregate commit budget]] {level: proof}
theorem elpiViolations_cap {F : Type} {J : Judge F} {fr : Graph → Obligation → F} {g : Graph}
    {os : List Obligation} (h : commitSum os > maxCommitSteps) :
    elpiViolations J fr g os = sortViolations ((commitObs os).map (obViolation .externalBudget)) := by
  unfold elpiViolations elpiRaw
  simp only [h, ite_true]

/-! ### Scenarios of the ElpiChecker's violations -/

private def ob (n : Nat) (m : ExtMode) : Obligation :=
  ⟨⟨n⟩, m, ⟨1000⟩, ⟨2000 + n⟩, .ref ⟨2000 + n⟩, ⟨3000⟩⟩

/-- A model judge: `budget` for `commit 0`, `fails` for the predicate 7, else `holds`. -/
private def modelJudge : Judge Unit := fun _ o =>
  if o.mode == .commit 0 then .budget else if o.pred.raw == 7 then .fails else .holds

private def viol (os : List Obligation) : List (String × List Nat) :=
  (elpiViolations modelJudge (fun _ _ => ()) [] os).map fun v => (v.rule.name, v.elements.map (·.raw))

#guard viol [] == []
-- a commit-mode obligation that holds: no violation; an offline one is not judged at all
#guard viol [ob 1 (.commit 100), ob 7 (.offline 5)] == []
#guard viol [ob 7 (.offline 5)] == []
-- `fails` and, for a model judge's `commit 0`, `budget` (the checking predicate is not run)
#guard viol [ob 7 (.commit 100)] == [("external-fails", [2007, 7, 3000])]
#guard viol [ob 1 (.commit 0)] == [("external-budget", [2001, 1, 3000])]
-- the order of the obligations, and a repeated obligation, change nothing
#guard viol [ob 7 (.commit 100), ob 1 (.commit 0)] == viol [ob 1 (.commit 0), ob 7 (.commit 100)]
#guard viol [ob 7 (.commit 100), ob 7 (.commit 100)] == viol [ob 7 (.commit 100)]
-- over the aggregate cap nothing is judged and every commit-mode obligation is `external-budget`
#guard maxCommitSteps == 50000000
#guard commitSum [ob 1 (.commit 30000000), ob 2 (.commit 30000000)] == 60000000
#guard viol [ob 1 (.commit 30000000), ob 2 (.commit 30000000), ob 7 (.offline 9)] ==
  [("external-budget", [2001, 1, 3000]), ("external-budget", [2002, 2, 3000])]
-- at the cap exactly, the obligations are judged
#guard viol [ob 7 (.commit 50000000)] == [("external-fails", [2007, 7, 3000])]

end Check
end Metastrudel
