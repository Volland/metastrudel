import Metastrudel.Datalog

/-!
# Stratification: soundness and completeness of `stratify`

Task 2.2 of `add-reasoning` (spec requirement Stratification). The breadth-first
closure is sound and, with fuel `|nodes| + 1`, complete; `stratify` accepts exactly
the stratified rule bases. The strata ordering (`stratumOf` of a callee is at most
the caller's, strictly below across a negation) needs the component graph and the
`relax` rounds.
-/
namespace Metastrudel.Datalog

theorem DependsStar.trans {P : List DClause} {p q r : Id} (h : DependsStar P p q) :
    DependsStar P q r → DependsStar P p r := by
  induction h with
  | refl => exact id
  | step hd _ ih => exact fun h2 => .step hd (ih h2)

theorem filter_sublist_filter {α : Type} (p q : α → Bool) (h : ∀ a, p a = true → q a = true) :
    ∀ l : List α, List.Sublist (l.filter p) (l.filter q)
  | [] => List.Sublist.slnil
  | a :: l => by
    have ih := filter_sublist_filter p q h l
    cases hpa : p a <;> cases hqa : q a
    · simpa [List.filter_cons, hpa, hqa] using ih
    · simpa [List.filter_cons, hpa, hqa] using ih.cons a
    · exact absurd (h a hpa) (by simp [hqa])
    · simpa [List.filter_cons, hpa, hqa] using ih.cons₂ a

/-- With fuel above the number of unseen nodes, the breadth-first closure is a closed set
that contains its seed. `frontier` holds the nodes whose successors are not yet read. -/
theorem closure_closed (succ : Id → List Id) (N : List Id) (hN : ∀ x y, y ∈ succ x → y ∈ N) :
    ∀ (fuel : Nat) (seen frontier : List Id),
      (∀ x ∈ frontier, x ∈ seen) →
      (∀ x ∈ seen, x ∉ frontier → ∀ y ∈ succ x, y ∈ seen) →
      (∀ x ∈ seen, x ∈ N) →
      (N.filter fun x => !seen.contains x).length < fuel →
      (∀ x ∈ seen, x ∈ closure succ fuel seen frontier) ∧
      (∀ x ∈ closure succ fuel seen frontier, ∀ y ∈ succ x, y ∈ closure succ fuel seen frontier) := by
  intro fuel
  induction fuel with
  | zero => intro seen frontier _ _ _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ n ih =>
    intro seen frontier hf hcl hNs hm
    unfold closure
    dsimp only
    generalize hnx : List.filter (fun x => !seen.contains x) (List.flatMap succ frontier).eraseDups = next
    have hmem : ∀ y, y ∈ next ↔ (∃ f ∈ frontier, y ∈ succ f) ∧ y ∉ seen := by
      intro y
      rw [← hnx, List.mem_filter, List.mem_eraseDups, List.mem_flatMap]
      simp
    split
    · next hemp =>
      refine ⟨fun x hx => hx, ?_⟩
      intro x hx y hy
      by_cases hxf : x ∈ frontier
      · by_cases hys : y ∈ seen
        · exact hys
        · exfalso
          have : y ∈ next := (hmem y).mpr ⟨⟨x, hxf, hy⟩, hys⟩
          rw [List.isEmpty_iff.mp hemp] at this
          simp at this
      · exact hcl x hx hxf y hy
    · next hne =>
      have hnext : ∀ y ∈ next, y ∈ N := by
        intro y hy
        obtain ⟨⟨f, _, hyf⟩, _⟩ := (hmem y).mp hy
        exact hN f y hyf
      have hlt : (N.filter fun x => !(seen ++ next).contains x).length < n := by
        have hsub : List.Sublist (N.filter fun x => !(seen ++ next).contains x) (N.filter fun x => !seen.contains x) :=
          filter_sublist_filter _ _ (fun a ha => by simp at ha ⊢; exact ha.1) N
        have hle := hsub.length_le
        have hne' : next ≠ [] := fun h => by simp [h] at hne
        obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil next hne'
        have hy0N := hnext y0 hy0
        have hy0s : y0 ∉ seen := ((hmem y0).mp hy0).2
        have hin : y0 ∈ N.filter fun x => !seen.contains x := by simp [hy0N, hy0s]
        have hnotin : y0 ∉ N.filter fun x => !(seen ++ next).contains x := by simp [hy0]
        have hneq : (N.filter fun x => !(seen ++ next).contains x).length ≠
            (N.filter fun x => !seen.contains x).length := by
          intro heq
          have := hsub.eq_of_length heq
          rw [this] at hnotin
          exact hnotin hin
        omega
      obtain ⟨hs, hc⟩ := ih (seen ++ next) next (fun x hx => List.mem_append_right _ hx)
        (by
          intro x hx hxn y hy
          have hxs : x ∈ seen := by
            rcases List.mem_append.mp hx with h | h
            · exact h
            · exact absurd h hxn
          by_cases hxf : x ∈ frontier
          · by_cases hys : y ∈ seen
            · exact List.mem_append_left _ hys
            · exact List.mem_append_right _ ((hmem y).mpr ⟨⟨x, hxf, hy⟩, hys⟩)
          · exact List.mem_append_left _ (hcl x hxs hxf y hy))
        (by
          intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hNs x h
          · exact hnext x h)
        hlt
      exact ⟨fun x hx => hs x (List.mem_append_left _ hx), hc⟩

theorem edge_target_mem_nodes (P : List DClause) {a b : Id} {n : Bool} (h : (a, b, n) ∈ edges P) :
    b ∈ nodes P := by
  unfold nodes sortIds
  rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨(a, b, n), h, rfl⟩)

theorem succs_mem_nodes (P : List DClause) (x y : Id) (h : y ∈ succs (edges P) x) : y ∈ nodes P := by
  unfold succs at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨a, b, n⟩, hm, he⟩ := h
  by_cases hax : a = x
  · simp only [hax, if_true, Option.some.injEq] at he
    subst he
    exact edge_target_mem_nodes P hm
  · simp [hax] at he

/-- With the fuel `stratify` uses, the nodes reachable from `p` form a closed set that holds
every successor of `p`. -/
theorem reachable_closed (P : List DClause) (p : Id) :
    (∀ y ∈ succs (edges P) p, y ∈ reachable (edges P) ((nodes P).length + 1) p) ∧
    ∀ x ∈ reachable (edges P) ((nodes P).length + 1) p, ∀ y ∈ succs (edges P) x,
      y ∈ reachable (edges P) ((nodes P).length + 1) p := by
  unfold reachable
  have key := closure_closed (succs (edges P)) (nodes P) (succs_mem_nodes P) ((nodes P).length + 1)
    (succs (edges P) p).eraseDups (succs (edges P) p).eraseDups (fun x hx => hx)
    (fun x hx hxn => absurd hx hxn)
    (fun x hx => succs_mem_nodes P p x (List.mem_eraseDups.mp hx))
    (Nat.lt_succ_of_le (List.length_filter_le _ _))
  exact ⟨fun y hy => key.1 y (List.mem_eraseDups.mpr hy), key.2⟩

theorem closed_reach (P : List DClause) (R : List Id)
    (hcl : ∀ x ∈ R, ∀ y ∈ succs (edges P) x, y ∈ R) {y a : Id} (hy : y ∈ R)
    (h : DependsStar P y a) : a ∈ R := by
  induction h with
  | refl => exact hy
  | step hd _ ih =>
    obtain ⟨n, hn⟩ := hd
    refine ih (hcl _ hy _ ?_)
    unfold succs
    rw [List.mem_filterMap]
    exact ⟨_, hn, by simp⟩

theorem lookup_map_some {α β : Type} [BEq α] [LawfulBEq α] (N : List α) (f : α → β) (b : α)
    (hb : b ∈ N) : (N.map fun p => (p, f p)).lookup b = some (f b) := by
  induction N with
  | nil => simp at hb
  | cons q rest ih =>
    simp only [List.map_cons, List.lookup]
    by_cases hq : b == q
    · have := eq_of_beq hq; subst this; simp
    · have hne : b ≠ q := fun h => hq (by simp [h])
      simp only [hq]
      exact ih (by simpa [hne] using hb)

/-- A rule base that `stratify` accepts is stratified. -/
theorem stratify_stratified (P : List DClause) (S : List (List (List Id)))
    (h : stratify P = .ok S) : Stratified P := by
  intro a b hneg hdep
  unfold stratify at h
  simp only at h
  split at h
  · cases h
  · next hfind =>
    have hno := List.find?_eq_none.mp hfind (a, b, true) hneg
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, true_and, List.contains_iff_mem,
      not_or] at hno
    obtain ⟨hab, hnc⟩ := hno
    cases hdep with
    | refl => exact hab rfl
    | step hd hrest =>
      rename_i y
      apply hnc
      have hbN := edge_target_mem_nodes P hneg
      rw [lookup_map_some (nodes P) (fun p => reachable (edges P) ((nodes P).length + 1) p) b hbN]
      simp only [Option.getD_some]
      have hcl := reachable_closed P b
      obtain ⟨n, hn⟩ := hd
      have hy : y ∈ reachable (edges P) ((nodes P).length + 1) b := by
        refine hcl.1 y ?_
        unfold succs
        rw [List.mem_filterMap]
        exact ⟨_, hn, by simp⟩
      exact closed_reach P _ hcl.2 hy hrest



theorem succs_dep (P : List DClause) (p x : Id) (h : x ∈ succs (edges P) p) : Dep P p x := by
  unfold succs at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨a, b, n⟩, hm, he⟩ := h
  by_cases hap : a = p
  · simp only [hap, if_true, Option.some.injEq] at he
    subst he; subst hap
    exact ⟨n, hm⟩
  · simp [hap] at he

/-- The breadth-first closure reports only reachable nodes. -/
theorem closure_sound (P : List DClause) (p : Id) :
    ∀ (fuel : Nat) (seen frontier : List Id), (∀ x ∈ seen, DependsStar P p x) →
      (∀ x ∈ frontier, x ∈ seen) → ∀ x ∈ closure (succs (edges P)) fuel seen frontier, DependsStar P p x := by
  intro fuel
  induction fuel with
  | zero => intro seen frontier hs _ x hx; exact hs x (by simpa [closure] using hx)
  | succ n ih =>
    intro seen frontier hs hf x hx
    unfold closure at hx
    dsimp only at hx
    split at hx
    · exact hs x hx
    · refine ih _ _ ?_ ?_ x hx
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y hy
        · have hy' := (List.mem_filter.mp hy).1
          rw [List.mem_eraseDups, List.mem_flatMap] at hy'
          obtain ⟨f, hfm, hyf⟩ := hy'
          exact (hs f (hf f hfm)).trans (.step (succs_dep P f y hyf) (.refl y))
      · intro y hy; exact List.mem_append_right _ hy

theorem reachable_sound (P : List DClause) (fuel : Nat) (p x : Id)
    (h : x ∈ reachable (edges P) fuel p) : DependsStar P p x := by
  unfold reachable at h
  refine closure_sound P p fuel _ _ ?_ (fun y hy => hy) x h
  intro y hy
  rw [List.mem_eraseDups] at hy
  exact .step (succs_dep P p y hy) (.refl y)

theorem lookup_map_mem {α β : Type} [BEq α] [LawfulBEq α] (N : List α) (f : α → β) (b : α) (v : β)
    (h : (N.map fun p => (p, f p)).lookup b = some v) : v = f b := by
  induction N with
  | nil => simp at h
  | cons q rest ih =>
    simp only [List.map_cons, List.lookup] at h
    by_cases hq : b == q
    · have := eq_of_beq hq; subst this; simp [hq] at h; exact h.symm
    · simp [hq] at h; exact ih h

theorem stratify_complete (P : List DClause) : Stratified P → ∃ S, stratify P = .ok S := by
  intro hS
  unfold stratify
  simp only
  split
  · rename_i a b n hfind
    exfalso
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    obtain ⟨hn, hab | hc⟩ := hp
    · subst hn; subst hab
      exact hS a a hmem (.refl a)
    · subst hn
      refine hS a b hmem ?_
      simp only [List.contains_iff_mem] at hc
      cases hl : ((nodes P).map fun p => (p, reachable (edges P) ((nodes P).length + 1) p)).lookup b with
      | none => simp [hl] at hc
      | some v =>
        simp only [hl, Option.getD_some] at hc
        have := lookup_map_mem (nodes P) (fun p => reachable (edges P) ((nodes P).length + 1) p) b v hl
        subst this
        exact reachable_sound P _ b a hc
  · exact ⟨_, rfl⟩


/-! ## Reachability in one step or more -/

/-- `a` is reachable from `p` in one dependency step or more. -/
def Plus (P : List DClause) (p a : Id) : Prop := ∃ y, Dep P p y ∧ DependsStar P y a

theorem plus_of_dep {P : List DClause} {p y : Id} (h : Dep P p y) : Plus P p y := ⟨y, h, .refl y⟩

theorem Plus.trans {P : List DClause} {p a c : Id} (h1 : Plus P p a) (h2 : Plus P a c) : Plus P p c := by
  obtain ⟨y, hy, hya⟩ := h1
  obtain ⟨z, hz, hzc⟩ := h2
  exact ⟨y, hy, hya.trans (.step hz hzc)⟩

theorem Plus.dstar {P : List DClause} {p a : Id} (h : Plus P p a) : DependsStar P p a := by
  obtain ⟨y, hy, hya⟩ := h
  exact .step hy hya

/-- The closure reports only nodes reachable in one step or more. -/
theorem closure_plus (P : List DClause) (p : Id) :
    ∀ (fuel : Nat) (seen frontier : List Id), (∀ x ∈ seen, Plus P p x) →
      (∀ x ∈ frontier, x ∈ seen) → ∀ x ∈ closure (succs (edges P)) fuel seen frontier, Plus P p x := by
  intro fuel
  induction fuel with
  | zero => intro seen frontier hs _ x hx; exact hs x (by simpa [closure] using hx)
  | succ n ih =>
    intro seen frontier hs hf x hx
    unfold closure at hx
    dsimp only at hx
    split at hx
    · exact hs x hx
    · refine ih _ _ ?_ ?_ x hx
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hs y hy
        · have hy' := (List.mem_filter.mp hy).1
          rw [List.mem_eraseDups, List.mem_flatMap] at hy'
          obtain ⟨f, hfm, hyf⟩ := hy'
          exact (hs f (hf f hfm)).trans (plus_of_dep (succs_dep P f y hyf))
      · intro y hy; exact List.mem_append_right _ hy

/-- With the fuel `stratify` uses, `reachable` is exactly one step or more. -/
theorem mem_reachable_iff (P : List DClause) (p x : Id) :
    x ∈ reachable (edges P) ((nodes P).length + 1) p ↔ Plus P p x := by
  constructor
  · intro h
    unfold reachable at h
    refine closure_plus P p _ _ _ ?_ (fun y hy => hy) x h
    intro y hy
    rw [List.mem_eraseDups] at hy
    exact plus_of_dep (succs_dep P p y hy)
  · intro h
    obtain ⟨y, hy, hyx⟩ := h
    have hcl := reachable_closed P p
    have hysucc : y ∈ succs (edges P) p := by
      obtain ⟨n, hn⟩ := hy
      unfold succs
      rw [List.mem_filterMap]
      exact ⟨_, hn, by simp⟩
    exact closed_reach P _ hcl.2 (hcl.1 y hysucc) hyx

/-- The reachability table `stratify` builds. -/
def Rfn (P : List DClause) : Id → List Id := fun p =>
  (((nodes P).map fun p => (p, reachable (edges P) ((nodes P).length + 1) p)).lookup p).getD []

theorem Rfn_mem (P : List DClause) {p : Id} (hp : p ∈ nodes P) (a : Id) :
    a ∈ Rfn P p ↔ Plus P p a := by
  unfold Rfn
  rw [lookup_map_some (nodes P) (fun p => reachable (edges P) ((nodes P).length + 1) p) p hp]
  simpa using mem_reachable_iff P p a

/-! ## The components of `sccs` -/

/-- The test `sccs` uses to put `q` in the component of `p`. -/
def sameB (R : Id → List Id) (p q : Id) : Bool := q == p || ((R p).contains q && (R q).contains p)

/-- The component of `p`. -/
def cls (N : List Id) (R : Id → List Id) (p : Id) : List Id := N.filter (sameB R p)

/-- `sameB` is an equivalence on `N`. -/
structure EquivOn (N : List Id) (f : Id → Id → Bool) : Prop where
  refl : ∀ a ∈ N, f a a = true
  symm : ∀ a ∈ N, ∀ b ∈ N, f a b = true → f b a = true
  trans : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, f a b = true → f b c = true → f a c = true

theorem sameB_iff (P : List DClause) {p q : Id} (hp : p ∈ nodes P) (hq : q ∈ nodes P) :
    sameB (Rfn P) p q = true ↔ (q = p ∨ (Plus P p q ∧ Plus P q p)) := by
  simp only [sameB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.contains_iff_mem]
  rw [Rfn_mem P hp, Rfn_mem P hq]

theorem equivOn_sameB (P : List DClause) : EquivOn (nodes P) (sameB (Rfn P)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha; simp [sameB]
  · intro a ha b hb h
    rcases (sameB_iff P ha hb).mp h with rfl | ⟨h1, h2⟩
    · simp [sameB]
    · exact (sameB_iff P hb ha).mpr (Or.inr ⟨h2, h1⟩)
  · intro a ha b hb c hc hab hbc
    rcases (sameB_iff P ha hb).mp hab with rfl | ⟨h1, h2⟩
    · exact hbc
    · rcases (sameB_iff P hb hc).mp hbc with rfl | ⟨h3, h4⟩
      · exact hab
      · by_cases hca : c = a
        · subst hca; simp [sameB]
        · exact (sameB_iff P ha hc).mpr (Or.inr ⟨h1.trans h3, h4.trans h2⟩)

/-- The invariant of the `sccs` fold. -/
def SccInv (N : List Id) (f : Id → Id → Bool) (acc : List (List Id)) : Prop :=
  (∀ comp ∈ acc, ∃ r ∈ N, comp = N.filter (f r)) ∧
  acc.Pairwise (fun c d => ∀ x ∈ c, x ∉ d)

theorem sccs_fold (N : List Id) (R : Id → List Id) (hE : EquivOn N (sameB R)) :
    ∀ (l : List Id), (∀ x ∈ l, x ∈ N) → ∀ acc : List (List Id), SccInv N (sameB R) acc →
      let C := l.foldl (fun acc p =>
        if acc.any (·.contains p) then acc else acc ++ [N.filter fun q => q == p || ((R p).contains q && (R q).contains p)]) acc
      SccInv N (sameB R) C ∧ (∀ p ∈ l, ∃ comp ∈ C, p ∈ comp) ∧ (∀ c ∈ acc, c ∈ C) := by
  intro l
  induction l with
  | nil => intro _ acc hacc; exact ⟨hacc, by simp, fun c hc => hc⟩
  | cons p rest ih =>
    intro hl acc hacc
    have hpN : p ∈ N := hl p List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ N := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    by_cases hany : acc.any (·.contains p) = true
    · simp only [hany, if_true]
      obtain ⟨hI, hc, hsub⟩ := ih hrest acc hacc
      refine ⟨hI, ?_, hsub⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hany
        exact ⟨c, hsub c hc1, List.contains_iff_mem.mp hc2⟩
      · exact hc q hq
    · simp only [hany, if_false, Bool.false_eq_true]
      have hnew : SccInv N (sameB R) (acc ++ [N.filter fun q => q == p || ((R p).contains q && (R q).contains p)]) := by
        refine ⟨?_, ?_⟩
        · intro comp hcomp
          rcases List.mem_append.mp hcomp with h | h
          · exact hacc.1 comp h
          · exact ⟨p, hpN, by rw [List.mem_singleton.mp h]; rfl⟩
        · rw [List.pairwise_append]
          refine ⟨hacc.2, List.pairwise_singleton _ _, ?_⟩
          intro c hc d hd x hx hxd
          rw [List.mem_singleton] at hd
          subst hd
          obtain ⟨r, hr, rfl⟩ := hacc.1 c hc
          have hxN : x ∈ N := (List.mem_filter.mp hx).1
          have hrx : sameB R r x = true := by simpa using (List.mem_filter.mp hx).2
          have hpx : sameB R p x = true := by
            have := (List.mem_filter.mp hxd).2
            simpa [sameB] using this
          have hxp := hE.symm p hpN x hxN hpx
          have hrp := hE.trans r hr x hxN p hpN hrx hxp
          apply hany
          exact List.any_eq_true.mpr ⟨_, hc, List.contains_iff_mem.mpr
            (List.mem_filter.mpr ⟨hpN, by simpa using hrp⟩)⟩
      obtain ⟨hI, hc, hsub⟩ := ih hrest _ hnew
      refine ⟨hI, ?_, fun c hc' => hsub c (List.mem_append_left _ hc')⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨_, hsub _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
          List.mem_filter.mpr ⟨hpN, by simp⟩⟩
      · exact hc q hq

/-! ## `relax` reaches its fixpoint -/

/-- One round of `relax`. -/
def relaxStep (D : List (List (Nat × Bool))) (w : Bool → Nat) (l : List Nat) : List Nat :=
  D.map fun ds => ds.foldl (fun m x => max m (l.getD x.1 0 + w x.2)) 0

/-- `n` rounds of `f`. -/
def itr {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => itr f n (f x)

theorem itr_succ' {α : Type} (f : α → α) : ∀ (n : Nat) (x : α), itr f (n + 1) x = f (itr f n x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; exact ih (f x)

theorem relax_iter (D : List (List (Nat × Bool))) (w : Bool → Nat) :
    ∀ (t : Nat) (l : List Nat), relax D w t l = itr (relaxStep D w) t l := by
  intro t
  induction t with
  | zero => intro l; rfl
  | succ t ih => intro l; exact ih (relaxStep D w l)

theorem foldl_max_ge (g : Nat × Bool → Nat) (ds : List (Nat × Bool)) (init : Nat) :
    ∀ e ∈ ds, g e ≤ ds.foldl (fun m x => max m (g x)) init := by
  induction ds generalizing init with
  | nil => intro e he; simp at he
  | cons d rest ih =>
    intro e he
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | he
    · have : ∀ (l : List (Nat × Bool)) (m : Nat), m ≤ l.foldl (fun m x => max m (g x)) m := by
        intro l; induction l with
        | nil => intro m; exact Nat.le_refl _
        | cons y ys ihy => intro m; exact Nat.le_trans (Nat.le_max_left _ _) (ihy _)
      exact Nat.le_trans (Nat.le_max_right _ _) (this rest _)
    · exact ih _ e he

theorem foldl_max_congr (g h : Nat × Bool → Nat) (ds : List (Nat × Bool)) (init : Nat)
    (hgh : ∀ e ∈ ds, g e = h e) :
    ds.foldl (fun m x => max m (g x)) init = ds.foldl (fun m x => max m (h x)) init := by
  induction ds generalizing init with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.foldl_cons]
    rw [hgh d List.mem_cons_self]
    exact ih _ (fun e he => hgh e (List.mem_cons_of_mem _ he))

theorem relaxStep_getD (D : List (List (Nat × Bool))) (w : Bool → Nat) (l : List Nat) {k : Nat}
    (hk : k < D.length) :
    (relaxStep D w l).getD k 0 = (D[k]).foldl (fun m x => max m (l.getD x.1 0 + w x.2)) 0 := by
  unfold relaxStep
  simp [List.getD_eq_getElem?_getD, hk]

/-- If the component graph has a rank that drops along every edge and never exceeds `K`, then
`K + 1` rounds from zero reach the fixpoint: every edge `k → j` has `L j + w ≤ L k`. -/
theorem relax_fixpoint (D : List (List (Nat × Bool))) (w : Bool → Nat) (rk : Nat → Nat)
    (hD : ∀ k (hk : k < D.length), ∀ e ∈ D[k], e.1 < D.length)
    (hrk : ∀ k (hk : k < D.length), ∀ e ∈ D[k], rk e.1 < rk k)
    (hbd : ∀ k, k < D.length → rk k ≤ D.length) :
    ∀ k (hk : k < D.length), ∀ e ∈ D[k],
      (relax D w (D.length + 1) (List.replicate D.length 0)).getD e.1 0 + w e.2 ≤
        (relax D w (D.length + 1) (List.replicate D.length 0)).getD k 0 := by
  intro k hk e he
  rw [relax_iter]
  obtain ⟨z, hz⟩ : ∃ z, z = List.replicate D.length 0 := ⟨_, rfl⟩
  rw [← hz]
  have hstable : ∀ t, ∀ k (hk : k < D.length), rk k ≤ t → ∀ s,
      (itr (relaxStep D w) (t + s) z).getD k 0 = (itr (relaxStep D w) (t) z).getD k 0 := by
    intro t
    induction t with
    | zero =>
      intro k hk hr s
      have hnil : D[k] = [] := by
        cases hdk : D[k] with
        | nil => rfl
        | cons e0 _ =>
          exfalso
          have := hrk k hk e0 (by rw [hdk]; exact List.mem_cons_self)
          omega
      cases s with
      | zero => rfl
      | succ s =>
        rw [Nat.zero_add, itr_succ', relaxStep_getD D w _ hk, hnil]
        simp [hz, List.getD_eq_getElem?_getD, itr, List.getElem?_replicate, hk]
    | succ t ih =>
      intro k hk hr s
      have h1 : t + 1 + s = (t + s) + 1 := by omega
      rw [h1, itr_succ', itr_succ',
        relaxStep_getD D w _ hk, relaxStep_getD D w _ hk]
      apply foldl_max_congr
      intro e' he'
      have hlt := hrk k hk e' he'
      have he1 := hD k hk e' he'
      rw [ih e'.1 he1 (by omega) s]
  have hj := hD k hk e he
  have hrj : rk e.1 ≤ D.length := hbd e.1 hj
  have hfix : (itr (relaxStep D w) (D.length + 1) z).getD e.1 0 = (itr (relaxStep D w) (D.length) z).getD e.1 0 := by
    have := hstable D.length e.1 hj hrj 1
    simpa using this
  rw [hfix, itr_succ', relaxStep_getD D w _ hk]
  exact foldl_max_ge (fun x => (itr (relaxStep D w) (D.length) z).getD x.1 0 + w x.2) D[k] 0 e he

/-! ## Facts about the components -/

/-- The facts about `sccs (nodes P) (Rfn P)` that the strata ordering uses. -/
structure SccFacts (P : List DClause) (C : List (List Id)) : Prop where
  cov : ∀ p ∈ nodes P, ∃ comp ∈ C, p ∈ comp
  sub : ∀ comp ∈ C, ∀ x ∈ comp, x ∈ nodes P
  eqv : ∀ comp ∈ C, ∀ a ∈ comp, ∀ b ∈ comp, sameB (Rfn P) a b = true
  clo : ∀ comp ∈ C, ∀ a ∈ comp, ∀ b ∈ nodes P, sameB (Rfn P) a b = true → b ∈ comp
  dis : ∀ (k k' : Nat) (hk : k < C.length) (hk' : k' < C.length) (x : Id), x ∈ C[k] → x ∈ C[k'] → k = k'
  ne : ∀ comp ∈ C, ∃ x, x ∈ comp

theorem sccs_facts (P : List DClause) : SccFacts P (sccs (nodes P) (Rfn P)) := by
  have hE := equivOn_sameB P
  have key : SccInv (nodes P) (sameB (Rfn P)) (sccs (nodes P) (Rfn P)) ∧
      (∀ p ∈ nodes P, ∃ comp ∈ sccs (nodes P) (Rfn P), p ∈ comp) ∧ _ :=
    sccs_fold (nodes P) (Rfn P) hE (nodes P) (fun x hx => hx) [] ⟨by simp, List.Pairwise.nil⟩
  obtain ⟨⟨hcomp, hpw⟩, hcov, _⟩ := key
  refine ⟨hcov, ?_, ?_, ?_, ?_, ?_⟩
  · intro comp hc x hx
    obtain ⟨r, _, rfl⟩ := hcomp comp hc
    exact (List.mem_filter.mp hx).1
  · intro comp hc a ha b hb
    obtain ⟨r, hr, rfl⟩ := hcomp comp hc
    have ha' := List.mem_filter.mp ha
    have hb' := List.mem_filter.mp hb
    have hra : sameB (Rfn P) r a = true := ha'.2
    have hrb : sameB (Rfn P) r b = true := hb'.2
    exact hE.trans a ha'.1 r hr b hb'.1 (hE.symm r hr a ha'.1 hra) hrb
  · intro comp hc a ha b hb hab
    obtain ⟨r, hr, rfl⟩ := hcomp comp hc
    have ha' := List.mem_filter.mp ha
    have hra : sameB (Rfn P) r a = true := ha'.2
    exact List.mem_filter.mpr ⟨hb, hE.trans r hr a ha'.1 b hb hra hab⟩
  · intro k k' hk hk' x hx hx'
    by_cases hkk : k = k'
    · exact hkk
    · exfalso
      rw [List.pairwise_iff_getElem] at hpw
      rcases Nat.lt_or_gt_of_ne hkk with hlt | hgt
      · exact hpw k k' hk hk' hlt x hx hx'
      · exact hpw k' k hk' hk hgt x hx' hx
  · intro comp hc
    obtain ⟨r, hr, rfl⟩ := hcomp comp hc
    exact ⟨r, List.mem_filter.mpr ⟨hr, hE.refl r hr⟩⟩

/-- Reachable in zero steps or more. -/
def Rch (P : List DClause) (x y : Id) : Prop := x = y ∨ Plus P x y

theorem Rch.trans {P : List DClause} {x y z : Id} (h1 : Rch P x y) (h2 : Rch P y z) : Rch P x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (h1.trans h2)

theorem Rch.plus_right {P : List DClause} {x y z : Id} (h1 : Rch P x y) (h2 : Plus P y z) : Plus P x z := by
  rcases h1 with rfl | h1
  · exact h2
  · exact h1.trans h2

theorem Rch.plus_left {P : List DClause} {x y z : Id} (h1 : Plus P x y) (h2 : Rch P y z) : Plus P x z := by
  rcases h2 with rfl | h2
  · exact h1
  · exact h1.trans h2

/-- Two nodes of one component reach each other (or are equal). -/
theorem sameB_rch (P : List DClause) {a b : Id} (ha : a ∈ nodes P) (hb : b ∈ nodes P)
    (h : sameB (Rfn P) a b = true) : Rch P a b ∧ Rch P b a := by
  rcases (sameB_iff P ha hb).mp h with rfl | ⟨h1, h2⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  · exact ⟨Or.inr h1, Or.inr h2⟩

theorem rch_sameB (P : List DClause) {a b : Id} (ha : a ∈ nodes P) (hb : b ∈ nodes P)
    (h1 : Rch P a b) (h2 : Rch P b a) : sameB (Rfn P) a b = true := by
  rw [sameB_iff P ha hb]
  rcases h1 with rfl | h1
  · exact Or.inl rfl
  · rcases h2 with rfl | h2
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2⟩

/-! ## The component graph -/

theorem getD_of_lt {α : Type} (l : List α) (d : α) {k : Nat} (hk : k < l.length) :
    l.getD k d = l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

def compsOf (P : List DClause) : List (List Id) := sccs (nodes P) (Rfn P)

def depsOf (P : List DClause) : List (List (Nat × Bool)) := compDeps (compsOf P) (edges P)

theorem depsOf_length (P : List DClause) : (depsOf P).length = (compsOf P).length := by
  simp [depsOf, compDeps]

/-- The dependencies of component `k`, as `strataOf` lists them. -/
def depsAt (P : List DClause) (k : Nat) : List (Nat × Bool) := (depsOf P).getD k []

theorem mem_depsAt (P : List DClause) {k : Nat} (hk : k < (compsOf P).length) (e : Nat × Bool) :
    e ∈ depsAt P k ↔ ∃ a b n, (a, b, n) ∈ edges P ∧ (compsOf P)[k].contains a = true ∧
      (compsOf P)[k].contains b = false ∧ e = ((compsOf P).findIdx (·.contains b), n) := by
  unfold depsAt depsOf compDeps
  have hk' : k < (depsOf P).length := by rw [depsOf_length]; exact hk
  unfold depsOf compDeps at hk'
  rw [getD_of_lt _ _ hk']
  simp only [List.getElem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b, n⟩, hm, he⟩
    simp only at he
    by_cases hc : ((compsOf P)[k].contains a && !(compsOf P)[k].contains b) = true
    · simp only [hc, if_true, Option.some.injEq] at he
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨a, b, n, hm, hc.1, hc.2, he.symm⟩
    · simp only [hc, if_false] at he
      cases he
  · rintro ⟨a, b, n, hm, ha, hb, rfl⟩
    refine ⟨(a, b, n), hm, ?_⟩
    have hcond : ((compsOf P)[k].contains a && !(compsOf P)[k].contains b) = true := by
      rw [ha, hb]; rfl
    simp only [hcond, if_true]

theorem dep_target_lt (P : List DClause) {k : Nat} (hk : k < (compsOf P).length) {e : Nat × Bool}
    (he : e ∈ depsAt P k) : e.1 < (compsOf P).length := by
  obtain ⟨a, b, n, hm, ha, hb, rfl⟩ := (mem_depsAt P hk e).mp he
  obtain ⟨comp, hc, hbc⟩ := (sccs_facts P).cov b (edge_target_mem_nodes P hm)
  exact List.findIdx_lt_length_of_exists ⟨comp, hc, List.contains_iff_mem.mpr hbc⟩

/-- An edge between two components: its source in `k`, its target in `j ≠ k`. -/
theorem dep_edge (P : List DClause) {k : Nat} (hk : k < (compsOf P).length) {e : Nat × Bool}
    (he : e ∈ depsAt P k) :
    ∃ a b n, (a, b, n) ∈ edges P ∧ a ∈ (compsOf P).getD k [] ∧ b ∈ (compsOf P).getD e.1 [] ∧
      e.1 ≠ k ∧ e.2 = n := by
  obtain ⟨a, b, n, hm, ha, hb, rfl⟩ := (mem_depsAt P hk e).mp he
  have hj := dep_target_lt P hk he
  have hbj : b ∈ (compsOf P).getD ((compsOf P).findIdx (·.contains b)) [] := by
    rw [getD_of_lt _ _ hj]
    have := List.findIdx_getElem (p := (·.contains b)) (xs := compsOf P) (w := hj)
    exact List.contains_iff_mem.mp this
  refine ⟨a, b, n, hm, ?_, hbj, ?_, rfl⟩
  · rw [getD_of_lt _ _ hk]; exact List.contains_iff_mem.mp ha
  · intro heq
    simp only at heq
    rw [heq, getD_of_lt _ _ hk] at hbj
    have : (compsOf P)[k].contains b = true := List.contains_iff_mem.mpr hbj
    rw [hb] at this
    exact absurd this (by simp)

theorem stratify_sound (P : List DClause) (S : List (List (List Id))) :
    stratify P = .ok S → Stratified P ∧
      ∀ p q n, (p, q, n) ∈ edges P → ∃ i j, stratumOf S p = some i ∧ stratumOf S q = some j ∧
        j ≤ i ∧ (n = true → j < i) := fun h => ⟨stratify_stratified P S h, sorry⟩

end Metastrudel.Datalog
