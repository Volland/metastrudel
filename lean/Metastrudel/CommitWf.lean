import Metastrudel.Perm

/-!
# Parts of `commit_preserves_wf`

Preservation lemmas for the parts of `WF` that follow from the kernel rules
alone: the prelude stays present, and `sub_of` stays acyclic. The remaining
parts (every element rule on old and new live elements, disjoint transaction
intervals and key-content agreement) are what `commit_preserves_wf` still needs.
-/
namespace Metastrudel
namespace CommitWf

/-- A successful commit either changes nothing, or every kernel rule holds for
its candidate and the new graph is the candidate's post state. -/
theorem commit_ok_cases {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (h : commit H g d clock = .ok (g', r)) :
    g' = g ∨ (Rules.AllHold (mkCand H g d (txTime g clock)) ∧ g' = (mkCand H g d (txTime g clock)).post) := by
  unfold commit at h
  simp only at h
  split at h
  · simp at h
  · rename_i hall
    split at h
    · simp at h; exact Or.inl h.1.symm
    · simp at h; exact Or.inr ⟨(Rules.all_eq_nil_iff _).1 hall, h.1.symm⟩

theorem prelude_reserved : ∀ p ∈ prelude, p.id.isReserved = true := by decide

/-- The prelude stays present: no reserved id is retracted. -/
theorem prelude_mem {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hw : WF H g) (h : commit H g d clock = .ok (g', r)) : ∀ p ∈ prelude, p ∈ g' := by
  rcases commit_ok_cases h with rfl | ⟨hA, rfl⟩
  · exact hw.1
  · intro p hp
    rw [mkCand_post]
    apply List.mem_append_left
    have hC : p.id ∉ (mkCand H g d (txTime g clock)).C := fun hc => by
      have := hA.2.2.2.2.2.1.1 _ hc
      rw [prelude_reserved p hp] at this; cases this
    refine List.mem_map.2 ⟨p, hw.1 p hp, ?_⟩
    unfold closeAt; simp [hC]

/-- `sub_of` stays acyclic: the `sub-cycle` rule judges exactly the live set after the commit. -/
theorem subOf_acyclic {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hw : WF H g) (h : commit H g d clock = .ok (g', r)) :
    ∀ l ∈ Rules.subOfLinks g'.liveSet,
      PS.descends g'.liveSet (Rules.linkEnds l).2 (Rules.linkEnds l).1 = false := by
  rcases commit_ok_cases h with rfl | ⟨hA, rfl⟩
  · exact hw.2.2.2.1
  · exact hA.2.2.2.2.2.2.2.1

/-! ### Disjoint transaction intervals -/

theorem pairwiseB_iff {α} (f : α → α → Bool) : ∀ l : List α, pairwiseB f l = true ↔ l.Pairwise (fun a b => f a b = true)
  | [] => by simp [pairwiseB]
  | x :: xs => by
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons, pairwiseB_iff f xs]

theorem lastTx_aux : ∀ (g : Graph) (m : Timestamp),
    m ≤ g.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) m ∧
    ∀ e ∈ g, e.tx.start ≤ g.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) m ∧
      e.tx.stop.getD e.tx.start ≤ g.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) m
  | [], m => by simp
  | x :: xs, m => by
    obtain ⟨h1, h2⟩ := lastTx_aux xs (max m (max x.tx.start (x.tx.stop.getD x.tx.start)))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨by omega, ⟨by omega, by omega⟩, h2⟩

/-- Every transaction start and end of a version is at most `lastTx`. -/
theorem le_lastTx {g : Graph} {e : Element} (he : e ∈ g) :
    e.tx.start ≤ g.lastTx ∧ ∀ s, e.tx.stop = some s → s ≤ g.lastTx := by
  obtain ⟨h1, h2⟩ := (lastTx_aux g 0).2 e he
  refine ⟨h1, fun s hs => ?_⟩
  rw [hs] at h2; exact h2

theorem disjointTx_closeAt (C : List Id) (t : Timestamp) {a b : Element} (h : disjointTx a b = true) :
    disjointTx (closeAt C t a) (closeAt C t b) = true := by
  unfold disjointTx at *
  have hid : ∀ e : Element, (closeAt C t e).id = e.id := fun e => by unfold closeAt; split <;> rfl
  have hst : ∀ e : Element, (closeAt C t e).tx.start = e.tx.start := fun e => by unfold closeAt; split <;> rfl
  have hstop : ∀ e : Element, (∀ x, e.tx.stop = some x → (closeAt C t e).tx.stop = some x) ∧
      (e.tx.stop = none → ∃ y, (closeAt C t e).tx.stop = some y ∨ (closeAt C t e).tx.stop = none) := by
    intro e; constructor
    · intro x hx; unfold closeAt; split
      · rename_i hc; simp [Element.live, Interval.isOpen, hx] at hc
      · exact hx
    · intro _; cases (closeAt C t e).tx.stop <;> simp
  rw [hid, hid, hst, hst]
  by_cases hab : a.id = b.id
  · simp only [hab, bne_self_eq_false, Bool.false_or] at h ⊢
    cases ha : a.tx.stop <;> cases hb : b.tx.stop <;> rw [ha, hb] at h <;> simp at h
    · rw [(hstop b).1 _ hb]
      cases (closeAt C t a).tx.stop <;> simp [h]
    · rw [(hstop a).1 _ ha]
      cases (closeAt C t b).tx.stop <;> simp [h]
    · rw [(hstop a).1 _ ha, (hstop b).1 _ hb]; simpa using h
  · simp [hab]

theorem pairwise_id_ne {l : List Element} (h : ∀ x, (l.filter (·.id == x)).length ≤ 1) :
    l.Pairwise (fun a b => a.id ≠ b.id) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    refine List.pairwise_cons.2 ⟨fun b hb hab => ?_, ih fun x => ?_⟩
    · have := h a.id
      have hb' : b ∈ l.filter (·.id == a.id) := List.mem_filter.2 ⟨hb, by simp [hab]⟩
      have := List.length_pos_of_mem hb'
      simp only [List.filter_cons, beq_self_eq_true, ite_true, List.length_cons] at *
      omega
    · have := h x
      simp only [List.filter_cons] at this
      split at this <;> (try simp only [List.length_cons] at this) <;> omega

/-- The asserted elements of a commit that passes `malformed` and `dangling-ref` are all evaluated by the other rules. -/
theorem N_eq_N' {c : Cand} (hM : Rules.Malformed c) (hD : Rules.DanglingRef c) : Rules.N' c = c.N := by
  unfold Rules.N'
  apply List.filter_eq_self.2
  intro e he
  have hm : Rules.malformedEl c.P e = false := by
    have := (Rules.malformed.check_iff c).2 hM
    unfold Rules.malformed.check Rules.malformed at this
    rw [violIf_isEmpty] at this
    simpa using this e he
  simp [hm, hD e he hm]

/-- Versions of one id keep disjoint transaction intervals. -/
theorem disjoint_tx {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hw : WF H g) (h : commit H g d clock = .ok (g', r)) : pairwiseB disjointTx g' = true := by
  rcases commit_ok_cases h with rfl | ⟨hA, rfl⟩
  · exact hw.2.1
  · obtain ⟨-, hM, hD, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDup, -⟩ := hA
    generalize hc : mkCand H g d (txTime g clock) = c at *
    have hN' := N_eq_N' hM hD
    have hpost : c.post = g.map (closeAt c.C c.t) ++ c.N := by rw [← hc]; exact mkCand_post _ _ _ _
    have ht : c.t = txTime g clock := by rw [← hc]; rfl
    have hg : c.g = g := by rw [← hc]; rfl
    have hNtx : ∀ e ∈ c.N, e.tx = ⟨c.t, none⟩ := by rw [← hc]; exact mkCand_N_tx _ _ _ _
    have hlt := txTime_gt g clock
    rw [hpost, pairwiseB_iff, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ((pairwiseB_iff _ g).1 hw.2.1).imp fun h => disjointTx_closeAt _ _ h
    · have hd := pairwise_id_ne (l := c.N) fun x => by
        by_cases hx : x ∈ c.N.map (·.id)
        · rw [← hN']; exact (hDup x ((mem_dedupIds _ _).2 (by rw [hN']; exact hx))).2
        · have : c.N.filter (·.id == x) = [] := by
            rw [List.filter_eq_nil_iff]; intro a ha hax
            exact hx (List.mem_map.2 ⟨a, ha, by simpa using hax⟩)
          rw [this]; simp
      exact hd.imp fun h => by simp [disjointTx, h]
    · intro a ha n hn
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
      have hidc : (closeAt c.C c.t a0).id = a0.id := by unfold closeAt; split <;> rfl
      by_cases hid : a0.id = n.id
      · have hstop : ∃ s, (closeAt c.C c.t a0).tx.stop = some s ∧ s ≤ c.t := by
          unfold closeAt
          by_cases hcl : (a0.live && c.C.contains a0.id) = true
          · simp only [hcl, ite_true]; exact ⟨c.t, rfl, Int.le_refl _⟩
          · simp only [hcl, Bool.false_eq_true, ite_false]
            cases hs : a0.tx.stop with
            | some s => exact ⟨s, rfl, by have := (le_lastTx ha0).2 s hs; omega⟩
            | none =>
              exfalso
              have hlive : a0.live = true := by simp [Element.live, Interval.isOpen, hs]
              have hx := (hDup n.id ((mem_dedupIds _ _).2 (by rw [hN']; exact List.mem_map.2 ⟨n, hn, rfl⟩))).1
                (by rw [hg]; exact List.any_eq_true.2 ⟨a0, ha0, by simp [hlive, hid]⟩)
              apply hcl; simp [hlive, hid, hx]
        obtain ⟨s, hs, hle⟩ := hstop
        simp [disjointTx, hidc, hid, hs, hNtx n hn, hle]
      · simp [disjointTx, hidc, hid]

/-! ### Element rules on the asserted elements -/

/-- Every asserted element satisfies every element rule of `WF` in the post state:
the commit rules judge it there. -/
theorem wfEl_new {H : Bytes → Bytes} {g : Graph} {d : Delta} {t : Timestamp}
    (hA : Rules.AllHold (mkCand H g d t)) :
    ∀ e ∈ (mkCand H g d t).N, wfEl H (mkCand H g d t).post (mkCand H g d t).P e = true := by
  have hH : (mkCand H g d t).H = H := rfl
  generalize mkCand H g d t = c at *
  subst hH
  obtain ⟨-, hM, hD, hIK, hL, hPre, hMS, -, hHome, -, -, -, hCont, -, -, hKH, -, -, -, -⟩ := hA
  have hN' := N_eq_N' hM hD
  intro e he
  have he' : e ∈ Rules.N' c := by rw [hN']; exact he
  have hm : Rules.malformedEl c.P e = false := by
    have := (Rules.malformed.check_iff c).2 hM
    unfold Rules.malformed.check Rules.malformed at this
    rw [violIf_isEmpty] at this
    simpa using this e he
  have hres := (hPre.2 e he').1
  have hsh := hMS e he'
  simp only [wfEl, hm, hD e he hm, hL e he', hHome e he', hCont e he', hres, hIK e he', hKH e he',
    Bool.not_false, List.isEmpty_nil, Bool.true_and, Bool.true_or, Bool.and_true, beq_self_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr hsh

/-- A live version after a commit is a live version before that the commit
does not retract, or an asserted element. -/
theorem mem_post_live {g : Graph} {C : List Id} {t : Timestamp} {N : List Element} {e : Element}
    (he : e ∈ Graph.liveSet (g.map (closeAt C t) ++ N)) : (e ∈ g.liveSet ∧ e.id ∉ C) ∨ e ∈ N := by
  simp only [Graph.liveSet, List.filter_append, List.mem_append, List.mem_filter, List.mem_map] at he
  rcases he with ⟨⟨a, ha, rfl⟩, hl⟩ | ⟨hn, -⟩
  · left
    unfold closeAt at hl ⊢
    by_cases hc : (a.live && C.contains a.id) = true
    · simp only [hc, ite_true] at hl; simp [Element.live, Interval.isOpen] at hl
    · simp only [hc, Bool.false_eq_true, ite_false] at hl ⊢
      refine ⟨List.mem_filter.2 ⟨ha, hl⟩, fun hm => hc ?_⟩
      simp [hl, hm]
  · exact Or.inr hn

end CommitWf
end Metastrudel
