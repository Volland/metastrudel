import Metastrudel.FastCheck

/-!
# Deferral coverage

Design D5 of `add-certified-checking` (task 1.3). A typing under `holdsAll` is a typing under
`ext` when `ext` holds the Obligations that `termObligations` and `memberObligations` list: the
External predicates a derivation uses are all obligations of the Context.
-/
namespace Metastrudel
namespace Typing
namespace Aff

variable {ext : ExtJudge} {S : List Element} {M k : Id}

/-- A Value typed under `holdsAll` is typed under `ext` when `ext` holds its Obligations. -/
theorem val_cover {v : Value} {T : Id} (hR : RefinementsOk S)
    (h : Typed holdsAll S M k (.val v) T)
    (hob : ∀ o ∈ termObligations S M k (.val v) T, ext o = true) : Typed ext S M k (.val v) T := by
  obtain ⟨x0, hc, hr⟩ := spine hR.1 hR.2 h
  have hx0 : x0 ∈ valTypes holdsAll S M k v := (typed_complete hc.typed).2 v rfl
  suffices hs : ∀ y, Canon holdsAll S M k v y → reachesRefines S x0 y → Canon ext S M k v y from
    typed_reach hr (hs x0 hc .refl).typed
  intro y hy
  induction hy with
  | prim => intro _; exact .prim
  | @refined y hb hna hall hp ih =>
    intro hxy
    refine .refined hb hna (fun b hbm => ih b hbm (Reach.step hxy (mem_bases.1 hbm))) ⟨fun p hpm => ?_, hp.2⟩
    have hp1 := hp.1 p hpm
    cases p with
    | external q mo =>
      have hy' : y ∈ valTypes holdsAll S M k v :=
        (typed_complete (Canon.typed (.refined hb hna hall hp))).2 v rfl
      have ho : (⟨q, mo, M, k, .val v, y⟩ : Obligation) ∈ termObligations S M k (.val v) T := by
        simp only [termObligations, List.mem_flatMap, List.mem_filter, List.mem_filterMap,
          Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true,
          List.contains_iff_mem, mem_reachRefines]
        refine ⟨y, ⟨hy', hb, x0, ⟨hx0, mem_typeReach.2 hr⟩, hxy⟩, .external q mo, hpm, rfl⟩
      simpa [predOk] using hob _ ho
    | _ => exact hp1

/-! ## Elements of refined atom types -/

/-- The types an Element of declared type `t0` has through its `refines` chain alone: the
declared type when it is not a refined atom type, the terminal of the chain, and each refined
atom type of the chain whose bases are such types and whose External predicates `ext` holds. -/
inductive ECanon (ext : ExtJudge) (S : List Element) (M x t0 : Id) : Id → Prop
  | declared : refinedAtomB S t0 = false → ECanon ext S M x t0 t0
  | base {b : Id} : refinedAtomB S t0 = true → reachesRefines S t0 b → bases S b = [] →
      ECanon ext S M x t0 b
  | refined {r : Id} : reachesRefines S t0 r → refinedAtomB S r = true →
      (∀ b ∈ bases S r, ECanon ext S M x t0 b) → (∀ o ∈ elementObligations S M x r, ext o = true) →
      ECanon ext S M x t0 r

variable {x t0 : Id}

theorem ECanon.typed {e : Element} (hf : PS.find S x = some e) (ht : t0 = e.type) {y : Id}
    (h : ECanon ext S M x t0 y) : Typed ext S M k (.ref x) y := by
  subst ht
  induction h with
  | declared hna => exact .declared hf hna
  | base hr hrb hb0 => exact .baseEl hf hr hrb hb0
  | refined hrr hra _ hobl ih => exact .refinedEl hf hrr hra ih hobl

theorem ECanon.reach {y : Id} (h : ECanon ext S M x t0 y) : reachesRefines S t0 y := by
  induction h with
  | declared _ => exact .refl
  | base _ hrb _ => exact hrb
  | refined hrr _ _ _ _ => exact hrr

/-- A refined atom type is reached only from refined atom types. -/
theorem atom_up (hR : Refinement S) {a y : Id} (hr : reachesRefines S a y) (hne : bases S a ≠ [])
    (hy : refinedAtomB S y = true) : refinedAtomB S a = true := by
  obtain ⟨q, hq, hnp⟩ := refinedAtomB_iff.1 hy
  have hqa : IsTerm S a q := isTerm_of_reaches hr hne hq (isTerm_of_subject hR hne)
  exact refinedAtomB_iff.2 ⟨q, hqa, hnp⟩

/-- The chain of a canonical type is canonical below it. -/
theorem ECanon.up (hR : Refinement S) {a : Id} (h : ECanon ext S M x t0 a) {y : Id}
    (hr : reachesRefines S a y) (hy : refinedAtomB S y = true) :
    ECanon ext S M x t0 y := by
  induction h generalizing y with
  | declared hna =>
    rcases Reach.head hr with rfl | ⟨z, hz, _⟩
    · exact .declared hna
    · have := atom_up hR hr (bases_ne_nil.2 ⟨z, hz⟩) hy
      rw [hna] at this; cases this
  | base hra hrb hb0 =>
    rcases Reach.head hr with rfl | ⟨z, hz, _⟩
    · exact .base hra hrb hb0
    · have := mem_bases.2 hz; rw [hb0] at this; cases this
  | refined hrr hra hall hobl ih =>
    rcases Reach.head hr with rfl | ⟨z, hz, hzy⟩
    · exact .refined hrr hra hall hobl
    · exact ih z (mem_bases.2 hz) hzy hy

theorem atom_of_reach (hR : Refinement S) {a y : Id} (hr : reachesRefines S a y)
    (hy : refinedAtomB S y = true) : refinedAtomB S a = true := by
  rcases Reach.head hr with rfl | ⟨z, hz, _⟩
  · exact hy
  · exact atom_up hR hr (bases_ne_nil.2 ⟨z, hz⟩) hy

/-- What a refined atom type refines, when it refines something, is a refined atom type. -/
theorem atom_above (hR : Refinement S) {r b : Id} (hr : reachesRefines S r b)
    (hra : refinedAtomB S r = true) (hb : bases S b ≠ []) : refinedAtomB S b = true := by
  obtain ⟨q, hq, hnp⟩ := refinedAtomB_iff.1 hra
  obtain ⟨q', hq'⟩ := isTerm_of_subject hR hb
  have : q' = q := hq.2.2.2 q' (Reach.trans hr hq'.2.1) hq'.2.2.1
  subst this
  exact refinedAtomB_iff.2 ⟨q', hq', hnp⟩

/-- A canonical type reaches a refined atom type through `sub_of` Links only through its chain. -/
theorem ECanon.path (hR : Refinement S) (hN : ∀ p a, Binds S M p a → refinedAtomB S p = false)
    {s : Id} (h : ECanon ext S M x t0 s) {y : Id} (hr : Reach (typeEdges S M) s y)
    (hy : refinedAtomB S y = true) : ECanon ext S M x t0 y := by
  revert hy
  induction hr with
  | refl => intro _; exact h
  | @step u y' _ he ih =>
    intro hy
    rcases List.mem_append.1 he with he | he
    · obtain ⟨q, hq⟩ := isTerm_of_subject hR (bases_ne_nil.2
        (refinedAtomB_iff.1 hy |>.elim fun p hp => bases_ne_nil.1 hp.1.1 |>.elim fun b hb => ⟨b, hb⟩) )
      have hr' : reachesRefines S u y' := hR.2 u y' he (.inr ⟨q, hq⟩)
      rcases Reach.head hr' with rfl | ⟨z, hz, _⟩
      · exact ih hy
      · exact (ih (atom_up hR hr' (bases_ne_nil.2 ⟨z, hz⟩) hy)).up hR hr' hy
    · have := hN y' u (mem_bindEdges.1 he)
      rw [this] at hy; cases hy

/-- A Term that `ref`erences an Element typed under `ext` has a canonical source type. -/
theorem espine (hR : Refinement S) (hN : ∀ p a, Binds S M p a → refinedAtomB S p = false) {T : Id}
    (h : Typed ext S M k (.ref x) T) :
    ∃ e, PS.find S x = some e ∧ ∃ s, ECanon ext S M x e.type s ∧ Reach (typeEdges S M) s T := by
  generalize ht : Term.ref x = t at h
  induction h with
  | declared hf hna => cases ht; exact ⟨_, hf, _, .declared hna, .refl⟩
  | baseEl hf hra hrb hb0 => cases ht; exact ⟨_, hf, _, .base hra hrb hb0, .refl⟩
  | @refinedEl x' r e hf hrr hra hall hobl ih =>
    cases ht
    refine ⟨e, hf, r, .refined hrr hra (fun b hb => ?_) hobl, .refl⟩
    obtain ⟨e', hf', s, hs, hrch⟩ := ih b hb rfl
    rw [hf] at hf'; cases hf'
    have hrb : reachesRefines S r b := .step .refl (mem_bases.1 hb)
    by_cases hb0 : bases S b = []
    · exact .base (atom_of_reach hR hrr hra) (Reach.trans hrr hrb) hb0
    · exact hs.path hR hN hrch (atom_above hR hrb hra hb0)
  | sub _ he ih =>
    cases ht
    obtain ⟨e, hf, s, hs, hr⟩ := ih rfl
    exact ⟨e, hf, s, hs, .step hr (List.mem_append_left _ he)⟩
  | bound _ hb ih =>
    cases ht
    obtain ⟨e, hf, s, hs, hr⟩ := ih rfl
    exact ⟨e, hf, s, hs, .step hr (List.mem_append_right _ (mem_bindEdges.2 hb))⟩
  | prim => cases ht
  | refined _ _ _ _ _ => cases ht

/-- A canonical type under `holdsAll` is one under `ext` when `ext` holds the Obligations of the
refined atom types of its chain. -/
theorem ECanon.cover {s0 : Id} (h : ECanon holdsAll S M x t0 s0)
    (hob : ∀ r, refinedAtomB S r = true → reachesRefines S s0 r →
      ∀ o ∈ elementObligations S M x r, ext o = true) : ECanon ext S M x t0 s0 := by
  suffices hs : ∀ y, ECanon holdsAll S M x t0 y → reachesRefines S s0 y → ECanon ext S M x t0 y from
    hs s0 h .refl
  intro y hy
  induction hy with
  | declared hna => intro _; exact .declared hna
  | base hra hrb hb0 => intro _; exact .base hra hrb hb0
  | @refined r hrr hra hall hobl ih =>
    intro hxy
    exact .refined hrr hra (fun b hb => ih b hb (Reach.step hxy (mem_bases.1 hb)))
      (fun o ho => hob r hra hxy o ho)

/-- An Element typed under `holdsAll` is typed under `ext` when `ext` holds the Obligations of the
External predicates its derivation uses (`termObligations`). -/
theorem ref_cover_term (hR : Refinement S) (hN : ∀ p a, Binds S M p a → refinedAtomB S p = false)
    {T : Id} (h : Typed holdsAll S M k (.ref x) T)
    (hob : ∀ o ∈ termObligations S M k (.ref x) T, ext o = true) : Typed ext S M k (.ref x) T := by
  obtain ⟨e, hf, s0, hc, hr⟩ := espine hR hN h
  have hs0 : s0 ∈ elemTypes holdsAll S M x e.type := by
    obtain ⟨e', hf', hm⟩ := (typed_complete (hc.typed (k := k) hf rfl)).1 x rfl
    rw [hf] at hf'; cases hf'; exact hm
  refine typed_reach hr ((hc.cover fun r hra hrs o ho => hob o ?_).typed hf rfl)
  have hrc : ECanon holdsAll S M x e.type r := hc.up hR hrs hra
  have hr' : r ∈ elemTypes holdsAll S M x e.type := by
    obtain ⟨e', hf', hm⟩ := (typed_complete (hrc.typed (k := k) hf rfl)).1 x rfl
    rw [hf] at hf'; cases hf'; exact hm
  simp only [termObligations, hf, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    List.any_eq_true, List.contains_iff_mem, mem_reachRefines]
  exact ⟨r, ⟨hr', hra, s0, ⟨hs0, mem_typeReach.2 hr⟩, hrs⟩, ho⟩

/-- The same, for a Member of `M`, whose Obligations are those of `memberObligations`. -/
theorem ref_cover_member (hR : Refinement S) (hN : ∀ p a, Binds S M p a → refinedAtomB S p = false)
    {T : Id} (hx : x ∈ members S M) (h : Typed holdsAll S M k (.ref x) T)
    (hob : ∀ o ∈ memberObligations S M, ext o = true) : Typed ext S M k (.ref x) T := by
  obtain ⟨e, hf, s0, hc, hr⟩ := espine hR hN h
  refine typed_reach hr ((hc.cover fun r hra hrs o ho => hob o ?_).typed hf rfl)
  have hrt : reachesRefines S e.type r := Reach.trans hc.reach hrs
  simp only [memberObligations, List.mem_flatMap]
  refine ⟨x, hx, ?_⟩
  simp only [hf, atom_of_reach hR hrt hra, if_true, List.mem_flatMap, List.mem_filter, mem_reachRefines]
  exact ⟨r, ⟨hrt, hra⟩, ho⟩

/-! ## A Context -/

theorem mem_contextObligations_term {l : Element} (hl : l ∈ S) (hm : memberB S M l.id = true) {s : Id}
    {o : Term} (hlk : l.link = some (s, o)) {r : SigRule} (hr : r ∈ (table S M).rules)
    (hd : PS.descends S l.type r.lt = true) {ob : Obligation}
    (h : (∃ D, domainOf r = some D ∧ ob ∈ termObligations S M l.id (.ref s) D) ∨
         (∃ D, rangeOf r = some D ∧ ob ∈ termObligations S M l.id o D)) :
    ob ∈ contextObligations S M := by
  have hlink : l.isLink = true := by simp [Element.isLink, hlk]
  have hml : l ∈ memberLinks S M := mem_memberLinks.2 ⟨hl, hlink, hm⟩
  simp only [contextObligations, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  refine .inl ⟨(l, r), ?_, ?_⟩
  · exact (by simp only [linkRulePairs, List.mem_flatMap, List.mem_map]; exact ⟨l, hml, r, hr, rfl⟩)
  · simp only [hlk, hd, if_true, List.mem_append]
    rcases h with ⟨D, hD, ho⟩ | ⟨D, hD, ho⟩
    · left; simp [hD, ho]
    · right; simp [hD, ho]

theorem mem_contextObligations_member {ob : Obligation} (h : ob ∈ memberObligations S M) :
    ob ∈ contextObligations S M := by
  simp only [contextObligations, List.mem_eraseDups, List.mem_append]
  exact .inr h

/-- A closed Context that conforms under `holdsAll` conforms under `ext` when `ext` holds its
Obligations (design D5, `deferred_cover` for one Context). -/
theorem conforms_cover (hR : RefinementsOk S) (hN : ∀ p a, Binds S M p a → refinedAtomB S p = false)
    (hc : Conforms holdsAll S M) (hob : ∀ o ∈ contextObligations S M, ext o = true) :
    Conforms ext S M := by
  obtain ⟨⟨hrc, hdom, hrng, hcard, hmc⟩, hb, ha⟩ := hc
  refine ⟨⟨hrc, ?_, ?_, ?_, ?_⟩, hb, ha⟩
  · intro l hl hm s o hlk r hr D hD hd
    refine ref_cover_term hR.1 hN (hdom l hl hm s o hlk r hr D hD hd) fun ob hob' => hob ob ?_
    exact mem_contextObligations_term hl hm hlk hr hd (Or.inl ⟨D, hD, hob'⟩)
  · intro l hl hm s o hlk r hr D hD hd
    have h0 := hrng l hl hm s o hlk r hr D hD hd
    have hob2 : ∀ ob ∈ termObligations S M l.id o D, ext ob = true := fun ob hob' =>
      hob ob (mem_contextObligations_term hl hm hlk hr hd (Or.inr ⟨D, hD, hob'⟩))
    cases o with
    | ref y => exact ref_cover_term hR.1 hN h0 hob2
    | val v => exact val_cover hR h0 hob2
  · intro r hr lo hi hcd x hx
    refine hcard r hr lo hi hcd x ?_
    rcases hx with hx | ⟨hne, hxm, hall⟩
    · exact .inl hx
    · exact .inr ⟨hne, hxm, fun D hD => typed_ext_mono (fun o ho => by simp [holdsAll]) (hall D hD)⟩
  · intro m hm
    have h0 := hmc m hm
    have hcnt : ((members S M).countP fun x => decide (Typed ext S M x (.ref x) m.type)) =
        (members S M).countP fun x => decide (Typed holdsAll S M x (.ref x) m.type) := by
      apply List.countP_congr
      intro x hx
      simp only [decide_eq_true_eq]
      exact ⟨fun h => typed_ext_mono (fun o ho => by simp [holdsAll]) h, fun h =>
        ref_cover_member hR.1 hN hx h fun ob hob' => hob ob (mem_contextObligations_member hob')⟩
    rw [hcnt]; exact h0

end Aff
end Typing
end Metastrudel
