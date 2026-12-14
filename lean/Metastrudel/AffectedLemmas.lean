import Metastrudel.Typing
import Metastrudel.Cascade
import Metastrudel.CommitWf

/-!
# Supporting lemmas for `affected_complete`

Frame lemmas for the proof that the judgment of a Context or Signature outside
the affected set does not change (design D5, task 6.3). They are stated over
two present sets `G` (before) and `P` (after) and a list `T` of touched
Elements such that every Element in one set and not the other is touched
(`Frame`), so they do not mention the clauses of `affected` (FastCheck.lean
imports this module).
-/
namespace Metastrudel
namespace Typing
namespace Aff

/-! ## Present sets with unique ids -/

/-- Ids are unique in `S`. -/
abbrev Uniq (S : List Element) : Prop := S.Pairwise (fun a b => a.id ≠ b.id)

theorem find_iff {S : List Element} (hu : Uniq S) {x : Id} {e : Element} :
    PS.find S x = some e ↔ e ∈ S ∧ e.id = x := by
  induction S with
  | nil => simp [PS.find]
  | cons a S ih =>
    have hu' := List.pairwise_cons.1 hu
    simp only [PS.find, List.find?_cons] at ih ⊢
    by_cases ha : a.id = x
    · simp only [ha, beq_self_eq_true, Option.some.injEq, List.mem_cons]
      constructor
      · rintro rfl; exact ⟨.inl rfl, ha⟩
      · rintro ⟨rfl | he, hx⟩
        · rfl
        · exact absurd (ha.trans hx.symm) (hu'.1 e he)
    · have : (a.id == x) = false := by simpa using ha
      simp only [this, List.mem_cons]
      rw [ih hu'.2]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 ha
        · exact ⟨h1, h2⟩

theorem has_iff {S : List Element} {x : Id} : PS.has S x = true ↔ ∃ e ∈ S, e.id = x := by
  simp [PS.has]

theorem find_none_iff {S : List Element} {x : Id} : PS.find S x = none ↔ ∀ e ∈ S, e.id ≠ x := by
  simp [PS.find, List.find?_eq_none]

/-! ## Frames -/

/-- `G` and `P` differ only by touched Elements, and both have unique ids. -/
structure Frame (G P T : List Element) : Prop where
  uG : Uniq G
  uP : Uniq P
  gp : ∀ e ∈ G, e ∈ P ∨ e ∈ T
  pg : ∀ e ∈ P, e ∈ G ∨ e ∈ T

/-- The frame read the other way round. -/
theorem Frame.symm {G P T : List Element} (F : Frame G P T) : Frame P G T := ⟨F.uP, F.uG, F.pg, F.gp⟩

/-- `x` is the id of a touched Element. -/
def TId (T : List Element) (x : Id) : Prop := ∃ t ∈ T, t.id = x

variable {G P T : List Element}

theorem Frame.find_eq (F : Frame G P T) {x : Id} (hx : ¬ TId T x) : PS.find G x = PS.find P x := by
  cases hg : PS.find G x with
  | some e =>
    obtain ⟨he, rfl⟩ := (find_iff F.uG).1 hg
    rcases F.gp e he with h | h
    · exact ((find_iff F.uP).2 ⟨h, rfl⟩).symm
    · exact absurd ⟨e, h, rfl⟩ hx
  | none =>
    cases hp : PS.find P x with
    | none => rfl
    | some e =>
      obtain ⟨he, rfl⟩ := (find_iff F.uP).1 hp
      rcases F.pg e he with h | h
      · rw [(find_iff F.uG).2 ⟨h, rfl⟩] at hg; cases hg
      · exact absurd ⟨e, h, rfl⟩ hx

theorem Frame.has_eq (F : Frame G P T) {x : Id} (hx : ¬ TId T x) : PS.has G x = PS.has P x := by
  have h1 : PS.has G x = (PS.find G x).isSome := by
    cases h : PS.find G x with
    | none => simp only [Option.isSome_none]; rw [Bool.eq_false_iff]; intro hh
              obtain ⟨e, he, rfl⟩ := has_iff.1 hh; exact find_none_iff.1 h e he rfl
    | some e => simp only [Option.isSome_some]; exact has_iff.2 ⟨e, find_mem h, PS.find_id h⟩
  have h2 : PS.has P x = (PS.find P x).isSome := by
    cases h : PS.find P x with
    | none => simp only [Option.isSome_none]; rw [Bool.eq_false_iff]; intro hh
              obtain ⟨e, he, rfl⟩ := has_iff.1 hh; exact find_none_iff.1 h e he rfl
    | some e => simp only [Option.isSome_some]; exact has_iff.2 ⟨e, find_mem h, PS.find_id h⟩
  rw [h1, h2, F.find_eq hx]

theorem Frame.typeOf_eq (F : Frame G P T) {x : Id} (hx : ¬ TId T x) : PS.typeOf G x = PS.typeOf P x := by
  simp [PS.typeOf, F.find_eq hx]

theorem Frame.typeIs_eq (F : Frame G P T) {x t : Id} (hx : ¬ TId T x) : PS.typeIs G x t = PS.typeIs P x t := by
  simp [PS.typeIs, F.typeOf_eq hx]

theorem Frame.typeIn_eq (F : Frame G P T) {x : Id} {ts : List Id} (hx : ¬ TId T x) :
    PS.typeIn G x ts = PS.typeIn P x ts := by
  simp [PS.typeIn, F.typeOf_eq hx]

/-! ## Membership -/

/-- Membership of `m` is the same before and after when no touched Element is
a Member of `m`, no touched Link from `m` is a Membership Link, and the
Membership family of every surviving link type is frozen. -/
theorem Frame.memberB_eq (F : Frame G P T) {m : Id}
    (hT : ∀ t ∈ T, memberB G m t.id = false ∧ memberB P m t.id = false)
    (hL : ∀ l ∈ T, ∀ x, l.link = some (m, .ref x) →
      (l ∈ G → PS.isMembershipType G l.type = false) ∧ (l ∈ P → PS.isMembershipType P l.type = false))
    (hfz : ∀ l ∈ G, l ∈ P → l.isLink = true → PS.isMembershipType G l.type = PS.isMembershipType P l.type)
    (x : Id) : memberB G m x = memberB P m x := by
  by_cases hx : TId T x
  · obtain ⟨t, ht, rfl⟩ := hx; rw [(hT t ht).1, (hT t ht).2]
  have one : ∀ {A B : List Element}, Frame A B T →
      (∀ l ∈ T, ∀ x, l.link = some (m, .ref x) → l ∈ A → PS.isMembershipType A l.type = false) →
      (∀ l ∈ A, l ∈ B → l.isLink = true → PS.isMembershipType A l.type = PS.isMembershipType B l.type) →
      memberB A m x = true → memberB B m x = true := by
    intro A B F hL hfz h
    unfold memberB at h ⊢
    rw [← F.find_eq hx]
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl h
    · right
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
      obtain ⟨l, hl, ⟨hm, hlk⟩, hh⟩ := h
      rcases F.gp l hl with hb | ht
      · refine ⟨l, hb, ⟨?_, hlk⟩, by rw [← F.has_eq hx]; exact hh⟩
        rw [← hfz l hl hb (by simp [Element.isLink, hlk])]; exact hm
      · rw [hL l ht x hlk hl] at hm; cases hm
  cases hg : memberB G m x
  · cases hp : memberB P m x
    · rfl
    · have := one F.symm (fun l ht x hlk hl => (hL l ht x hlk).2 hl)
        (fun l hl hb hk => (hfz l hb hl hk).symm) hp
      rw [hg] at this; cases this
  · exact (one F (fun l ht x hlk hl => (hL l ht x hlk).1 hl) hfz hg).symm

/-! ## Paths through changed edges -/

/-- A path that is not an old path uses a new edge: the first one, after an old prefix. -/
theorem reach_first_new {es es' : List (Id × Id)} {a b : Id} (h : Reach es' a b) :
    Reach es a b ∨ ∃ u v, (u, v) ∈ es' ∧ (u, v) ∉ es ∧ Reach es a u ∧ Reach es' v b := by
  induction h with
  | refl => exact .inl .refl
  | @step x y _ he ih =>
    rcases ih with ih | ⟨u, v, h1, h2, h3, h4⟩
    · by_cases hx : (x, y) ∈ es
      · exact .inl (.step ih hx)
      · exact .inr ⟨x, y, he, hx, ih, .refl⟩
    · exact .inr ⟨u, v, h1, h2, h3, .step h4 he⟩

/-- A path that is not an old path uses a new edge: the last one, before an old suffix. -/
theorem reach_last_new {es es' : List (Id × Id)} {a b : Id} (h : Reach es' a b) :
    Reach es a b ∨ ∃ u v, (u, v) ∈ es' ∧ (u, v) ∉ es ∧ Reach es' a u ∧ Reach es v b := by
  induction h with
  | refl => exact .inl .refl
  | @step x y hr he ih =>
    by_cases hx : (x, y) ∈ es
    · rcases ih with ih | ⟨u, v, h1, h2, h3, h4⟩
      · exact .inl (.step ih hx)
      · exact .inr ⟨u, v, h1, h2, h3, .step h4 hx⟩
    · exact .inr ⟨x, y, he, hx, hr, .refl⟩

/-! ## Lists read off a present set -/

theorem Frame.filterMap_sub {β} (F : Frame G P T) {fG fP : Element → Option β}
    (hs : ∀ e ∈ G, e ∈ P → fG e = fP e) {x : β} (hx : x ∈ G.filterMap fG) :
    x ∈ P.filterMap fP ∨ ∃ t ∈ T, t ∈ G ∧ fG t = some x := by
  obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 hx
  rcases F.gp e he with h | h
  · exact .inl (List.mem_filterMap.2 ⟨e, h, by rw [← hs e he h]; exact hf⟩)
  · exact .inr ⟨e, h, he, hf⟩

theorem Frame.mem_filterMap_iff {β} (F : Frame G P T) {fG fP : Element → Option β}
    (hs : ∀ e ∈ G, e ∈ P → fG e = fP e) (hTG : ∀ t ∈ T, t ∈ G → fG t = none)
    (hTP : ∀ t ∈ T, t ∈ P → fP t = none) {x : β} : x ∈ G.filterMap fG ↔ x ∈ P.filterMap fP := by
  constructor
  · intro hx
    rcases F.filterMap_sub hs hx with h | ⟨t, ht, htG, hf⟩
    · exact h
    · rw [hTG t ht htG] at hf; cases hf
  · intro hx
    rcases F.symm.filterMap_sub (fun e he hg => (hs e hg he).symm) hx with h | ⟨t, ht, htP, hf⟩
    · exact h
    · rw [hTP t ht htP] at hf; cases hf

theorem Frame.mem_filter_iff (F : Frame G P T) {qG qP : Element → Bool}
    (hs : ∀ e ∈ G, e ∈ P → qG e = qP e) {x : Element} (hx : x ∉ T) :
    x ∈ G.filter qG ↔ x ∈ P.filter qP := by
  simp only [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rcases F.gp x h1 with h | h
    · exact ⟨h, by rw [← hs x h1 h]; exact h2⟩
    · exact absurd h hx
  · rintro ⟨h1, h2⟩
    rcases F.pg x h1 with h | h
    · exact ⟨h, by rw [hs x h h1]; exact h2⟩
    · exact absurd h hx

theorem Frame.any_eq (F : Frame G P T) {qG qP : Element → Bool}
    (hs : ∀ e ∈ G, e ∈ P → qG e = qP e) (hTG : ∀ t ∈ T, t ∈ G → qG t = false)
    (hTP : ∀ t ∈ T, t ∈ P → qP t = false) : G.any qG = P.any qP := by
  have one : ∀ {A B : List Element} {qA qB : Element → Bool}, Frame A B T →
      (∀ e ∈ A, e ∈ B → qA e = qB e) → (∀ t ∈ T, t ∈ A → qA t = false) → A.any qA = true → B.any qB = true := by
    intro A B qA qB F hs hT h
    obtain ⟨e, he, hq⟩ := List.any_eq_true.1 h
    rcases F.gp e he with h | h
    · exact List.any_eq_true.2 ⟨e, h, by rw [← hs e he h]; exact hq⟩
    · rw [hT e h he] at hq; cases hq
  cases hg : G.any qG
  · cases hp : P.any qP
    · rfl
    · have := one F.symm (fun e he hg => (hs e hg he).symm) hTP hp; rw [hg] at this; cases this
  · exact (one F hs hTG hg).symm

/-- Edges read off a present set by an Element-wise function. -/
theorem Frame.edges_reach (F : Frame G P T) {f : Element → Option (Id × Id)} {a b : Id}
    (h : Reach (G.filterMap f) a b) :
    Reach (P.filterMap f) a b ∨ ∃ t ∈ T, t ∈ G ∧ ∃ u v, f t = some (u, v) ∧
      Reach (P.filterMap f) a u ∧ Reach (G.filterMap f) v b := by
  rcases reach_first_new (es := P.filterMap f) h with h | ⟨u, v, h1, h2, h3, h4⟩
  · exact .inl h
  · rcases F.filterMap_sub (fP := f) (fun _ _ _ => rfl) h1 with h | ⟨t, ht, htG, hf⟩
    · exact absurd h h2
    · exact .inr ⟨t, ht, htG, u, v, hf, h3, h4⟩

theorem Frame.edges_reach_last (F : Frame G P T) {f : Element → Option (Id × Id)} {a b : Id}
    (h : Reach (G.filterMap f) a b) :
    Reach (P.filterMap f) a b ∨ ∃ t ∈ T, t ∈ G ∧ ∃ u v, f t = some (u, v) ∧
      Reach (G.filterMap f) a u ∧ Reach (P.filterMap f) v b := by
  rcases reach_last_new (es := P.filterMap f) h with h | ⟨u, v, h1, h2, h3, h4⟩
  · exact .inl h
  · rcases F.filterMap_sub (fP := f) (fun _ _ _ => rfl) h1 with h | ⟨t, ht, htG, hf⟩
    · exact absurd h h2
    · exact .inr ⟨t, ht, htG, u, v, hf, h3, h4⟩

/-! ## The frame of a candidate -/

/-- The touched Elements of a candidate (FastCheck's `touched`). -/
def touchedOf (c : Cand) : List Element := c.N ++ c.G.filter fun e => c.C.contains e.id

theorem uniq_liveSet {H : Bytes → Bytes} {g : Graph} (hw : WF H g) : Uniq g.liveSet := by
  have h := (CommitWf.pairwiseB_iff _ g).1 hw.2.1
  unfold Graph.liveSet
  refine (h.filter _).imp_of_mem ?_
  intro a b ha hb hab hid
  simp only [List.mem_filter, Element.live, Interval.isOpen, Option.isNone_iff_eq_none] at ha hb
  simp [disjointTx, hid, ha.2, hb.2] at hab

section Cand
variable {c : Cand}

theorem P_eq (hpost : c.post = c.g.map (closeAt c.C c.t) ++ c.N) :
    c.P = c.G.filter (fun e => !c.C.contains e.id) ++ c.N.filter (·.live) := by
  rw [Cand.P, hpost, Graph.liveSet, List.filter_append, Cand.G, Graph.liveSet, List.filter_filter]
  congr 1
  rw [List.filter_map]
  have hp : ∀ e, ((fun x : Element => x.live) ∘ closeAt c.C c.t) e = (!c.C.contains e.id && e.live) := by
    intro e
    simp only [Function.comp, closeAt]
    cases h1 : e.live <;> cases h2 : c.C.contains e.id <;> simp [Element.live, Interval.isOpen] at * <;>
      simp_all
  rw [List.filter_congr (fun e _ => hp e)]
  conv => rhs; rw [← List.map_id (List.filter _ _)]
  apply List.map_congr_left
  intro e he
  have := (List.mem_filter.1 he).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  have hn : e.id ∉ c.C := by simpa using this.1
  simp [closeAt, hn]

theorem mem_P (hpost : c.post = c.g.map (closeAt c.C c.t) ++ c.N) {e : Element} :
    e ∈ c.P ↔ (e ∈ c.G ∧ e.id ∉ c.C) ∨ (e ∈ c.N ∧ e.live = true) := by
  rw [P_eq hpost]; simp

theorem frame_of (hA : Rules.AllHold c) (hwf : WF c.H c.g)
    (hpost : c.post = c.g.map (closeAt c.C c.t) ++ c.N) : Frame c.G c.P (touchedOf c) := by
  obtain ⟨-, hM, hD, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDup, -⟩ := hA
  have hN' := CommitWf.N_eq_N' hM hD
  have uG : Uniq c.G := uniq_liveSet hwf
  refine ⟨uG, ?_, ?_, ?_⟩
  · rw [P_eq hpost, Uniq, List.pairwise_append]
    refine ⟨uG.filter _, ?_, ?_⟩
    · have hd := CommitWf.pairwise_id_ne (l := c.N) fun x => by
        by_cases hx : x ∈ c.N.map (·.id)
        · rw [← hN']; exact (hDup x ((mem_dedupIds _ _).2 (by rw [hN']; exact hx))).2
        · have : c.N.filter (·.id == x) = [] := by
            rw [List.filter_eq_nil_iff]; intro a ha hax
            exact hx (List.mem_map.2 ⟨a, ha, by simpa using hax⟩)
          rw [this]; simp
      exact hd.filter _
    · intro a ha n hn hid
      simp only [List.mem_filter, Bool.not_eq_true'] at ha hn
      have hx := (hDup n.id ((mem_dedupIds _ _).2 (by rw [hN']; exact List.mem_map.2 ⟨n, hn.1, rfl⟩))).1
      have hlive : c.g.isLive n.id = true := by
        have ha1 := ha.1
        simp only [Cand.G, Graph.liveSet, List.mem_filter] at ha1
        exact List.any_eq_true.2 ⟨a, ha1.1, by simp [ha1.2, hid]⟩
      have := hx hlive
      rw [← hid] at this
      simp [this] at ha
  · intro e he
    by_cases hC : e.id ∈ c.C
    · exact .inr (List.mem_append_right _ (List.mem_filter.2 ⟨he, by simpa using hC⟩))
    · exact .inl ((mem_P hpost).2 (.inl ⟨he, hC⟩))
  · intro e he
    rcases (mem_P hpost).1 he with h | h
    · exact .inl h.1
    · exact .inr (List.mem_append_left _ h.1)

end Cand

/-! ## Typing of Element terms and the type order -/

/-- The `sub_of` edge an Element states. -/
def subOfFn (e : Element) : Option (Id × Id) :=
  if e.type == Metastrudel.P.sub_of then match e.link with | some (s, .ref o) => some (s, o) | _ => none else none

/-- The `refines` edge an Element states. -/
def refinesFn (e : Element) : Option (Id × Id) :=
  if e.type = Metastrudel.P.refines then match e.link with | some (a, .ref b) => some (a, b) | _ => none else none

theorem subOfEdges_eq (S : List Element) : PS.subOfEdges S = S.filterMap subOfFn := rfl
theorem refinesEdges_eq (S : List Element) : refinesEdges S = S.filterMap refinesFn := rfl

/-- One direction of a path transfer: every edge of `es` is in `es'` or is
`f t` for a touched `t ∈ A`, and no such edge's target reaches `D` along `es'`. -/
theorem reach_transfer {es es' : List (Id × Id)} {a D : Id}
    (hnew : ∀ p ∈ es, p ∉ es' → ∀ v, p.2 = v → ¬ Reach es' v D) (h : Reach es a D) : Reach es' a D := by
  rcases reach_last_new (es := es') h with h | ⟨u, v, h1, h2, -, h4⟩
  · exact h
  · exact absurd h4 (hnew (u, v) h1 h2 v rfl)

/-- The order edge an Element states (`sub_of` or `refines`). -/
theorem mem_ordEdges {S : List Element} {p : Id × Id} :
    p ∈ ordEdges S ↔ ∃ e ∈ S, subOfFn e = some p ∨ refinesFn e = some p := by
  simp only [ordEdges, List.mem_append, subOfEdges_eq, refinesEdges_eq, List.mem_filterMap]
  constructor
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, he, .inl h⟩
    · exact ⟨e, he, .inr h⟩
  · rintro ⟨e, he, h | h⟩
    · exact .inl ⟨e, he, h⟩
    · exact .inr ⟨e, he, h⟩

theorem Frame.typeLe_transfer (F : Frame G P T) {a A : Id}
    (hU : ∀ t ∈ T, ∀ u v, (subOfFn t = some (u, v) ∨ refinesFn t = some (u, v)) →
      ¬ Reach (ordEdges G) v A ∧ ¬ Reach (ordEdges P) v A) :
    TypeLe G a A ↔ TypeLe P a A := by
  have one : ∀ {X Y : List Element}, Frame X Y T →
      (∀ t ∈ T, ∀ u v, (subOfFn t = some (u, v) ∨ refinesFn t = some (u, v)) → ¬ Reach (ordEdges Y) v A) →
      ∀ a, Reach (ordEdges X) a A → Reach (ordEdges Y) a A := by
    intro X Y F hU a h
    refine reach_transfer (fun p hp hn v hv => ?_) h
    obtain ⟨e, he, hf⟩ := mem_ordEdges.1 hp
    rcases F.gp e he with h' | ht
    · exact absurd (mem_ordEdges.2 ⟨e, h', hf⟩) hn
    · subst hv; exact hU e ht p.1 p.2 hf
  exact ⟨one F (fun t ht u v hf => (hU t ht u v hf).2) a,
    one F.symm (fun t ht u v hf => (hU t ht u v hf).1) a⟩

theorem descends_iff (S : List Element) (x y : Id) :
    PS.descends S x y = true ↔ Reach (PS.subOfEdges S) x y := by
  unfold PS.descends PS.supers
  rw [List.contains_iff_mem]
  exact mem_reachFrom_iff _ _ _ _ (by unfold PS.subOfEdges; exact Nat.succ_le_succ (List.length_filterMap_le _ _))

theorem Uniq.nodup {S : List Element} (h : Uniq S) : S.Nodup :=
  h.imp fun {_ _} hne heq => hne (congrArg Element.id heq)

theorem Frame.filter_length (F : Frame G P T) {qG qP : Element → Bool}
    (hs : ∀ e ∈ G, e ∈ P → qG e = qP e) (hTG : ∀ t ∈ T, t ∈ G → qG t = false)
    (hTP : ∀ t ∈ T, t ∈ P → qP t = false) : (G.filter qG).length = (P.filter qP).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (F.uG.nodup.filter _) (F.uP.nodup.filter _)).2
  intro x
  simp only [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rcases F.gp x h1 with h | h
    · exact ⟨h, by rw [← hs x h1 h]; exact h2⟩
    · rw [hTG x h h1] at h2; cases h2
  · rintro ⟨h1, h2⟩
    rcases F.pg x h1 with h | h
    · exact ⟨h, by rw [hs x h h1]; exact h2⟩
    · rw [hTP x h h1] at h2; cases h2

/-! ## `rule-conflict` against two tables -/

theorem Frame.isType_eq (F : Frame G P T) {x : Id} (hx : ¬ TId T x) : PS.isType G x = PS.isType P x := by
  simp only [PS.isType, PS.isAtomType, PS.isLinkType, F.typeIs_eq hx, F.typeIn_eq hx]

theorem cardsMeet_sub {cs cs' : List (Id × Nat × Option Nat)} (h : ∀ a ∈ cs', a ∈ cs) (hc : CardsMeet cs) :
    CardsMeet cs' := fun a ha b hb hh hbh => hc a (h a ha) b (h b hb) hh hbh

theorem appOf_mem_rule {g : SigRule → Option Id} {S : List Element} {Tb : Table} {L : Id} {x : Id × Id}
    (h : x ∈ appOf g S Tb L) : ∃ r ∈ Tb.rules, g r = some x.2 ∧ PS.descends S L r.lt = true := by
  simp only [appOf, List.mem_filterMap] at h
  obtain ⟨r, hr, he⟩ := h
  refine ⟨r, hr, ?_⟩
  cases hg : g r with
  | none => rw [hg] at he; cases he
  | some D =>
    rw [hg] at he; simp only [Option.bind_some] at he
    split at he
    · rename_i hd; cases he; exact ⟨rfl, hd⟩
    · cases he

theorem domainOf_named {r : SigRule} {D : Id} (h : domainOf r = some D) : namedType r = some D := by
  unfold domainOf at h; unfold namedType; split at h <;> simp_all

theorem rangeOf_named {r : SigRule} {D : Id} (h : rangeOf r = some D) : namedType r = some D := by
  unfold rangeOf at h; unfold namedType; split at h <;> simp_all

theorem Frame.ruleConflictT (F : Frame G P T) {TG TP : Table} {skip : Bool}
    (hrules : ∀ r, r ∈ TG.rules ↔ r ∈ TP.rules) (hcards : ∀ m, m ∈ TG.memberCards ↔ m ∈ TP.memberCards)
    (hdesc : ∀ a, ∀ r ∈ TG.rules, PS.descends G a r.lt = PS.descends P a r.lt)
    (hparam : ∀ r ∈ TG.rules, ∀ D, namedType r = some D → isParam G D = isParam P D)
    (hcparam : skip = true → ∀ m ∈ TG.memberCards, isParam G m.type = isParam P m.type)
    (hle : ∀ a, ∀ r ∈ TG.rules, ∀ D, namedType r = some D → (TypeLe G a D ↔ TypeLe P a D))
    (hltP : ∀ L ∈ linkTypes P, L ∈ linkTypes G ∨ ∀ r ∈ TG.rules, PS.descends P L r.lt = false)
    (hlb : ∀ e ∈ G, PS.isType G e.id = true → ∀ r ∈ TG.rules, ∀ D, namedType r = some D →
      TypeLe G e.id D → e ∈ P)
    (hsurv : ∀ e ∈ G, e ∈ P → ¬ TId T e.id)
    (h : RuleConflictT G skip TG) : RuleConflictT P skip TP := by
  obtain ⟨h1, h2⟩ := h
  have happ : ∀ (g : SigRule → Option Id), (∀ r D, g r = some D → namedType r = some D) → ∀ L x,
      x ∈ appOf g G TG L ↔ x ∈ appOf g P TP L := by
    intro g _ L x
    simp only [appOf, List.mem_filterMap]
    constructor
    · rintro ⟨r, hr, he⟩; exact ⟨r, (hrules r).1 hr, by rw [← hdesc L r hr]; exact he⟩
    · rintro ⟨r, hr, he⟩
      have hr' := (hrules r).2 hr
      exact ⟨r, hr', by rw [hdesc L r hr']; exact he⟩
  have hts : ∀ (g : SigRule → Option Id), (∀ r D, g r = some D → namedType r = some D) → ∀ L,
      TypeSetOk G skip (appOf g G TG L) → TypeSetOk P skip (appOf g P TP L) := by
    intro g hg L hok hne hsk
    have hne' : appOf g G TG L ≠ [] := by
      intro he; apply hne; rw [List.eq_nil_iff_forall_not_mem] at he ⊢
      exact fun x hx => he x ((happ g hg L x).2 hx)
    have hsk' : ¬ (skip = true ∧ ∃ p ∈ appOf g G TG L, isParam G p.2 = true) := by
      rintro ⟨hs, p, hp, hq⟩
      obtain ⟨r, hr, hgr, -⟩ := appOf_mem_rule hp
      exact hsk ⟨hs, p, (happ g hg L p).1 hp, by rw [← hparam r hr _ (hg r _ hgr)]; exact hq⟩
    obtain ⟨e, he, hty, hall⟩ := hok hne' hsk'
    obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hne'
    obtain ⟨r0, hr0, hg0, -⟩ := appOf_mem_rule hp0
    have heP := hlb e he hty r0 hr0 _ (hg r0 _ hg0) (hall p0 hp0)
    refine ⟨e, heP, by rw [← F.isType_eq (hsurv e he heP)]; exact hty, fun p hp => ?_⟩
    have hp' := (happ g hg L p).2 hp
    obtain ⟨r, hr, hgr, -⟩ := appOf_mem_rule hp'
    exact (hle _ r hr _ (hg r _ hgr)).1 (hall p hp')
  have hex : ∀ L x, x ∈ exactCards TP L → x ∈ exactCards TG L := by
    intro L x hx
    simp only [exactCards, List.mem_filterMap] at hx ⊢
    obtain ⟨r, hr, he⟩ := hx; exact ⟨r, (hrules r).2 hr, he⟩
  refine ⟨fun L hL => ?_, fun Ty hTy => ?_⟩
  · rcases hltP L hL with hG | hno
    · obtain ⟨a, b, c⟩ := h1 L hG
      exact ⟨hts domainOf (fun _ _ => domainOf_named) L a, hts rangeOf (fun _ _ => rangeOf_named) L b,
        cardsMeet_sub (hex L) c⟩
    · have hnil : ∀ (g : SigRule → Option Id), appOf g P TP L = [] := by
        intro g; rw [List.eq_nil_iff_forall_not_mem]; intro x hx
        obtain ⟨r, hr, -, hd⟩ := appOf_mem_rule hx
        rw [hno r ((hrules r).2 hr)] at hd; cases hd
      refine ⟨by rw [hnil]; intro h; exact absurd rfl h, by rw [hnil]; intro h; exact absurd rfl h, ?_⟩
      intro a ha
      exfalso
      simp only [exactCards, List.mem_filterMap] at ha
      obtain ⟨r, hr, he⟩ := ha
      cases hc : cardOf r with
      | none => rw [hc] at he; cases he
      | some cc =>
        rw [hc] at he; simp only [Option.bind_some] at he
        split at he
        · rename_i hlt
          have := hno r ((hrules r).2 hr)
          rw [← hlt] at this
          have hrefl : PS.descends P r.lt r.lt = true := (descends_iff _ _ _).2 .refl
          rw [this] at hrefl; cases hrefl
        · cases he
  · by_cases hm : ∃ m ∈ TG.memberCards, m.type = Ty
    · obtain ⟨m, hm, rfl⟩ := hm
      have hTy' : ¬ (skip = true ∧ isParam G m.type = true) := by
        rintro ⟨hs, hq⟩; rw [hcparam hs m hm] at hq; exact hTy ⟨hs, hq⟩
      refine cardsMeet_sub (fun x hx => ?_) (h2 _ hTy')
      simp only [memberCardsOn, List.mem_filterMap] at hx ⊢
      obtain ⟨m', hm', he⟩ := hx; exact ⟨m', (hcards m').2 hm', he⟩
    · intro a ha
      exfalso
      simp only [memberCardsOn, List.mem_filterMap] at ha
      obtain ⟨m', hm', he⟩ := ha
      split at he
      · exact hm ⟨m', (hcards m').2 hm', by assumption⟩
      · cases he

/-! ## Rules of a closed Context -/

/-- What the rules of a closed Context `M` read is the same before and after
(the hypotheses the clauses of `affected` give for `M`). Range on Values is
assumed (`hTyV`, one direction); every other field is about Elements and types. -/
structure CtxHyp (G P T : List Element) (M : Id) : Prop where
  F : Frame G P T
  hMem : ∀ x, memberB G M x = memberB P M x
  hMemT : ∀ t ∈ T, memberB G M t.id = false ∧ memberB P M t.id = false
  hConf : ∀ p, p ∈ conformances G M ↔ p ∈ conformances P M
  hRules : ∀ r, r ∈ (table G M).rules ↔ r ∈ (table P M).rules
  hCards : ∀ m, m ∈ (table G M).memberCards ↔ m ∈ (table P M).memberCards
  hAllowed : ∀ c A, A ∈ allowed G M c ↔ A ∈ allowed P M c
  /-- A surviving Element keeps its id, type and ends untouched. -/
  hSurv : ∀ e ∈ G, e ∈ P → ¬ TId T e.id ∧ ¬ TId T e.type ∧
    ∀ s o, e.link = some (s, o) → ¬ TId T s ∧ ∀ x, o = .ref x → ¬ TId T x
  /-- Descent to a rule's link type. -/
  hDesc : ∀ a, ∀ r ∈ (table G M).rules, PS.descends G a r.lt = PS.descends P a r.lt
  /-- The type order to an allowed type, and to a `domain` or `range` type. -/
  hLe : ∀ a A, ((∃ c, A ∈ allowed G M c) ∨ ∃ r ∈ (table G M).rules, namedType r = some A) →
    (TypeLe G a A ↔ TypeLe P a A)
  /-- Typing of an Element by a type a rule names. -/
  hTyD : ∀ x k D, ¬ TId T x → ((∃ r ∈ (table G M).rules, namedType r = some D) ∨
    ∃ m ∈ (table G M).memberCards, m.type = D) →
    (Typed holdsAll G M k (.ref x) D ↔ Typed holdsAll P M k (.ref x) D)
  /-- Typing of a Value by a `range` type. -/
  hTyV : ∀ v k D, (∃ r ∈ (table G M).rules, rangeOf r = some D) →
    Typed holdsAll G M k (.val v) D → Typed holdsAll P M k (.val v) D
  /-- A type a rule names is a Parameter before exactly when after. -/
  hParam : ∀ D, (∃ r ∈ (table G M).rules, namedType r = some D) → isParam G D = isParam P D
  /-- A link type present only after has no applicable rule. -/
  hLtP : ∀ L ∈ linkTypes P, L ∈ linkTypes G ∨ ∀ r ∈ (table G M).rules, PS.descends P L r.lt = false
  /-- A type below a `domain` or `range` type survives. -/
  hLb : ∀ e ∈ G, PS.isType G e.id = true → ∀ r ∈ (table G M).rules, ∀ D, namedType r = some D →
    TypeLe G e.id D → e ∈ P
  /-- Bindings: Parameters, Bindings and bound objects of each conformance. -/
  hParams : ∀ c s, (c, s) ∈ conformances G M → ∀ p, p ∈ params G s ↔ p ∈ params P s
  hBot : ∀ c s, (c, s) ∈ conformances G M → ∀ p, (bindingsOfType G c p).length = (bindingsOfType P c p).length
  hBs : ∀ c s, (c, s) ∈ conformances G M → ∀ l, l ∈ bindings G c ↔ l ∈ bindings P c
  hBobj : ∀ c s, (c, s) ∈ conformances G M → ∀ l ∈ bindings G c, ∀ a, l.object? = some (.ref a) →
    isParam G a = isParam P a
  hBof : ∀ c s, (c, s) ∈ conformances G M → ∀ p ∈ allParams G M, bindingOf G c p = bindingOf P c p

namespace CtxHyp
variable {M : Id} (H : CtxHyp G P T M)
include H

theorem member_back {e : Element} (he : e ∈ P) (hm : memberB P M e.id = true) : e ∈ G := by
  rcases H.F.pg e he with h | h
  · exact h
  · rw [(H.hMemT e h).2] at hm; cases hm

theorem allowedType_t (h : AllowedType G M) : AllowedType P M := by
  intro e he hm hp hq c s hcs
  have heG := H.member_back he hm
  have hs := H.hSurv e heG he
  rw [isParam, ← H.F.typeIs_eq hs.2.1] at hq
  obtain ⟨A, hA, hle⟩ := h e heG (by rw [H.hMem]; exact hm) hp hq c s ((H.hConf _).2 hcs)
  exact ⟨A, (H.hAllowed c A).1 hA, (H.hLe _ A (.inl ⟨c, hA⟩)).1 hle⟩

theorem allParams_iff {p : Id} : p ∈ allParams G M ↔ p ∈ allParams P M := by
  simp only [allParams, mem_dedupIds, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨c, s, hcs, hp⟩; exact ⟨c, s, (H.hConf _).1 hcs, (H.hParams c s hcs p).1 hp⟩
  · rintro ⟨c, s, hcs, hp⟩
    have hcs' := (H.hConf _).2 hcs
    exact ⟨c, s, hcs', (H.hParams c s hcs' p).2 hp⟩

theorem binding_t (h : Binding G M) : Binding P M := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c s hcs p hp => ?_, fun c s hcs l hl => ?_, fun p hp c₁ s₁ c₂ s₂ a₁ a₂ e1 e2 b1 b2 => ?_⟩
  · have hcs' := (H.hConf _).2 hcs
    rw [← H.hBot c s hcs' p]; exact h1 c s hcs' p ((H.hParams c s hcs' p).2 hp)
  · have hcs' := (H.hConf _).2 hcs
    have hl' := (H.hBs c s hcs' l).2 hl
    obtain ⟨hp, a, ha, hq⟩ := h2 c s hcs' l hl'
    exact ⟨(H.hParams c s hcs' _).1 hp, a, ha, by rw [← H.hBobj c s hcs' l hl' a ha]; exact hq⟩
  · have e1' := (H.hConf _).2 e1
    have e2' := (H.hConf _).2 e2
    have hp' := H.allParams_iff.2 hp
    rw [← H.hBof c₁ s₁ e1' p hp'] at b1; rw [← H.hBof c₂ s₂ e2' p hp'] at b2
    exact h3 p (H.allParams_iff.2 hp) c₁ s₁ c₂ s₂ a₁ a₂ e1' e2' b1 b2

theorem domain_t (h : DomainT holdsAll G M (table G M)) : DomainT holdsAll P M (table P M) := by
  intro l hl hm s o hlk r hr D hD hdesc
  have hlG := H.member_back hl hm
  have hr' := (H.hRules r).2 hr
  have hs := H.hSurv l hlG hl
  rw [← H.hDesc _ r hr'] at hdesc
  have := h l hlG (by rw [H.hMem]; exact hm) s o hlk r hr' D hD hdesc
  refine (H.hTyD s l.id D (hs.2.2 s o hlk).1 (.inl ⟨r, hr', ?_⟩)).1 this
  unfold domainOf at hD; unfold namedType; split at hD <;> simp_all

theorem range_t (h : RangeT holdsAll G M (table G M)) : RangeT holdsAll P M (table P M) := by
  intro l hl hm s o hlk r hr D hD hdesc
  have hlG := H.member_back hl hm
  have hr' := (H.hRules r).2 hr
  have hs := H.hSurv l hlG hl
  rw [← H.hDesc _ r hr'] at hdesc
  have := h l hlG (by rw [H.hMem]; exact hm) s o hlk r hr' D hD hdesc
  cases o with
  | ref x =>
    refine (H.hTyD x l.id D ((hs.2.2 s _ hlk).2 x rfl) (.inl ⟨r, hr', ?_⟩)).1 this
    unfold rangeOf at hD; unfold namedType; split at hD <;> simp_all
  | val v => exact H.hTyV v l.id D ⟨r, hr', hD⟩ this

theorem memberLinks_count {f g : Element → Bool} (hfg : ∀ e ∈ G, e ∈ P → f e = g e) :
    ((memberLinks G M).filter f).length = ((memberLinks P M).filter g).length := by
  simp only [memberLinks, List.filter_filter]
  apply H.F.filter_length
  · intro e he hp; rw [memberFast_eq, memberFast_eq, H.hMem, hfg e he hp]
  · intro t ht _; simp [memberFast_eq, (H.hMemT t ht).1]
  · intro t ht _; simp [memberFast_eq, (H.hMemT t ht).2]

theorem linkCount_eq {r : SigRule} (hr : r ∈ (table G M).rules) (x : Id) :
    linkCount G M r.lt x = linkCount P M r.lt x := by
  unfold linkCount
  exact H.memberLinks_count fun e _ _ => by rw [H.hDesc _ r hr]

theorem appOf_iff {g : SigRule → Option Id} {L : Id} {x : Id × Id} :
    x ∈ appOf g G (table G M) L ↔ x ∈ appOf g P (table P M) L := by
  simp only [appOf, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, he⟩; exact ⟨r, (H.hRules r).1 hr, by rw [← H.hDesc L r hr]; exact he⟩
  · rintro ⟨r, hr, he⟩
    have hr' := (H.hRules r).2 hr
    exact ⟨r, hr', by rw [H.hDesc L r hr']; exact he⟩

theorem domainTypes_iff {L D : Id} : D ∈ domainTypes G (table G M) L ↔ D ∈ domainTypes P (table P M) L := by
  simp only [domainTypes, List.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, H.appOf_iff.1 hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, H.appOf_iff.2 hx, h⟩⟩

omit H in
theorem domainTypes_named {L D : Id} (h : D ∈ domainTypes G (table G M) L) :
    ∃ r ∈ (table G M).rules, namedType r = some D := by
  simp only [domainTypes, appOf, List.mem_map, List.mem_filterMap] at h
  obtain ⟨_, ⟨r, hr, he⟩, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold domainOf at he; unfold namedType
  split at he
  · rename_i D' hb; simp only [hb, Option.bind_some] at he ⊢; split at he <;> simp_all
    subst he; rfl
  · simp at he

theorem members_iff {x : Id} : x ∈ members G M ↔ x ∈ members P M := by
  simp only [mem_members]
  constructor
  · rintro ⟨e, he, hm, rfl⟩
    rcases H.F.gp e he with h | h
    · exact ⟨e, h, by rw [← H.hMem]; exact hm, rfl⟩
    · rw [(H.hMemT e h).1] at hm; cases hm
  · rintro ⟨e, he, hm, rfl⟩
    exact ⟨e, H.member_back he hm, by rw [H.hMem]; exact hm, rfl⟩

theorem member_untouched {x : Id} (h : x ∈ members P M) : ¬ TId T x := by
  obtain ⟨e, he, hm, rfl⟩ := mem_members.1 h
  rintro ⟨t, ht, hid⟩
  rw [← hid, (H.hMemT t ht).2] at hm; cases hm

theorem card_t (h : CardT holdsAll G M (table G M)) : CardT holdsAll P M (table P M) := by
  intro r hr lo hi hc x hx
  have hr' := (H.hRules r).2 hr
  rw [← H.linkCount_eq hr' x]
  refine h r hr' lo hi hc x ?_
  rcases hx with ⟨l, hl, hk, hm, hd, hs⟩ | ⟨hne, hxm, hall⟩
  · exact .inl ⟨l, H.member_back hl hm, hk, by rw [H.hMem]; exact hm, by rw [H.hDesc _ r hr']; exact hd, hs⟩
  · refine .inr ⟨fun he => hne ?_, H.members_iff.2 hxm, fun D hD => ?_⟩
    · rw [List.eq_nil_iff_forall_not_mem] at he ⊢
      exact fun D hD => he D (H.domainTypes_iff.2 hD)
    · exact (H.hTyD x x D (H.member_untouched hxm) (.inl (domainTypes_named hD))).2
        (hall D (H.domainTypes_iff.1 hD))

theorem memberCards_t (h : MemberCardsT holdsAll G M (table G M)) :
    MemberCardsT holdsAll P M (table P M) := by
  intro m hm
  have hm' := (H.hCards m).2 hm
  have := h m hm'
  have hp : (members G M).Perm (members P M) :=
    (List.perm_ext_iff_of_nodup (nodup_dedupIds _) (nodup_dedupIds _)).2 fun _ => H.members_iff
  rw [← hp.countP_eq]
  rw [List.countP_congr (q := fun x => decide (Typed holdsAll G M x (.ref x) m.type)) ?_]
  · exact this
  · intro x hx
    have hx' := hp.mem_iff.1 hx
    simp only [decide_eq_true_eq]
    exact (H.hTyD x x m.type (H.member_untouched hx') (.inr ⟨m, hm', rfl⟩)).symm

theorem ruleConflict_t (h : RuleConflict G M) : RuleConflict P M :=
  H.F.ruleConflictT H.hRules H.hCards H.hDesc (fun r hr D hD => H.hParam D ⟨r, hr, hD⟩)
    (fun h => by cases h) (fun a r hr D hD => H.hLe a D (.inr ⟨r, hr, hD⟩)) H.hLtP H.hLb
    (fun e he hp => (H.hSurv e he hp).1) h

theorem conforms_t (h : Conforms holdsAll G M) : Conforms holdsAll P M := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := h
  exact ⟨⟨H.ruleConflict_t h1, H.domain_t h2, H.range_t h3, H.card_t h4, H.memberCards_t h5⟩,
    H.binding_t h6, H.allowedType_t h7⟩

end CtxHyp

/-! ## Rules of a Signature -/

/-- What the rules of a Signature `s` read is the same before and after. -/
structure SigHyp (G P T : List Element) (s : Id) : Prop where
  F : Frame G P T
  hRules : ∀ r, r ∈ (ownTable G s).rules ↔ r ∈ (ownTable P s).rules
  hCards : ∀ m, m ∈ (ownTable G s).memberCards ↔ m ∈ (ownTable P s).memberCards
  hDesc : ∀ a, ∀ r ∈ (ownTable G s).rules, PS.descends G a r.lt = PS.descends P a r.lt
  hParam : ∀ r ∈ (ownTable G s).rules, ∀ D, namedType r = some D → isParam G D = isParam P D
  hCparam : ∀ m ∈ (ownTable G s).memberCards, isParam G m.type = isParam P m.type
  hLe : ∀ a, ∀ r ∈ (ownTable G s).rules, ∀ D, namedType r = some D → (TypeLe G a D ↔ TypeLe P a D)
  hLtP : ∀ L ∈ linkTypes P, L ∈ linkTypes G ∨ ∀ r ∈ (ownTable G s).rules, PS.descends P L r.lt = false
  hLb : ∀ e ∈ G, PS.isType G e.id = true → ∀ r ∈ (ownTable G s).rules, ∀ D, namedType r = some D →
    TypeLe G e.id D → e ∈ P
  hSurv : ∀ e ∈ G, e ∈ P → ¬ TId T e.id
  hOwnRules : ∀ r, r ∈ (decodeSig G s).rules ↔ r ∈ (decodeSig P s).rules
  hOwnCards : ∀ m, m ∈ (decodeSig G s).memberCards ↔ m ∈ (decodeSig P s).memberCards
  hParams : ∀ p, p ∈ params G s ↔ p ∈ params P s

theorem decodeSig_sub_own {S : List Element} {s : Id} :
    (∀ r ∈ (decodeSig S s).rules, r ∈ (ownTable S s).rules) ∧
    (∀ m ∈ (decodeSig S s).memberCards, m ∈ (ownTable S s).memberCards) := by
  constructor
  · intro r hr; simp only [ownTable, List.mem_flatMap]; exact ⟨s, self_mem_closure S s, hr⟩
  · intro m hm; simp only [ownTable, List.mem_flatMap]; exact ⟨s, self_mem_closure S s, hm⟩

theorem SigHyp.sigConsistent_t {s : Id} (H : SigHyp G P T s) (h : SigConsistent G s) : SigConsistent P s := by
  obtain ⟨h1, h2a, h2b⟩ := h
  refine ⟨H.F.ruleConflictT H.hRules H.hCards H.hDesc H.hParam (fun _ => H.hCparam) H.hLe H.hLtP H.hLb
    (fun e he hp => H.hSurv e he hp) h1, fun r hr D hD hq => ?_, fun m hm hq => ?_⟩
  · have hr' := (H.hOwnRules r).2 hr
    rw [← H.hParam r (decodeSig_sub_own.1 r hr') D hD] at hq
    exact (H.hParams D).1 (h2a r hr' D hD hq)
  · have hm' := (H.hOwnCards m).2 hm
    rw [← H.hCparam m (decodeSig_sub_own.2 m hm')] at hq
    exact (H.hParams _).1 (h2b m hm' hq)

/-! ## The judgment from the rule Props -/

theorem contextViolations_nil {S : List Element} {M : Id} (h : Conforms holdsAll S M) :
    contextViolations holdsAll S M = [] := by
  have := conforms_check_iff.2 h; rwa [conformsB, List.isEmpty_iff] at this

theorem sigViolations_nil {S : List Element} {s : Id} (h : SigConsistent S s) : sigViolations S s = [] := by
  have := sigConsistent_check_iff.2 h; rwa [sigConsistentB, List.isEmpty_iff] at this

/-- A Signature with no rules and no member cardinalities (its closure's) is consistent. -/
theorem sigConsistent_of_empty {S : List Element} {s : Id} (h1 : (ownTable S s).rules = [])
    (h2 : (ownTable S s).memberCards = []) : SigConsistent S s := by
  have hd := @decodeSig_sub_own S s
  refine ⟨⟨fun L _ => ?_, fun Ty _ => ?_⟩, fun r hr => ?_, fun m hm => ?_⟩
  · have hn : ∀ g, appOf g S (ownTable S s) L = [] := by intro g; simp [appOf, h1]
    refine ⟨by rw [hn]; intro h; exact absurd rfl h, by rw [hn]; intro h; exact absurd rfl h, ?_⟩
    simp [exactCards, h1, CardsMeet]
  · simp [memberCardsOn, h2, CardsMeet]
  · have := hd.1 r hr; rw [h1] at this; cases this
  · have := hd.2 m hm; rw [h2] at this; cases this

/-! ## Frames of the signature view, conformances and tables -/

/-- Survivors keep their id, declared type and ends untouched. -/
def SurvOk (G P T : List Element) : Prop :=
  ∀ e ∈ G, e ∈ P → ¬ TId T e.id ∧ ¬ TId T e.type ∧
    ∀ s o, e.link = some (s, o) → ¬ TId T s ∧ ∀ x, o = .ref x → ¬ TId T x

/-- The `extends` edge an Element states. -/
def extendsFn (e : Element) : Option (Id × Id) :=
  if e.type = Metastrudel.P.extends_ then match e.link with | some (a, .ref b) => some (a, b) | _ => none
  else none

theorem extendsEdges_eq (S : List Element) : extendsEdges S = S.filterMap extendsFn := rfl

/-- The conformance an Element states for `M`. -/
def confFn (M : Id) (e : Element) : Option (Id × Id) :=
  if e.type = Metastrudel.P.conforms_to then
    match e.link with | some (m, .ref s) => if m = M then some (e.id, s) else none | _ => none
  else none

theorem conformances_eq (S : List Element) (M : Id) : conformances S M = S.filterMap (confFn M) := rfl

theorem Frame.conformances_iff (F : Frame G P T) {M : Id}
    (hCT : ∀ t ∈ T, confFn M t = none) {p : Id × Id} : p ∈ conformances G M ↔ p ∈ conformances P M := by
  rw [conformances_eq, conformances_eq]
  exact F.mem_filterMap_iff (fun _ _ _ => rfl) (fun t ht _ => hCT t ht) (fun t ht _ => hCT t ht)

theorem Frame.closure_iff (F : Frame G P T) {s : Id}
    (hExt : ∀ t ∈ T, ∀ u v, extendsFn t = some (u, v) → u ∉ closure G s ∧ u ∉ closure P s) {x : Id} :
    x ∈ closure G s ↔ x ∈ closure P s := by
  rw [mem_closure_iff, mem_closure_iff, extendsEdges_eq, extendsEdges_eq]
  constructor
  · intro h
    rcases F.edges_reach h with h | ⟨t, ht, -, u, v, hf, hu, -⟩
    · exact h
    · exact absurd ((mem_closure_iff _ _ _).2 (by rw [extendsEdges_eq]; exact hu)) (hExt t ht u v hf).2
  · intro h
    rcases F.symm.edges_reach h with h | ⟨t, ht, -, u, v, hf, hu, -⟩
    · exact h
    · exact absurd ((mem_closure_iff _ _ _).2 (by rw [extendsEdges_eq]; exact hu)) (hExt t ht u v hf).1

theorem Frame.ruleOf_eq (F : Frame G P T) (hS : SurvOk G P T) {s : Id} {e : Element} (he : e ∈ G)
    (hp : e ∈ P) : ruleOf G s e = ruleOf P s e := by
  unfold ruleOf
  split
  · cases hl : e.link with
    | none => rfl
    | some q =>
      obtain ⟨l, o⟩ := q
      simp only
      rw [PS.isLinkType, PS.isLinkType, F.typeIn_eq ((hS e he hp).2.2 l o hl).1]
  · rfl

theorem Frame.rules_iff (F : Frame G P T) (hS : SurvOk G P T) {s : Id} (hHome : ∀ t ∈ T, t.home ≠ s)
    {r : SigRule} : r ∈ (decodeSig G s).rules ↔ r ∈ (decodeSig P s).rules := by
  simp only [decodeSig]
  exact F.mem_filterMap_iff (fun e he hp => F.ruleOf_eq hS he hp)
    (fun t ht _ => by simp [ruleOf, hHome t ht]) (fun t ht _ => by simp [ruleOf, hHome t ht])

theorem Frame.memberCardOf_eq (F : Frame G P T) (hS : SurvOk G P T)
    (hfz : ∀ l ∈ G, l ∈ P → l.isLink = true → PS.isMembershipType G l.type = PS.isMembershipType P l.type)
    {s : Id} {e : Element} (he : e ∈ G) (hp : e ∈ P) : memberCardOf G s e = memberCardOf P s e := by
  unfold memberCardOf
  split
  · cases hl : e.link with
    | none => rfl
    | some q =>
      obtain ⟨m, o⟩ := q
      cases o with
      | ref _ => rfl
      | val v =>
        simp only
        rw [← F.find_eq ((hS e he hp).2.2 m _ hl).1]
        cases hf : PS.find G m with
        | none => rfl
        | some me =>
          simp only
          have hmeG : me ∈ G := find_mem hf
          have hmeP : me ∈ P := by
            rw [F.find_eq ((hS e he hp).2.2 m _ hl).1] at hf; exact find_mem hf
          cases hk : me.link with
          | none => simp
          | some _ =>
            rw [hfz me hmeG hmeP (by simp [Element.isLink, hk])]
  · rfl

theorem Frame.memberCards_iff (F : Frame G P T) (hS : SurvOk G P T)
    (hfz : ∀ l ∈ G, l ∈ P → l.isLink = true → PS.isMembershipType G l.type = PS.isMembershipType P l.type)
    {s : Id} (hHome : ∀ t ∈ T, t.home ≠ s) {m : MemberCard} :
    m ∈ (decodeSig G s).memberCards ↔ m ∈ (decodeSig P s).memberCards := by
  simp only [decodeSig]
  exact F.mem_filterMap_iff (fun e he hp => F.memberCardOf_eq hS hfz he hp)
    (fun t ht _ => by simp [memberCardOf, hHome t ht]) (fun t ht _ => by simp [memberCardOf, hHome t ht])

theorem Frame.types_iff (F : Frame G P T) {s : Id} (hm : ∀ x, memberB G s x = memberB P s x)
    (hmT : ∀ t ∈ T, memberB G s t.id = false ∧ memberB P s t.id = false) {x : Id} :
    x ∈ (decodeSig G s).types ↔ x ∈ (decodeSig P s).types := by
  rw [(decodeSig_sound G s).1, (decodeSig_sound P s).1]
  constructor
  · rintro ⟨e, he, rfl, hx, hk⟩
    rcases F.gp e he with h | h
    · exact ⟨e, h, rfl, by rw [← hm]; exact hx, hk⟩
    · rw [(hmT e h).1] at hx; cases hx
  · rintro ⟨e, he, rfl, hx, hk⟩
    rcases F.pg e he with h | h
    · exact ⟨e, h, rfl, by rw [hm]; exact hx, hk⟩
    · rw [(hmT e h).2] at hx; cases hx

theorem Frame.sigParams_iff (F : Frame G P T) {s : Id} (hm : ∀ x, memberB G s x = memberB P s x)
    (hmT : ∀ t ∈ T, memberB G s t.id = false ∧ memberB P s t.id = false) {x : Id} :
    x ∈ (decodeSig G s).params ↔ x ∈ (decodeSig P s).params := by
  rw [(decodeSig_sound G s).2.1, (decodeSig_sound P s).2.1]
  constructor
  · rintro ⟨e, he, rfl, hx, hk⟩
    rcases F.gp e he with h | h
    · exact ⟨e, h, rfl, by rw [← hm]; exact hx, hk⟩
    · rw [(hmT e h).1] at hx; cases hx
  · rintro ⟨e, he, rfl, hx, hk⟩
    rcases F.pg e he with h | h
    · exact ⟨e, h, rfl, by rw [hm]; exact hx, hk⟩
    · rw [(hmT e h).2] at hx; cases hx

/-- The object of the one Element of a list (`bindingOf`'s reading). -/
def pickOne (l : List Element) : Option Id :=
  match l with
  | [l] => match l.object? with
    | some (.ref a) => some a
    | _ => none
  | _ => none

theorem bindingOf_pick (S : List Element) (c p : Id) :
    bindingOf S c p = pickOne (S.filter fun l => l.type == p && l.subject? == some c) := rfl

theorem pickOne_perm {l1 l2 : List Element} (h : l1.Perm l2) : pickOne l1 = pickOne l2 := by
  have hl := h.length_eq
  match l1, l2 with
  | [x], [y] => have := List.singleton_perm_singleton.1 h; subst this; rfl
  | [], [] => rfl
  | _ :: _ :: _, _ :: _ :: _ => rfl
  | [], _ :: _ => simp at hl
  | _ :: _, [] => simp at hl
  | [_], _ :: _ :: _ => simp at hl
  | _ :: _ :: _, [_] => simp at hl

theorem Frame.filter_perm (F : Frame G P T) {qG qP : Element → Bool}
    (hs : ∀ e ∈ G, e ∈ P → qG e = qP e) (hTG : ∀ t ∈ T, t ∈ G → qG t = false)
    (hTP : ∀ t ∈ T, t ∈ P → qP t = false) : (G.filter qG).Perm (P.filter qP) := by
  apply (List.perm_ext_iff_of_nodup (F.uG.nodup.filter _) (F.uP.nodup.filter _)).2
  intro x
  simp only [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    rcases F.gp x h1 with h | h
    · exact ⟨h, by rw [← hs x h1 h]; exact h2⟩
    · rw [hTG x h h1] at h2; cases h2
  · rintro ⟨h1, h2⟩
    rcases F.pg x h1 with h | h
    · exact ⟨h, by rw [hs x h h1]; exact h2⟩
    · rw [hTP x h h1] at h2; cases h2

theorem Frame.bindingOf_eq (F : Frame G P T) {c p : Id}
    (hT : ∀ t ∈ T, (t ∈ G ∨ t ∈ P) → t.subject? = some c → t.type ≠ p) :
    bindingOf G c p = bindingOf P c p := by
  rw [bindingOf_pick, bindingOf_pick]
  exact pickOne_perm (F.filter_perm (fun _ _ _ => rfl)
    (fun t ht hg => by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h : t.subject? = some c
      · exact .inl (hT t ht (.inl hg) h)
      · exact .inr h)
    (fun t ht hg => by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h : t.subject? = some c
      · exact .inl (hT t ht (.inr hg) h)
      · exact .inr h))

/-- What the clauses give for the conformances, Signatures and Bindings of a closed Context `M`. -/
structure TabHyp (G P T : List Element) (M : Id) : Prop where
  F : Frame G P T
  hS : SurvOk G P T
  hfz : ∀ l ∈ G, l ∈ P → l.isLink = true → PS.isMembershipType G l.type = PS.isMembershipType P l.type
  hCT : ∀ t ∈ T, confFn M t = none
  hExt : ∀ c s, (c, s) ∈ conformances G M → ∀ t ∈ T, ∀ u v, extendsFn t = some (u, v) →
    u ∉ closure G s ∧ u ∉ closure P s
  hHome : ∀ c s, (c, s) ∈ conformances G M → ∀ s' ∈ closure G s, ∀ t ∈ T, t.home ≠ s'
  hMemS : ∀ c s, (c, s) ∈ conformances G M → ∀ s' ∈ closure G s, ∀ x, memberB G s' x = memberB P s' x
  hMemST : ∀ c s, (c, s) ∈ conformances G M → ∀ s' ∈ closure G s, ∀ t ∈ T,
    memberB G s' t.id = false ∧ memberB P s' t.id = false
  hBT : ∀ c s, (c, s) ∈ conformances G M → ∀ t ∈ T, t.subject? = some c →
    (t ∈ G → isParam G t.type = false) ∧ (t ∈ P → isParam P t.type = false)

namespace TabHyp
variable {M : Id} (H : TabHyp G P T M)
include H

theorem conf {p : Id × Id} : p ∈ conformances G M ↔ p ∈ conformances P M := H.F.conformances_iff H.hCT

theorem closure_eq {c s : Id} (hcs : (c, s) ∈ conformances G M) {x : Id} :
    x ∈ closure G s ↔ x ∈ closure P s := H.F.closure_iff (H.hExt c s hcs)

theorem bindings_iff {c s : Id} (hcs : (c, s) ∈ conformances G M) {l : Element} (hl : l ∉ T) :
    l ∈ bindings G c ↔ l ∈ bindings P c := by
  unfold bindings
  exact H.F.mem_filter_iff (fun e he hp => by
    rw [isParam, isParam, H.F.typeIs_eq (H.hS e he hp).2.1]) hl

theorem bindings_untouched {c s : Id} (hcs : (c, s) ∈ conformances G M) {l : Element} :
    (l ∈ bindings G c → l ∉ T) ∧ (l ∈ bindings P c → l ∉ T) := by
  constructor
  · intro hl ht
    simp only [bindings, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hl
    rw [(H.hBT c s hcs l ht hl.2.2).1 hl.1] at hl; exact absurd hl.2.1 (by simp)
  · intro hl ht
    simp only [bindings, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hl
    rw [(H.hBT c s hcs l ht hl.2.2).2 hl.1] at hl; exact absurd hl.2.1 (by simp)

theorem bindings_iff' {c s : Id} (hcs : (c, s) ∈ conformances G M) {l : Element} :
    l ∈ bindings G c ↔ l ∈ bindings P c := by
  constructor
  · intro hl; exact (H.bindings_iff hcs ((H.bindings_untouched hcs).1 hl)).1 hl
  · intro hl; exact (H.bindings_iff hcs ((H.bindings_untouched hcs).2 hl)).2 hl

/-- `bindingOf` for an untouched Parameter. -/
theorem bindingOf_eq {c s : Id} (hcs : (c, s) ∈ conformances G M) {p : Id} (hp : ¬ TId T p)
    (hq : isParam G p = true) : bindingOf G c p = bindingOf P c p := by
  apply H.F.bindingOf_eq
  intro t ht hside hsub hty
  subst hty
  rcases hside with hg | hg
  · rw [(H.hBT c s hcs t ht hsub).1 hg] at hq; cases hq
  · have := (H.hBT c s hcs t ht hsub).2 hg
    rw [isParam, ← H.F.typeIs_eq hp] at this; rw [isParam] at hq; rw [this] at hq; cases hq

theorem untouched_home {c s : Id} (hcs : (c, s) ∈ conformances G M) {s' : Id} (hs' : s' ∈ closure G s)
    {e : Element} (hh : e.home = s') : e ∉ T := fun ht => H.hHome c s hcs s' hs' e ht hh

theorem resolve_eq {c s : Id} (hcs : (c, s) ∈ conformances G M) {x : Id} (hx : ¬ TId T x) :
    resolve G c x = resolve P c x := by
  unfold resolve
  have hq : isParam G x = isParam P x := by rw [isParam, isParam, H.F.typeIs_eq hx]
  rw [← hq]
  split
  · rename_i h; exact H.bindingOf_eq hcs hx h
  · rfl

theorem resolveRule_eq {c s : Id} (hcs : (c, s) ∈ conformances G M) {S : List Element} {s' : Id}
    {e : Element} {r0 : SigRule} (he : e ∈ G) (hp : e ∈ P) (hr : RuleLink S s' e r0) :
    resolveRule G c r0 = resolveRule P c r0 := by
  obtain ⟨-, -, -, hb⟩ := hr
  have hsv := H.hS e he hp
  unfold resolveRule
  rcases hb with ⟨-, T0, hl, hbody⟩ | ⟨-, T0, hl, hbody⟩ | ⟨-, v, lo, hi, hl, -, hbody⟩
  · rw [hbody]; simp only [resolveBody, H.resolve_eq hcs ((hsv.2.2 _ _ hl).2 T0 rfl)]
  · rw [hbody]; simp only [resolveBody, H.resolve_eq hcs ((hsv.2.2 _ _ hl).2 T0 rfl)]
  · rw [hbody]; rfl

theorem rules_of_sig {c s : Id} (hcs : (c, s) ∈ conformances G M) {s' : Id} (hs' : s' ∈ closure G s)
    {r : SigRule} : r ∈ (decodeSig G s').rules ↔ r ∈ (decodeSig P s').rules :=
  H.F.rules_iff H.hS (fun t ht hh => H.hHome c s hcs s' hs' t ht hh)

theorem resolveRule_of_mem {c s : Id} (hcs : (c, s) ∈ conformances G M) {s' : Id} (hs' : s' ∈ closure G s)
    {r0 : SigRule} (h : r0 ∈ (decodeSig G s').rules) : resolveRule G c r0 = resolveRule P c r0 := by
  obtain ⟨e, he, hr⟩ := ((decodeSig_sound G s').2.2.1 r0).1 h
  have heT := H.untouched_home hcs hs' hr.2.1
  rcases H.F.gp e he with hp | ht
  · exact H.resolveRule_eq hcs he hp hr
  · exact absurd ht heT

theorem table_rules {r : SigRule} : r ∈ (table G M).rules ↔ r ∈ (table P M).rules := by
  rw [(ruleTable_union G M).1, (ruleTable_union P M).1]
  constructor
  · rintro ⟨c, s, hcs, s', hs', r0, hr0, hres⟩
    exact ⟨c, s, H.conf.1 hcs, s', (H.closure_eq hcs).1 hs', r0, (H.rules_of_sig hcs hs').1 hr0,
      by rw [← H.resolveRule_of_mem hcs hs' hr0]; exact hres⟩
  · rintro ⟨c, s, hcs, s', hs', r0, hr0, hres⟩
    have hcs' := H.conf.2 hcs
    have hs'' := (H.closure_eq hcs').2 hs'
    have hr0' := (H.rules_of_sig hcs' hs'').2 hr0
    exact ⟨c, s, hcs', s', hs'', r0, hr0', by rw [H.resolveRule_of_mem hcs' hs'' hr0']; exact hres⟩

theorem resolveCard_of_mem {c s : Id} (hcs : (c, s) ∈ conformances G M) {s' : Id} (hs' : s' ∈ closure G s)
    {m0 : MemberCard} (h : m0 ∈ (decodeSig G s').memberCards) : resolveCard G c m0 = resolveCard P c m0 := by
  obtain ⟨e, he, hm⟩ := ((decodeSig_sound G s').2.2.2 m0).1 h
  obtain ⟨-, hh, -, ml, v, hl, hf, -, hml, -⟩ := hm
  have heT := H.untouched_home hcs hs' hh
  rcases H.F.gp e he with hp | ht
  · have hsv := H.hS e he hp
    have hmlx := (hsv.2.2 _ _ hl).1
    have hmlG := find_mem hf
    have hmlP : ml ∈ P := by rw [H.F.find_eq hmlx] at hf; exact find_mem hf
    have hT := ((H.hS ml hmlG hmlP).2.2 _ _ hml).2 m0.type rfl
    unfold resolveCard; rw [H.resolve_eq hcs hT]
  · exact absurd ht heT

theorem cards_of_sig {c s : Id} (hcs : (c, s) ∈ conformances G M) {s' : Id} (hs' : s' ∈ closure G s)
    {m : MemberCard} : m ∈ (decodeSig G s').memberCards ↔ m ∈ (decodeSig P s').memberCards :=
  H.F.memberCards_iff H.hS H.hfz (fun t ht hh => H.hHome c s hcs s' hs' t ht hh)

theorem table_cards {m : MemberCard} : m ∈ (table G M).memberCards ↔ m ∈ (table P M).memberCards := by
  rw [(ruleTable_union G M).2, (ruleTable_union P M).2]
  constructor
  · rintro ⟨c, s, hcs, s', hs', r0, hr0, hres⟩
    exact ⟨c, s, H.conf.1 hcs, s', (H.closure_eq hcs).1 hs', r0, (H.cards_of_sig hcs hs').1 hr0,
      by rw [← H.resolveCard_of_mem hcs hs' hr0]; exact hres⟩
  · rintro ⟨c, s, hcs, s', hs', r0, hr0, hres⟩
    have hcs' := H.conf.2 hcs
    have hs'' := (H.closure_eq hcs').2 hs'
    have hr0' := (H.cards_of_sig hcs' hs'').2 hr0
    exact ⟨c, s, hcs', s', hs'', r0, hr0', by rw [H.resolveCard_of_mem hcs' hs'' hr0']; exact hres⟩

theorem params_iff {c s : Id} (hcs : (c, s) ∈ conformances G M) {p : Id} : p ∈ params G s ↔ p ∈ params P s := by
  simp only [params, List.mem_flatMap]
  constructor
  · rintro ⟨s', hs', hp⟩
    exact ⟨s', (H.closure_eq hcs).1 hs',
      (H.F.sigParams_iff (H.hMemS c s hcs s' hs') (H.hMemST c s hcs s' hs')).1 hp⟩
  · rintro ⟨s', hs', hp⟩
    have hs'' := (H.closure_eq hcs).2 hs'
    exact ⟨s', hs'', (H.F.sigParams_iff (H.hMemS c s hcs s' hs'') (H.hMemST c s hcs s' hs'')).2 hp⟩

omit H in
theorem conf_unique {S : List Element} (hu : Uniq S) {c s s' : Id} (h1 : (c, s) ∈ conformances S M)
    (h2 : (c, s') ∈ conformances S M) : s = s' := by
  obtain ⟨e, he, rfl, -, hl⟩ := (mem_conformances S M _ s).1 h1
  obtain ⟨e', he', hid, -, hl'⟩ := (mem_conformances S M _ s').1 h2
  have : e' = e := by
    have a := (find_iff hu).2 ⟨he, rfl⟩
    have b := (find_iff hu).2 ⟨he', hid⟩
    rw [a] at b; exact (Option.some.inj b).symm
  subst this; rw [hl] at hl'; simp at hl'; exact hl'

omit H in
theorem find_conf {S : List Element} {c : Id} :
    ∀ {r}, (conformances S M).find? (·.1 == c) = some r → r.1 = c ∧ r ∈ conformances S M := by
  intro r h
  exact ⟨by simpa using List.find?_some h, List.mem_of_find?_eq_some h⟩

theorem find_conf_eq {c : Id} :
    (conformances G M).find? (·.1 == c) = (conformances P M).find? (·.1 == c) := by
  cases hg : (conformances G M).find? (·.1 == c) with
  | none =>
    cases hp : (conformances P M).find? (·.1 == c) with
    | none => rfl
    | some r =>
      obtain ⟨rfl, hr⟩ := find_conf hp
      rw [List.find?_eq_none] at hg
      exact absurd (by simp) (hg r (H.conf.2 hr))
  | some r =>
    obtain ⟨rfl, hr⟩ := find_conf hg
    cases hp : (conformances P M).find? (·.1 == r.1) with
    | none =>
      rw [List.find?_eq_none] at hp
      exact absurd (by simp) (hp r (H.conf.1 hr))
    | some r' =>
      obtain ⟨h1, hr'⟩ := find_conf hp
      obtain ⟨a, b⟩ := r; obtain ⟨a', b'⟩ := r'
      simp only at h1; subst h1
      have := conf_unique H.F.uP (H.conf.1 hr) hr'
      subst this; rfl

theorem allowed_iff {c A : Id} : A ∈ allowed G M c ↔ A ∈ allowed P M c := by
  unfold allowed
  rw [← H.find_conf_eq]
  cases hf : (conformances G M).find? (·.1 == c) with
  | none => rfl
  | some r =>
    obtain ⟨c', s⟩ := r
    obtain ⟨hc, hcs⟩ := find_conf hf
    simp only at hc; subst hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap]
    apply or_congr
    · constructor
      · rintro ⟨s', hs', hA⟩
        exact ⟨s', (H.closure_eq hcs).1 hs', (H.F.types_iff (H.hMemS _ s hcs s' hs') (H.hMemST _ s hcs s' hs')).1 hA⟩
      · rintro ⟨s', hs', hA⟩
        have hs'' := (H.closure_eq hcs).2 hs'
        exact ⟨s', hs'', (H.F.types_iff (H.hMemS _ s hcs s' hs'') (H.hMemST _ s hcs s' hs'')).2 hA⟩
    · constructor
      · rintro ⟨l, hl, h⟩; exact ⟨l, (H.bindings_iff' hcs).1 hl, h⟩
      · rintro ⟨l, hl, h⟩; exact ⟨l, (H.bindings_iff' hcs).2 hl, h⟩

theorem binding_untouched {c s : Id} (hcs : (c, s) ∈ conformances G M) {S : List Element}
    (hS : S = G ∨ S = P) {p a : Id} (hb : bindingOf S c p = some a) (hq : isParam S p = true) :
    ∃ l, l ∈ G ∧ l ∈ P ∧ l.type = p ∧ l.subject? = some c ∧ l.object? = some (.ref a) := by
  obtain ⟨l, hl, hty, hsub, hobj⟩ := bindingOf_some hb
  have hlb : l ∈ bindings S c := by
    simp only [bindings, List.mem_filter, Bool.and_eq_true, beq_iff_eq]; exact ⟨hl, by rw [hty]; exact hq, hsub⟩
  rcases hS with rfl | rfl
  · have hT := (H.bindings_untouched hcs).1 hlb
    rcases H.F.gp l hl with hp | ht
    · exact ⟨l, hl, hp, hty, hsub, hobj⟩
    · exact absurd ht hT
  · have hT := (H.bindings_untouched hcs).2 hlb
    rcases H.F.pg l hl with hg | ht
    · exact ⟨l, hg, hl, hty, hsub, hobj⟩
    · exact absurd ht hT

theorem bindEdges_iff {q : Id × Id} : q ∈ bindEdges G M ↔ q ∈ bindEdges P M := by
  obtain ⟨a, p⟩ := q
  rw [mem_bindEdges, mem_bindEdges]
  constructor
  · rintro ⟨c, s, hcs, hq, hb⟩
    obtain ⟨l, hlG, hlP, rfl, -, -⟩ := H.binding_untouched hcs (.inl rfl) hb hq
    have hty := (H.hS l hlG hlP).2.1
    exact ⟨c, s, H.conf.1 hcs, by rw [isParam, ← H.F.typeIs_eq hty]; exact hq,
      by rw [← H.bindingOf_eq hcs hty hq]; exact hb⟩
  · rintro ⟨c, s, hcs, hq, hb⟩
    have hcs' := H.conf.2 hcs
    obtain ⟨l, hlG, hlP, rfl, -, -⟩ := H.binding_untouched hcs' (.inr rfl) hb hq
    have hty := (H.hS l hlG hlP).2.1
    have hq' : isParam G l.type = true := by rw [isParam, H.F.typeIs_eq hty]; exact hq
    exact ⟨c, s, hcs', hq', by rw [H.bindingOf_eq hcs' hty hq']; exact hb⟩

theorem bot_eq {c s : Id} (hcs : (c, s) ∈ conformances G M) {p : Id} :
    (bindingsOfType G c p).length = (bindingsOfType P c p).length := by
  simp only [bindingsOfType, bindings, List.filter_filter]
  apply H.F.filter_length
  · intro e he hp; rw [isParam, isParam, H.F.typeIs_eq (H.hS e he hp).2.1]
  · intro t ht htG
    by_cases h : t.subject? = some c
    · simp [(H.hBT c s hcs t ht h).1 htG]
    · simp [h]
  · intro t ht htP
    by_cases h : t.subject? = some c
    · simp [(H.hBT c s hcs t ht h).2 htP]
    · simp [h]

theorem bobj_eq {c s : Id} (hcs : (c, s) ∈ conformances G M) {l : Element} (hl : l ∈ bindings G c)
    {a : Id} (ha : l.object? = some (.ref a)) : isParam G a = isParam P a := by
  have hT := (H.bindings_untouched hcs).1 hl
  have hlG : l ∈ G := (List.mem_filter.1 hl).1
  rcases H.F.gp l hlG with hp | ht
  · cases hk : l.link with
    | none => simp [Element.object?, hk] at ha
    | some q =>
      obtain ⟨x, o⟩ := q
      simp only [Element.object?, hk, Option.map_some, Option.some.injEq] at ha
      rw [isParam, isParam, H.F.typeIs_eq (((H.hS l hlG hp).2.2 x o hk).2 a ha)]
  · exact absurd ht hT

theorem bof_eq {c s : Id} (hcs : (c, s) ∈ conformances G M) {p : Id} (hp : p ∈ allParams G M) :
    bindingOf G c p = bindingOf P c p := by
  simp only [allParams, mem_dedupIds, List.mem_flatMap, params, Prod.exists] at hp
  obtain ⟨c', s0, hcs', s', hs', hp⟩ := hp
  obtain ⟨e, he, rfl, hm, hty⟩ := ((decodeSig_sound G s').2.1 _).1 hp
  have heT : e ∉ T := fun ht => by rw [(H.hMemST c' s0 hcs' s' hs' e ht).1] at hm; cases hm
  rcases H.F.gp e he with heP | ht
  · have hid := (H.hS e he heP).1
    apply H.bindingOf_eq hcs hid
    simp only [isParam, PS.typeIs, PS.typeOf, (find_iff H.F.uG).2 ⟨he, rfl⟩, Option.map_some, hty]
    rfl
  · exact absurd ht heT

theorem resolve_untouched {c s : Id} (hcs : (c, s) ∈ conformances G M) {x D : Id} (hx : ¬ TId T x)
    (h : resolve G c x = some D) : ¬ TId T D := by
  unfold resolve at h
  split at h
  · rename_i hq
    obtain ⟨l, hlG, hlP, -, -, hobj⟩ := H.binding_untouched hcs (.inl rfl) h hq
    cases hk : l.link with
    | none => simp [Element.object?, hk] at hobj
    | some q =>
      obtain ⟨y, o⟩ := q
      simp only [Element.object?, hk, Option.map_some, Option.some.injEq] at hobj
      exact ((H.hS l hlG hlP).2.2 y o hk).2 D hobj
  · cases h; exact hx

theorem named_untouched {r : SigRule} (hr : r ∈ (table G M).rules) {D : Id} (hD : namedType r = some D) :
    ¬ TId T D := by
  obtain ⟨c, s, hcs, s', hs', r0, hr0, hres⟩ := ((ruleTable_union G M).1 r).1 hr
  obtain ⟨e, he, hrl⟩ := ((decodeSig_sound G s').2.2.1 r0).1 hr0
  have heT := H.untouched_home hcs hs' hrl.2.1
  rcases H.F.gp e he with hp | ht
  · have hsv := H.hS e he hp
    obtain ⟨-, -, -, hb⟩ := hrl
    unfold resolveRule at hres
    rcases hb with ⟨-, T0, hl, hbody⟩ | ⟨-, T0, hl, hbody⟩ | ⟨-, v, lo, hi, hl, -, hbody⟩
    · rw [hbody] at hres
      simp only [resolveBody, Option.map_map, Option.map_eq_some_iff] at hres
      obtain ⟨D', hD', rfl⟩ := hres
      simp only [Function.comp, namedType, Option.some.injEq] at hD; subst hD
      exact H.resolve_untouched hcs ((hsv.2.2 _ _ hl).2 T0 rfl) hD'
    · rw [hbody] at hres
      simp only [resolveBody, Option.map_map, Option.map_eq_some_iff] at hres
      obtain ⟨D', hD', rfl⟩ := hres
      simp only [Function.comp, namedType, Option.some.injEq] at hD; subst hD
      exact H.resolve_untouched hcs ((hsv.2.2 _ _ hl).2 T0 rfl) hD'
    · rw [hbody] at hres
      simp only [resolveBody, Option.map_some, Option.some.injEq] at hres
      subst hres; simp [namedType] at hD
  · exact absurd ht heT

theorem card_untouched {m : MemberCard} (hm : m ∈ (table G M).memberCards) : ¬ TId T m.type := by
  obtain ⟨c, s, hcs, s', hs', m0, hm0, hres⟩ := ((ruleTable_union G M).2 m).1 hm
  obtain ⟨e, he, hml⟩ := ((decodeSig_sound G s').2.2.2 m0).1 hm0
  obtain ⟨-, hh, -, ml, v, hl, hf, -, hmll, -⟩ := hml
  have heT := H.untouched_home hcs hs' hh
  rcases H.F.gp e he with hp | ht
  · have hsv := H.hS e he hp
    have hmlx := (hsv.2.2 _ _ hl).1
    have hmlG := find_mem hf
    have hmlP : ml ∈ P := by rw [H.F.find_eq hmlx] at hf; exact find_mem hf
    have hT := ((H.hS ml hmlG hmlP).2.2 _ _ hmll).2 m0.type rfl
    unfold resolveCard at hres
    simp only [Option.map_eq_some_iff] at hres
    obtain ⟨D', hD', rfl⟩ := hres
    exact H.resolve_untouched hcs hT hD'
  · exact absurd ht heT

/-- The link type of a rule of the table is untouched: its rule Link survives. -/
theorem lt_untouched {r : SigRule} (hr : r ∈ (table G M).rules) : ¬ TId T r.lt := by
  obtain ⟨c, s, hcs, s', hs', r0, hr0, hres⟩ := ((ruleTable_union G M).1 r).1 hr
  obtain ⟨e, he, hrl⟩ := ((decodeSig_sound G s').2.2.1 r0).1 hr0
  have heT := H.untouched_home hcs hs' hrl.2.1
  have hlt : r.lt = r0.lt := by
    unfold resolveRule at hres
    simp only [Option.map_eq_some_iff] at hres
    obtain ⟨_, _, rfl⟩ := hres; rfl
  rcases H.F.gp e he with hp | ht
  · have hsv := H.hS e he hp
    obtain ⟨-, -, -, hb⟩ := hrl
    rw [hlt]
    rcases hb with ⟨-, T0, hl, -⟩ | ⟨-, T0, hl, -⟩ | ⟨-, v, lo, hi, hl, -, -⟩ <;>
      exact (hsv.2.2 _ _ hl).1
  · exact absurd ht heT

end TabHyp

/-- A `CtxHyp` from a `TabHyp` and the facts about membership, descent, the
type order and typing that the clauses give. -/
theorem TabHyp.ctxHyp {M : Id} (H : TabHyp G P T M)
    (hMem : ∀ x, memberB G M x = memberB P M x)
    (hMemT : ∀ t ∈ T, memberB G M t.id = false ∧ memberB P M t.id = false)
    (hDesc : ∀ a, ∀ r ∈ (table G M).rules, PS.descends G a r.lt = PS.descends P a r.lt)
    (hLe : ∀ a A, ((∃ c, A ∈ allowed G M c) ∨ ∃ r ∈ (table G M).rules, namedType r = some A) →
      (TypeLe G a A ↔ TypeLe P a A))
    (hTyD : ∀ x k D, ¬ TId T x → ((∃ r ∈ (table G M).rules, namedType r = some D) ∨
      ∃ m ∈ (table G M).memberCards, m.type = D) →
      (Typed holdsAll G M k (.ref x) D ↔ Typed holdsAll P M k (.ref x) D))
    (hTyV : ∀ v k D, (∃ r ∈ (table G M).rules, rangeOf r = some D) →
      Typed holdsAll G M k (.val v) D → Typed holdsAll P M k (.val v) D)
    (hLtP : ∀ L ∈ linkTypes P, L ∈ linkTypes G ∨ ∀ r ∈ (table G M).rules, PS.descends P L r.lt = false)
    (hLb : ∀ e ∈ G, PS.isType G e.id = true → ∀ r ∈ (table G M).rules, ∀ D, namedType r = some D →
      TypeLe G e.id D → e ∈ P) : CtxHyp G P T M where
  F := H.F
  hMem := hMem
  hMemT := hMemT
  hConf := fun _ => H.conf
  hRules := fun _ => H.table_rules
  hCards := fun _ => H.table_cards
  hAllowed := fun _ _ => H.allowed_iff
  hSurv := H.hS
  hDesc := hDesc
  hLe := hLe
  hTyD := hTyD
  hTyV := hTyV
  hParam := fun D ⟨r, hr, hD⟩ => by rw [isParam, isParam, H.F.typeIs_eq (H.named_untouched hr hD)]
  hLtP := hLtP
  hLb := hLb
  hParams := fun c s hcs _ => H.params_iff hcs
  hBot := fun c s hcs _ => H.bot_eq hcs
  hBs := fun c s hcs _ => H.bindings_iff' hcs
  hBobj := fun c s hcs l hl a ha => H.bobj_eq hcs hl ha
  hBof := fun c s hcs p hp => H.bof_eq hcs hp

/-! ## `reachFrom` from a list of sources -/

theorem reachFrom_seen (es : List (Id × Id)) : ∀ n F seen, seen ⊆ PS.reachFrom es n F seen := by
  intro n
  induction n with
  | zero => intro F seen x hx; exact hx
  | succ n ih =>
    intro F seen x hx
    simp only [PS.reachFrom]
    split
    · exact hx
    · exact ih _ _ (List.mem_append_left _ hx)

/-- The number of edge targets already seen. -/
def seenTargets (es : List (Id × Id)) (seen : List Id) : Nat :=
  ((dedupIds (es.map (·.2))).filter fun y => seen.contains y).length

theorem seenTargets_le (es : List (Id × Id)) (seen : List Id) : seenTargets es seen ≤ es.length := by
  unfold seenTargets
  have h1 := List.length_filter_le (fun y => seen.contains y) (dedupIds (es.map (·.2)))
  have h2 : (dedupIds (es.map (·.2))).length ≤ (es.map (·.2)).length :=
    (nodup_dedupIds _).length_le_of_subset fun x hx => (mem_dedupIds _ _).1 hx
  simp only [List.length_map] at h2; omega

theorem seenTargets_lt (es : List (Id × Id)) (seen next : List Id) (y : Id) (hy : y ∈ next)
    (hys : y ∉ seen) (hyt : y ∈ es.map (·.2)) : seenTargets es seen < seenTargets es (seen ++ next) := by
  unfold seenTargets
  have hm := length_filter_mono (dedupIds (es.map (·.2))) (fun y => seen.contains y)
    (fun y => (seen ++ next).contains y) (fun x _ hx => by simp only [List.contains_iff_mem] at hx ⊢; simp [hx])
  rcases Nat.lt_or_eq_of_le hm with h | h
  · exact h
  · exfalso
    have := filter_eq_of_length _ _ _ (fun x _ hx => by simp only [List.contains_iff_mem] at hx ⊢; simp [hx]) h
    have hin : y ∈ (dedupIds (es.map (·.2))).filter (fun y => (seen ++ next).contains y) :=
      List.mem_filter.2 ⟨(mem_dedupIds _ _).2 hyt, by simp [hy]⟩
    rw [← this] at hin
    simp only [List.mem_filter, List.contains_iff_mem] at hin
    exact hys (by simpa using hin.2)

/-- With enough fuel, `reachFrom` from any frontier contained in `seen`, with
every edge out of `seen \ F` already inside, is closed under the edges. -/
theorem reachFrom_closed' (es : List (Id × Id)) : ∀ n F seen, F ⊆ seen →
    (∀ p ∈ es, p.1 ∈ seen → p.1 ∉ F → p.2 ∈ seen) → es.length + 1 ≤ n + seenTargets es seen →
    ∀ p ∈ es, p.1 ∈ PS.reachFrom es n F seen → p.2 ∈ PS.reachFrom es n F seen := by
  intro n
  induction n with
  | zero => intro F seen _ _ h; have := seenTargets_le es seen; omega
  | succ n ih =>
    intro F seen hF hcl hlen
    simp only [PS.reachFrom]
    have hmem : ∀ y, y ∈ dedupIds ((es.filter fun p => F.contains p.1 && !seen.contains p.2).map (·.2)) ↔
        ∃ p ∈ es, p.1 ∈ F ∧ p.2 ∉ seen ∧ p.2 = y := by
      intro y
      rw [mem_dedupIds]
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
        Bool.not_eq_true']
      grind
    split
    · rename_i hE
      intro p hp h1
      by_cases hpF : p.1 ∈ F
      · by_cases h2 : p.2 ∈ seen
        · exact h2
        · have : p.2 ∈ dedupIds ((es.filter fun p => F.contains p.1 && !seen.contains p.2).map (·.2)) :=
            (hmem _).2 ⟨p, hp, hpF, h2, rfl⟩
          rw [List.isEmpty_iff] at hE; rw [hE] at this; cases this
      · exact hcl p hp h1 hpF
    · rename_i hE
      generalize hnx : dedupIds ((es.filter fun p => F.contains p.1 && !seen.contains p.2).map (·.2)) = next
        at hE hmem ⊢
      obtain ⟨y, hy⟩ : ∃ y, y ∈ next := by
        cases hn : next with
        | nil => rw [hn] at hE; simp at hE
        | cons a _ => exact ⟨a, by simp⟩
      obtain ⟨q, hq, -, hqs, rfl⟩ := (hmem _).1 hy
      have hlt := seenTargets_lt es seen next q.2 hy hqs (List.mem_map_of_mem hq)
      apply ih next (seen ++ next) (fun y hy => List.mem_append_right _ hy)
      · intro p hp hp1 hpn
        rcases List.mem_append.1 hp1 with h | h
        · by_cases hpF : p.1 ∈ F
          · by_cases h2 : p.2 ∈ seen
            · exact List.mem_append_left _ h2
            · exact List.mem_append_right _ ((hmem _).2 ⟨p, hp, hpF, h2, rfl⟩)
          · exact List.mem_append_left _ (hcl p hp h hpF)
        · exact absurd h hpn
      · omega

/-- Everything reachable from a source is in `reachFrom` with fuel above the number of edges. -/
theorem reachFrom_complete (es : List (Id × Id)) (d : List Id) {n : Nat} (hn : es.length + 1 ≤ n)
    {x y : Id} (hx : x ∈ d) (h : Reach es x y) : y ∈ PS.reachFrom es n d d := by
  have hcl := reachFrom_closed' es n d d (fun _ h => h) (fun p _ h1 h2 => absurd h1 h2) (by omega)
  induction h with
  | refl => exact reachFrom_seen es n d d hx
  | step _ he ih => exact hcl _ he ih

/-! ## Canonical typing of Values

With well-formed refinements, a Value has a Primitive or refined type through
its `refines` chain alone (`Canon`), and any type through such a type and a
path of `sub_of` Links and Bindings (`spine`). -/

/-- A Value typed by its Primitive, and by refined types through their bases only. -/
inductive Canon (ext : ExtJudge) (S : List Element) (M k : Id) (v : Value) : Id → Prop
  | prim : Canon ext S M k v (primType v)
  | refined {r : Id} : bases S r ≠ [] → refinedAtomB S r = false →
      (∀ b ∈ bases S r, Canon ext S M k v b) → predsHold ext S M k r v → Canon ext S M k v r

section Canon
variable {ext : ExtJudge} {S : List Element} {M k : Id} {v : Value}

theorem Canon.typed {x : Id} (h : Canon ext S M k v x) : Typed ext S M k (.val v) x := by
  induction h with
  | prim => exact .prim
  | refined hb hna _ hp ih => exact .refined hb hna ih hp

theorem Canon.up (hR : Refinement S) {a x : Id} (h : Canon ext S M k v a) (hr : reachesRefines S a x) :
    Canon ext S M k v x := by
  induction h generalizing x with
  | prim =>
    rcases Reach.head hr with rfl | ⟨y, hy, _⟩
    · exact .prim
    · have := bases_nil_of_prim hR (isPrimitive_primType v)
      have hm := mem_bases.2 hy; rw [this] at hm; cases hm
  | refined hb hna hall hp ih =>
    rcases Reach.head hr with rfl | ⟨y, hy, hyx⟩
    · exact .refined hb hna hall hp
    · exact ih y (mem_bases.2 hy) hyx

/-- The types a Value can have through its `refines` chain: a Primitive, or a refined type of one. -/
def ValueType (S : List Element) (x : Id) : Prop :=
  isPrimitive x = true ∨ (bases S x ≠ [] ∧ refinedAtomB S x = false)

omit ext M k v in
/-- What a refined type that is not a refined atom type refines is not one either. -/
theorem nonatom_of_base (hR : Refinement S) {r b : Id} (hna : refinedAtomB S r = false)
    (hb : b ∈ bases S r) (hne : bases S b ≠ []) : refinedAtomB S b = false := by
  refine Classical.byContradiction fun h => ?_
  have h' : refinedAtomB S b = true := by simpa using h
  obtain ⟨q', hq', hnp⟩ := refinedAtomB_iff.1 h'
  have hr := isTerm_of_subject hR (List.ne_nil_of_mem hb)
  have := isTerm_of_reaches (.step .refl (mem_bases.1 hb)) (List.ne_nil_of_mem hb) hq' hr
  rw [refinedAtomB_iff.2 ⟨q', this, hnp⟩] at hna; cases hna

omit ext M k v in
theorem base_valueType (hR : Refinement S) {r b : Id} (hna : refinedAtomB S r = false)
    (hb : b ∈ bases S r) : ValueType S b := by
  by_cases h0 : bases S b = []
  · left
    obtain ⟨q, hq⟩ := isTerm_of_subject hR (List.ne_nil_of_mem hb)
    have hbq : b = q := hq.2.2.2 b (.step .refl (mem_bases.1 hb)) h0
    subst hbq
    refine Classical.byContradiction fun hnp => ?_
    have := refinedAtomB_iff.2 ⟨b, hq, by simpa using hnp⟩
    rw [hna] at this; cases this
  · exact .inr ⟨h0, nonatom_of_base hR hna hb h0⟩

omit ext M k v in
/-- A refined type that reaches a value type along `refines` is not a refined atom type. -/
theorem nonatom_of_reaches (hR : Refinement S) {a x : Id} (har : reachesRefines S a x)
    (hne : bases S a ≠ []) (hx : ValueType S x) : refinedAtomB S a = false := by
  refine Classical.byContradiction fun h => ?_
  have h' : refinedAtomB S a = true := by simpa using h
  obtain ⟨q', hq', hnp⟩ := refinedAtomB_iff.1 h'
  rcases hx with hx | ⟨hbx, hxa⟩
  · have := hq'.2.2.2 x har (bases_nil_of_prim hR hx)
    subst this; rw [hx] at hnp; cases hnp
  · obtain ⟨q, hq⟩ := isTerm_of_subject hR hbx
    have hqa : IsTerm S a q := isTerm_of_reaches har hne hq ⟨q', hq'⟩
    have hqq : q = q' := hq'.2.2.2 q hqa.2.1 hqa.2.2.1
    subst hqq
    have hxt := refinedAtomB_iff.2 ⟨q, hq, hnp⟩
    rw [hxa] at hxt; cases hxt

theorem canon_of_typed (hR : Refinement S) (hI : RefinedInstance S) {t : Term} {x : Id}
    (h : Typed ext S M k t x) :
    ∀ v, t = .val v → ValueType S x → Canon ext S M k v x := by
  induction h with
  | declared _ _ => intro v hv; cases hv
  | baseEl _ _ _ _ => intro v hv; cases hv
  | refinedEl _ _ _ _ _ _ => intro v hv; cases hv
  | @sub t a x _ he ih =>
    intro v hv hx
    have har : reachesRefines S a x := hR.2 a x he (by
      rcases hx with hx | ⟨hb, _⟩
      · exact .inl hx
      · exact .inr (isTerm_of_subject hR hb))
    have ha : ValueType S a := by
      rcases Reach.head har with rfl | ⟨y, hy, _⟩
      · exact hx
      · exact .inr ⟨bases_ne_nil.2 ⟨y, hy⟩, nonatom_of_reaches hR har (bases_ne_nil.2 ⟨y, hy⟩) hx⟩
    exact (ih v hv ha).up hR har
  | bound _ hb _ =>
    intro v _ hx
    obtain ⟨l, hl, ht⟩ := binds_link hb
    exfalso
    rcases hx with hx | ⟨hbx, hna⟩
    · have := (hI l hl).1; rw [ht, hx] at this; cases this
    · obtain ⟨q, hq⟩ := isTerm_of_subject hR hbx
      have hqp : isPrimitive q = true := by
        refine Classical.byContradiction fun hnp => ?_
        have := refinedAtomB_iff.2 ⟨q, hq, by simpa using hnp⟩
        rw [hna] at this; cases this
      exact (hI l hl).2 q (by rw [ht]; exact isBase_iff.2 ⟨hq, hqp⟩)
  | prim => intro v hv _; cases hv; exact .prim
  | refined hb hna _ hp ih =>
    intro v hv _; cases hv
    exact .refined hb hna (fun b hb' => ih b hb' _ rfl (base_valueType hR hna hb')) hp

/-- A typing of a Value: a canonical type, then `sub_of` Links and Bindings. -/
theorem spine (hR : Refinement S) (hI : RefinedInstance S) {D : Id} (h : Typed ext S M k (.val v) D) :
    ∃ x0, Canon ext S M k v x0 ∧ Reach (typeEdges S M) x0 D := by
  generalize ht : Term.val v = t at h
  induction h with
  | declared _ _ => cases ht
  | baseEl _ _ _ _ => cases ht
  | refinedEl _ _ _ _ _ _ => cases ht
  | sub _ he ih =>
    obtain ⟨x0, hc, hr⟩ := ih ht
    exact ⟨x0, hc, .step hr (List.mem_append_left _ he)⟩
  | bound _ hb ih =>
    obtain ⟨x0, hc, hr⟩ := ih ht
    exact ⟨x0, hc, .step hr (List.mem_append_right _ (mem_bindEdges.2 hb))⟩
  | prim => cases ht; exact ⟨_, .prim, .refl⟩
  | refined hb hna hall hp _ =>
    cases ht
    exact ⟨_, canon_of_typed hR hI (.refined hb hna hall hp) _ rfl (.inr ⟨hb, hna⟩), .refl⟩

end Canon

/-! ## Reading conformances, extensions and edges -/

theorem mem_closedContexts {S : List Element} {M c' s : Id} (h : (c', s) ∈ conformances S M) :
    M ∈ closedContexts S := by
  unfold conformances at h; unfold closedContexts
  rw [mem_dedupIds]
  simp only [List.mem_filterMap] at h ⊢
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, ?_⟩
  split at h
  · rename_i ht
    split at h
    · rename_i m' s' hl
      split at h
      · rename_i hm; subst hm; simp [ht, hl]
      · cases h
    · cases h
  · cases h

theorem mem_signatures {S : List Element} {s : Id} (h : isSignatureB S s = true) : s ∈ signatures S := by
  unfold isSignatureB PS.typeIs PS.typeOf PS.find at h
  unfold signatures; rw [mem_dedupIds]
  cases hf : List.find? (fun x => x.id == s) S with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    have he := List.mem_of_find?_eq_some hf
    have hid := List.find?_some hf
    simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at h hid
    exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simp [h]⟩, hid⟩

theorem mem_conf {S : List Element} {M c' s : Id} :
    (c', s) ∈ conformances S M ↔ ∃ e ∈ S, e.id = c' ∧ e.type = Metastrudel.P.conforms_to ∧ e.link = some (M, .ref s) := by
  rw [conformances_eq, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hf⟩
    unfold confFn at hf
    split at hf
    · rename_i ht
      split at hf
      · rename_i m' s' hl
        split at hf
        · rename_i hm; subst hm; simp only [Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf; exact ⟨e, he, rfl, ht, hl⟩
        · cases hf
      · cases hf
    · cases hf
  · rintro ⟨e, he, rfl, ht, hl⟩
    exact ⟨e, he, by simp [confFn, ht, hl]⟩

theorem mem_ext {S : List Element} {a b : Id} :
    (a, b) ∈ extendsEdges S ↔ ∃ e ∈ S, e.type = Metastrudel.P.extends_ ∧ e.link = some (a, .ref b) := by
  rw [extendsEdges_eq, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hf⟩
    unfold extendsFn at hf
    split at hf
    · rename_i ht
      split at hf
      · rename_i a' b' hl
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf; exact ⟨e, he, ht, hl⟩
      · cases hf
    · cases hf
  · rintro ⟨e, he, ht, hl⟩
    exact ⟨e, he, by simp [extendsFn, ht, hl]⟩

theorem extendsFn_some {t : Element} {u v : Id} (h : extendsFn t = some (u, v)) :
    t.type = Metastrudel.P.extends_ ∧ t.link = some (u, .ref v) := by
  unfold extendsFn at h
  split at h
  · split at h
    · rename_i hl; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by assumption, hl⟩
    · cases h
  · cases h

theorem conf_prelude : ∃ p ∈ prelude, p.id = Metastrudel.P.conforms_to ∧ p.type ≠ Metastrudel.P.Parameter := by decide

theorem ordFn_some {t : Element} {u v : Id} (h : subOfFn t = some (u, v) ∨ refinesFn t = some (u, v)) :
    (t.type = Metastrudel.P.sub_of ∨ t.type = Metastrudel.P.refines) ∧ t.link = some (u, .ref v) := by
  rcases h with h | h
  · unfold subOfFn at h
    split at h
    · rename_i ht
      split at h
      · rename_i hl; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨.inl (by simpa using ht), hl⟩
      · cases h
    · cases h
  · unfold refinesFn at h
    split at h
    · rename_i ht
      split at h
      · rename_i hl; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨.inr ht, hl⟩
      · cases h
    · cases h

theorem sub_ord {S : List Element} {a b : Id} (h : Reach (PS.subOfEdges S) a b) : Reach (ordEdges S) a b :=
  Reach.mono (fun _ hp => List.mem_append_left _ hp) h

theorem bindEdge_allowed {S : List Element} {M a p : Id} (h : (a, p) ∈ bindEdges S M) :
    ∃ c', a ∈ allowed S M c' := by
  unfold bindEdges at h
  obtain ⟨cs, hcs, h⟩ := List.mem_flatMap.1 h
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 h
  obtain ⟨a', ha', h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
  obtain ⟨l', hl', hty, hsub, hobj⟩ := bindingOf_some ha'
  have hlb := List.mem_filter.1 hl
  refine ⟨cs.1, ?_⟩
  unfold allowed
  cases hf : (conformances S M).find? (·.1 == cs.1) with
  | none => rw [List.find?_eq_none] at hf; exact absurd (hf cs hcs) (by simp)
  | some q =>
    obtain ⟨c'', s''⟩ := q
    simp only
    refine List.mem_append_right _ (List.mem_filterMap.2 ⟨l', ?_, by simp [hobj]⟩)
    refine List.mem_filter.2 ⟨hl', ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hlb ⊢
    exact ⟨by rw [hty]; exact hlb.2.1, hsub⟩

theorem predOf_val {S S' : List Element} {y : Id} {e : Element} {p : Pred} (h : predOf S y e = some p)
    (hp : ∀ q mo, p ≠ .external q mo) : predOf S' y e = some p := by
  unfold predOf at h ⊢
  split at h
  · exact h
  · rename_i s q hl
    split at h
    · cases h; exact absurd rfl (hp _ _)
    · cases h
  · cases h

theorem mem_preds {S : List Element} {y : Id} {p : Pred} : p ∈ preds S y ↔ ∃ e ∈ S, predOf S y e = some p :=
  List.mem_filterMap

theorem mem_oneOfs {S : List Element} {y : Id} {w : Value} : w ∈ oneOfs S y ↔ Pred.oneOf w ∈ preds S y := by
  unfold oneOfs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, h⟩
    cases p <;> simp at h
    subst h; exact hp
  · intro h; exact ⟨_, h, rfl⟩

theorem prelude_no_conf : prelude.all (fun e => !(e.type == Metastrudel.P.conforms_to || e.type == Metastrudel.P.extends_)) = true := by
  decide

theorem reach_rev {es : List (Id × Id)} {a b : Id} (h : Reach es a b) : Reach (es.map fun p => (p.2, p.1)) b a := by
  induction h with
  | refl => exact .refl
  | @step x y _ he ih => exact Reach.trans (.step .refl (List.mem_map.2 ⟨(x, y), he, rfl⟩)) ih

theorem memberB_of_find {S : List Element} {t : Element} (hf : PS.find S t.id = some t) :
    memberB S t.home t.id = true := by
  unfold memberB; rw [hf]; simp

/-! ## Kernel facts of a candidate -/

/-- A candidate as `commitChecked` builds it: kernel-clean, on a well-formed
graph, shaped, with a cascade-closed retract set and asserts that start at `t > lastTx`. -/
structure Proper (c : Cand) : Prop where
  hA : Rules.AllHold c
  hwf : WF c.H c.g
  hpost : c.post = c.g.map (closeAt c.C c.t) ++ c.N
  hcas : ∃ R, c.C = cascade c.g R
  hNtx : ∀ e ∈ c.N, e.tx.start = c.t
  hNlive : ∀ e ∈ c.N, e.live = true
  hlt : c.g.lastTx < c.t

namespace Proper
variable {c : Cand} (K : Proper c)
include K

theorem frame : Frame c.G c.P (touchedOf c) := frame_of K.hA K.hwf K.hpost

theorem N'_eq : Rules.N' c = c.N := CommitWf.N_eq_N' K.hA.2.1 K.hA.2.2.1

theorem N_not_G {e : Element} (he : e ∈ c.N) : e ∉ c.G := by
  intro hg
  have hg' : e ∈ c.g := (List.mem_filter.1 hg).1
  have := (CommitWf.le_lastTx hg').1
  rw [K.hNtx e he] at this
  have := K.hlt; omega

theorem surv_C {e : Element} (hg : e ∈ c.G) (hp : e ∈ c.P) : e.id ∉ c.C := by
  rcases (mem_P K.hpost).1 hp with h | h
  · exact h.2
  · exact absurd hg (K.N_not_G h.1)

theorem notTId {x : Id} (hx : ∃ y ∈ c.G, y.id = x) (hC : x ∉ c.C) : ¬ TId (touchedOf c) x := by
  rintro ⟨t, ht, rfl⟩
  rcases List.mem_append.1 ht with hn | hr
  · obtain ⟨y, hy, hid⟩ := hx
    have hdup := K.hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold Rules.DuplicateId at hdup
    rw [K.N'_eq] at hdup
    have := (hdup t.id ((mem_dedupIds _ _).2 (List.mem_map.2 ⟨t, hn, rfl⟩))).1
    have hy' := List.mem_filter.1 hy
    exact hC (this (List.any_eq_true.2 ⟨y, hy'.1, by simp [hy'.2, hid]⟩))
  · exact hC (by simpa using (List.mem_filter.1 hr).2)

theorem wfEl_G {e : Element} (he : e ∈ c.G) : wfEl c.H c.g c.G e = true := K.hwf.2.2.1 e he

omit K in
theorem isType_mem {S : List Element} {x : Id} (h : PS.isType S x = true) : ∃ te ∈ S, te.id = x := by
  unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn PS.typeOf at h
  cases hf : PS.find S x with
  | none => simp [hf] at h
  | some te => exact ⟨te, List.mem_of_find?_eq_some hf, PS.find_id hf⟩

theorem type_isType {e : Element} (he : e ∈ c.G) : PS.isType c.G e.type = true := by
  have h := K.wfEl_G he
  simp only [wfEl, Bool.and_eq_true] at h
  obtain ⟨l, -, hk, -⟩ := (layer_check_iff _ _).1 h.1.1.1.2
  unfold PS.isType
  split at hk <;> simp [hk]

theorem ends_present {e : Element} (he : e ∈ c.G) {s : Id} {o : Term} (hl : e.link = some (s, o)) :
    (∃ y ∈ c.G, y.id = s) ∧ ∀ x, o = .ref x → ∃ y ∈ c.G, y.id = x := by
  have h := K.wfEl_G he
  simp only [wfEl, Bool.and_eq_true, List.isEmpty_iff] at h
  have hd := h.1.1.1.1.2
  unfold Rules.danglingOf at hd
  rw [List.append_eq_nil_iff, List.filter_eq_nil_iff] at hd
  have hm := hd.1
  constructor
  · have := hm s (by cases o <;> simp [hl])
    simpa [PS.has] using this
  · intro x hx; subst hx
    have := hm x (by simp [hl])
    simpa [PS.has] using this

omit K in
theorem prelude_live : ∀ p ∈ prelude, p.live = true := by decide

omit K in
theorem prelude_no_rule : prelude.all (fun e => !(e.type == Metastrudel.P.domain || e.type == Metastrudel.P.range)) = true := by
  decide

theorem prelude_elem {e : Element} (he : e ∈ c.G) (hp : isPreludeId e.id = true) : e ∈ prelude := by
  simp only [isPreludeId, preludeIds, List.contains_iff_mem, List.mem_map] at hp
  obtain ⟨p, hp, hid⟩ := hp
  have hpG : p ∈ c.G := List.mem_filter.2 ⟨K.hwf.1 p hp, prelude_live p hp⟩
  have a := (find_iff (uniq_liveSet K.hwf)).2 ⟨hpG, hid⟩
  have b := (find_iff (uniq_liveSet K.hwf)).2 ⟨he, rfl⟩
  rw [a] at b; cases b; exact hp

/-- The object of a surviving `domain` or `range` Link is a type. -/
theorem rule_obj_type {e : Element} (he : e ∈ c.G) (hty : e.type = Metastrudel.P.domain ∨ e.type = Metastrudel.P.range)
    {s x : Id} (hl : e.link = some (s, .ref x)) : PS.isType c.G x = true := by
  have h := K.wfEl_G he
  simp only [wfEl, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hp | hsh
  · have := List.all_eq_true.1 prelude_no_rule e (K.prelude_elem he hp)
    rcases hty with h | h <;> simp [h] at this
  · have hn : needsShape c.G e = true := by
      simp only [needsShape, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨by simp [Element.isLink, hl], .inl (.inl ?_)⟩
      rcases hty with h | h <;> simp [h, preludeLinkTypes]
    have hs := of_decide_eq_true hsh.1.1.2 hn
    unfold shapeOk at hs
    rw [hl] at hs
    rcases hty with h | h <;> simp [h] at hs <;> exact hs.2

theorem survOk : SurvOk c.G c.P (touchedOf c) := by
  obtain ⟨R, hR⟩ := K.hcas
  have hTU := K.hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro e hg hp
  have hC := K.surv_C hg hp
  refine ⟨K.notTId ⟨e, hg, rfl⟩ hC, ?_, fun s o hl => ?_⟩
  · obtain ⟨te, hte, hid⟩ := isType_mem (K.type_isType hg)
    refine K.notTId ⟨te, hte, hid⟩ fun hc => hC ?_
    exact hTU _ hc (K.type_isType hg) e hg (.inl rfl)
  · have hcl := cascade_closed c.g R e hg (by rw [← hR]; exact hC) s o hl
    rw [← hR] at hcl
    obtain ⟨hs1, hs2⟩ := K.ends_present hg hl
    refine ⟨K.notTId hs1 hcl.1, fun x hx => K.notTId (hs2 x hx) fun hxC => ?_⟩
    subst hx
    have hdr := hcl.2 x rfl hxC
    exact hC (hTU x hxC (K.rule_obj_type hg hdr hl) e hg (.inr ⟨hdr, by simp [Element.object?, hl]⟩))

omit K in
theorem mem_subOfEdges {S : List Element} {a b : Id} :
    (a, b) ∈ PS.subOfEdges S ↔ ∃ e ∈ S, e.type = Metastrudel.P.sub_of ∧ e.link = some (a, .ref b) := by
  unfold PS.subOfEdges
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i ht
      split at h
      · rename_i s o hl
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨e, he, by simpa using ht, hl⟩
      · cases h
    · cases h
  · rintro ⟨e, he, ht, hl⟩
    exact ⟨e, he, by simp [ht, hl]⟩

omit K in
theorem reach_split {X Y : List (Id × Id)} {s x : Id} (h : Reach X s x) :
    Reach Y s x ∨ ∃ a b, (a, b) ∈ X ∧ (a, b) ∉ Y ∧ Reach X s a ∧ Reach Y s a := by
  induction h with
  | refl => exact .inl .refl
  | @step a b hr he ih =>
    rcases ih with hy | ⟨a', b', h1, h2, h3, h4⟩
    · by_cases hb : (a, b) ∈ Y
      · exact .inl (.step hy hb)
      · exact .inr ⟨a, b, he, hb, hr, hy⟩
    · exact .inr ⟨a', b', h1, h2, h3, h4⟩

theorem flip_changed {T0 r : Id} (h : PS.descends c.G T0 r ≠ PS.descends c.P T0 r) :
    ∃ s ∈ Rules.changedSubOf c, PS.descends c.G T0 (Rules.linkEnds s).1 = true ∧
      PS.descends c.P T0 (Rules.linkEnds s).1 = true := by
  have hN : ∀ e ∈ c.N, e ∈ Rules.N' c := fun e he => by rw [K.N'_eq]; exact he
  cases hG : PS.descends c.G T0 r <;> cases hP : PS.descends c.P T0 r <;> rw [hG, hP] at h <;>
    simp only [ne_eq, not_true_eq_false] at h
  · rcases reach_split (Y := PS.subOfEdges c.G) ((descends_iff _ _ _).1 hP) with hy | ⟨a, b, h1, h2, h3, h4⟩
    · rw [← descends_iff, hG] at hy; cases hy
    · obtain ⟨e, he, het, hl⟩ := mem_subOfEdges.1 h1
      rcases (mem_P K.hpost).1 he with ⟨heG, -⟩ | ⟨heN, -⟩
      · exact absurd (mem_subOfEdges.2 ⟨e, heG, het, hl⟩) h2
      · refine ⟨e, ?_, ?_, ?_⟩
        · unfold Rules.changedSubOf
          exact List.mem_append_left _ (List.mem_filter.2 ⟨hN e heN, by simp [het]⟩)
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h4
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h3
  · rcases reach_split (Y := PS.subOfEdges c.P) ((descends_iff _ _ _).1 hG) with hy | ⟨a, b, h1, h2, h3, h4⟩
    · rw [← descends_iff, hP] at hy; cases hy
    · obtain ⟨e, he, het, hl⟩ := mem_subOfEdges.1 h1
      by_cases hc : e.id ∈ c.C
      · refine ⟨e, ?_, ?_, ?_⟩
        · unfold Rules.changedSubOf
          exact List.mem_append_right _ (List.mem_filter.2 ⟨he, by simp [het, hc]⟩)
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h3
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h4
      · exact absurd (mem_subOfEdges.2 ⟨e, (mem_P K.hpost).2 (.inl ⟨he, hc⟩), het, hl⟩) h2

theorem frozen_keep {root T0 : Id} {inst : Id → Bool}
    (hF : ∀ s ∈ Rules.changedSubOf c, Rules.frozenBlockers c root inst s = [])
    (hT : T0 ∈ c.G.map (·.id)) (hi : inst T0 = true) :
    PS.descends c.G T0 root = PS.descends c.P T0 root := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨s, hs', h1, h2⟩ := K.flip_changed hne
  have h := hF s hs'
  unfold Rules.frozenBlockers at h
  rw [List.filter_eq_nil_iff] at h
  have := h T0 ((mem_dedupIds _ _).2 hT)
  simp [h1, h2, hne, hi] at this

theorem memberFrozen : ∀ l ∈ c.G, l ∈ c.P → l.isLink = true →
    PS.isMembershipType c.G l.type = PS.isMembershipType c.P l.type := by
  intro l hg hp hk
  obtain ⟨te, hte, hid⟩ := isType_mem (K.type_isType hg)
  exact K.frozen_keep (inst := fun T => c.P.any fun l => l.isLink && l.type == T) K.hA.2.2.2.2.2.2.2.2.2.2.1
    (List.mem_map.2 ⟨te, hte, hid⟩) (List.any_eq_true.2 ⟨l, hp, by simp [hk]⟩)

theorem shape_ce {e : Element} (he : e ∈ c.G) (hty : e.type = Metastrudel.P.conforms_to ∨ e.type = Metastrudel.P.extends_)
    {s x : Id} (hl : e.link = some (s, .ref x)) :
    (e.type = Metastrudel.P.conforms_to → PS.isContext c.G s = true ∧ isSignatureB c.G x = true) ∧
    (e.type = Metastrudel.P.extends_ → isSignatureB c.G s = true ∧ isSignatureB c.G x = true) := by
  have h := K.wfEl_G he
  simp only [wfEl, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hp | hsh
  · have := List.all_eq_true.1 prelude_no_conf e (K.prelude_elem he hp)
    rcases hty with h | h <;> simp [h] at this
  · have hn : needsShape c.G e = true := by
      simp only [needsShape, Bool.and_eq_true, Bool.or_eq_true]
      refine ⟨by simp [Element.isLink, hl], .inl (.inl ?_)⟩
      rcases hty with h | h <;> simp [h, preludeLinkTypes]
    have hs := of_decide_eq_true hsh.1.1.2 hn
    unfold shapeOk at hs
    rw [hl] at hs
    rcases hty with h | h
    · simp only [h, beq_iff_eq] at hs
      simp (config := {decide := true}) only [↓reduceIte] at hs
      simp only [Bool.and_eq_true] at hs
      exact ⟨fun _ => ⟨hs.1, by simpa [isSignatureB] using hs.2⟩, fun h' => absurd (h.symm.trans h') (by decide)⟩
    · simp only [h, beq_iff_eq] at hs
      simp (config := {decide := true}) only [↓reduceIte] at hs
      simp only [Bool.and_eq_true] at hs
      exact ⟨fun h' => absurd (h.symm.trans h') (by decide), fun _ => ⟨hs.1, by simpa [isSignatureB] using hs.2⟩⟩

theorem conf_sig {M c' s : Id} (h : (c', s) ∈ conformances c.G M) : isSignatureB c.G s = true := by
  obtain ⟨e, he, -, ht, hl⟩ := mem_conf.1 h
  exact ((K.shape_ce he (.inl ht) hl).1 ht).2

theorem ext_sig {a b : Id} (h : (a, b) ∈ extendsEdges c.G) :
    isSignatureB c.G a = true ∧ isSignatureB c.G b = true := by
  obtain ⟨e, he, ht, hl⟩ := mem_ext.1 h
  exact (K.shape_ce he (.inr ht) hl).2 ht

theorem closure_sig {s x : Id} (hs : isSignatureB c.G s = true) (hx : x ∈ closure c.G s) :
    isSignatureB c.G x = true := by
  rw [mem_closure_iff] at hx
  induction hx with
  | refl => exact hs
  | step _ he _ => exact (K.ext_sig he).2


theorem find_G {e : Element} (he : e ∈ c.G) : PS.find c.G e.id = some e :=
  (find_iff (uniq_liveSet K.hwf)).2 ⟨he, rfl⟩

theorem find_P {e : Element} (he : e ∈ c.P) : PS.find c.P e.id = some e :=
  (find_iff K.frame.uP).2 ⟨he, rfl⟩

theorem prelude_G {p : Element} (hp : p ∈ prelude) : p ∈ c.G :=
  List.mem_filter.2 ⟨K.hwf.1 p hp, prelude_live p hp⟩

theorem prelude_P {p : Element} (hp : p ∈ prelude) : p ∈ c.P := by
  refine (mem_P K.hpost).2 (.inl ⟨K.prelude_G hp, fun hC => ?_⟩)
  have := K.hA.2.2.2.2.2.1.1 _ hC
  rw [CommitWf.prelude_reserved p hp] at this; cases this

theorem cascade_obj {l : Element} (hl : l ∈ c.G) {a x : Id} (hlk : l.link = some (a, .ref x))
    (hx : x ∈ c.C) (h1 : l.type ≠ Metastrudel.P.domain) (h2 : l.type ≠ Metastrudel.P.range) : l.id ∈ c.C := by
  obtain ⟨R, hR⟩ := K.hcas
  refine Classical.byContradiction fun hn => ?_
  have := (cascade_closed c.g R l hl (by rw [← hR]; exact hn) a _ hlk).2 x rfl (by rw [← hR]; exact hx)
  rcases this with h | h
  · exact h1 h
  · exact h2 h

theorem sig_P {x : Id} (h : isSignatureB c.G x = true) (hx : x ∉ c.C) : isSignatureB c.P x = true := by
  unfold isSignatureB PS.typeIs PS.typeOf at h ⊢
  cases hf : PS.find c.G x with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    obtain ⟨he, rfl⟩ := (find_iff (uniq_liveSet K.hwf)).1 hf
    have hp : e ∈ c.P := (mem_P K.hpost).2 (.inl ⟨he, hx⟩)
    rw [K.find_P hp]; exact h

end Proper

/-- A kernel-clean candidate that `mkCand` builds at a commit time `txTime g clock`
on a well-formed graph is `Proper`. -/
theorem Proper.of_mk {c : Cand} (hk : Rules.all c = []) (hwf : WF c.H c.g)
    (hm : ∃ H g d clock, c = mkCand H g d (txTime g clock)) : Proper c := by
  obtain ⟨H, g, d, clock, rfl⟩ := hm
  refine ⟨(Rules.all_eq_nil_iff _).1 hk, hwf, mkCand_post _ _ _ _, ⟨_, rfl⟩, fun e he => ?_, fun e he => ?_,
    txTime_gt g clock⟩
  · rw [mkCand_N_tx _ _ _ _ e he]; rfl
  · rw [Element.live, mkCand_N_tx _ _ _ _ e he]; rfl

end Aff
end Typing
end Metastrudel
