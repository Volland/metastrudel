import Metastrudel.CommitWf
import Metastrudel.Sig
import Metastrudel.Walk

/-!
# Kept live elements stay well-formed

The live versions a commit keeps (live before, not retracted) satisfy every
element rule of `WF` after the commit. Each rule reads a few present-set
functions (`PS.find`, `PS.typeOf`, `PS.descends`, `PS.marks`, ...) at ids the
kept element names; the commit rules keep those ids and freeze those answers.
-/
namespace Metastrudel
namespace CommitWf
open Typing

/-! ## The live set after a commit -/

/-- The shape of a candidate built by `mkCand`. -/
def Shp (c : Cand) : Prop := c.post = c.g.map (closeAt c.C c.t) ++ c.N

theorem mkCand_shp (H g d t) : Shp (mkCand H g d t) := mkCand_post H g d t

theorem P_eq {c : Cand} (hs : Shp c) (hNl : ∀ e ∈ c.N, e.live = true) :
    c.P = c.G.filter (fun e => !c.C.contains e.id) ++ c.N := by
  rw [Cand.P, hs, Graph.liveSet, List.filter_append, Cand.G, Graph.liveSet, List.filter_filter]
  congr 1
  · rw [List.filter_map]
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
  · exact List.filter_eq_self.2 hNl

theorem mem_P {c : Cand} (hs : Shp c) (hNl : ∀ e ∈ c.N, e.live = true) {e : Element} :
    e ∈ c.P ↔ (e ∈ c.G ∧ e.id ∉ c.C) ∨ e ∈ c.N := by
  rw [P_eq hs hNl, List.mem_append, List.mem_filter]
  simp

theorem find_filter_keep (C : List Id) (x : Id) (hx : x ∉ C) : ∀ G : List Element,
    (G.filter (fun e => !C.contains e.id)).find? (·.id == x) = G.find? (·.id == x)
  | [] => rfl
  | e :: G => by
    have ih := find_filter_keep C x hx G
    rw [List.filter_cons]
    by_cases he : e.id = x
    · have hc : (!C.contains e.id) = true := by subst he; simpa using hx
      have hb : (e.id == x) = true := by simpa using he
      simp only [hc, ite_true, List.find?_cons, hb]
    · have hb : (e.id == x) = false := by simpa using he
      split <;> simp only [List.find?_cons, hb, ih]

theorem keep_find {c : Cand} (hs : Shp c) (hNl : ∀ e ∈ c.N, e.live = true) {x : Id} (hx : x ∉ c.C)
    {e : Element} (h : PS.find c.G x = some e) : PS.find c.P x = some e := by
  rw [P_eq hs hNl]
  unfold PS.find at *
  rw [List.find?_append, find_filter_keep _ _ hx, h]
  rfl

theorem keep_find_eq {c : Cand} (hs : Shp c) (hNl : ∀ e ∈ c.N, e.live = true) {x : Id} (hx : x ∉ c.C)
    (h : (PS.find c.G x).isSome = true) : PS.find c.P x = PS.find c.G x := by
  cases hf : PS.find c.G x with
  | none => simp [hf] at h
  | some e => exact keep_find hs hNl hx hf

theorem keep_typeOf {c : Cand} (hs : Shp c) (hNl : ∀ e ∈ c.N, e.live = true) {x : Id} (hx : x ∉ c.C)
    (h : (PS.find c.G x).isSome = true) : PS.typeOf c.P x = PS.typeOf c.G x := by
  unfold PS.typeOf; rw [keep_find_eq hs hNl hx h]

theorem isSome_find_of_typeOf {S : List Element} {x : Id} (h : (PS.typeOf S x).isSome = true) :
    (PS.find S x).isSome = true := by
  unfold PS.typeOf at h; cases hf : PS.find S x <;> simp_all

theorem isSome_find_of_isType {S : List Element} {x : Id} (h : PS.isType S x = true) :
    (PS.find S x).isSome = true := by
  unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn PS.typeOf at h
  cases hf : PS.find S x <;> simp_all

theorem mem_ids_of_find {S : List Element} {x : Id} (h : (PS.find S x).isSome = true) : x ∈ S.map (·.id) := by
  cases hf : PS.find S x with
  | none => simp [hf] at h
  | some e => exact List.mem_map.2 ⟨e, List.mem_of_find?_eq_some hf, PS.find_id hf⟩

/-! ## `sub_of` reachability -/

theorem descends_iff (S : List Element) (x y : Id) :
    PS.descends S x y = true ↔ Reach (PS.subOfEdges S) x y := by
  unfold PS.descends PS.supers
  rw [List.contains_iff_mem]
  exact mem_reachFrom_iff _ _ _ _ (by unfold PS.subOfEdges; exact Nat.succ_le_succ (List.length_filterMap_le _ _))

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

theorem mem_subOfEdges {S : List Element} {a b : Id} :
    (a, b) ∈ PS.subOfEdges S ↔ ∃ e ∈ S, e.type = P.sub_of ∧ e.link = some (a, .ref b) := by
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

section Step
variable {c : Cand} (hs : Shp c) (hNl : ∀ e ∈ c.N, e.live = true) (hN : ∀ e ∈ c.N, e ∈ Rules.N' c)
include hs hNl hN

/-- A `sub_of` edge present on one side of the delta only comes from a changed `sub_of` link. -/
theorem flip_changed {T r : Id} (h : PS.descends c.G T r ≠ PS.descends c.P T r) :
    ∃ s ∈ Rules.changedSubOf c, PS.descends c.G T (Rules.linkEnds s).1 = true ∧
      PS.descends c.P T (Rules.linkEnds s).1 = true := by
  cases hG : PS.descends c.G T r <;> cases hP : PS.descends c.P T r <;> rw [hG, hP] at h <;>
    simp only [ne_eq, not_true_eq_false] at h
  · rcases reach_split (Y := PS.subOfEdges c.G) ((descends_iff _ _ _).1 hP) with hy | ⟨a, b, h1, h2, h3, h4⟩
    · rw [← descends_iff, hG] at hy; cases hy
    · obtain ⟨e, he, het, hl⟩ := mem_subOfEdges.1 h1
      rcases (mem_P hs hNl).1 he with ⟨heG, -⟩ | heN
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
      · exact absurd (mem_subOfEdges.2 ⟨e, (mem_P hs hNl).2 (.inl ⟨he, hc⟩), het, hl⟩) h2

/-- A frozen family: a live type with an instance keeps its descent from `root`. -/
theorem frozen_keep {root T : Id} {inst : Id → Bool}
    (hF : ∀ s ∈ Rules.changedSubOf c, Rules.frozenBlockers c root inst s = [])
    (hT : T ∈ c.G.map (·.id)) (hi : inst T = true) :
    PS.descends c.G T root = PS.descends c.P T root := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨s, hs', h1, h2⟩ := flip_changed hs hNl hN hne
  have h := hF s hs'
  unfold Rules.frozenBlockers at h
  rw [List.filter_eq_nil_iff] at h
  have := h T ((mem_dedupIds _ _).2 hT)
  simp [h1, h2, hne, hi] at this

/-- The Membership family of the type of a kept link does not change. -/
theorem member_keep (hMT : Rules.MemberType c) {l : Element} (hl : l ∈ c.P) (hlk : l.isLink = true)
    (hT : (PS.find c.G l.type).isSome = true) :
    PS.isMembershipType c.P l.type = PS.isMembershipType c.G l.type := by
  unfold PS.isMembershipType
  exact (frozen_keep hs hNl hN (inst := fun T => c.P.any fun l => l.isLink && l.type == T) hMT
    (mem_ids_of_find hT) (List.any_eq_true.2 ⟨l, hl, by simp [hlk]⟩)).symm

/-- A kept context stays a context. -/
theorem ctx_keep (hCT : Rules.ContextType c) {x : Id} (hx : x ∉ c.C) (hfx : (PS.find c.G x).isSome = true)
    (htyp : ∀ e ∈ c.G, (PS.find c.G e.type).isSome = true) :
    PS.isContext c.P x = PS.isContext c.G x := by
  unfold PS.isContext PS.typeOf
  cases hf : PS.find c.G x with
  | none => simp [hf] at hfx
  | some e =>
    have heG : e ∈ c.G := List.mem_of_find?_eq_some hf
    have hfP := keep_find hs hNl hx hf
    simp only [hfP, Option.map_some]
    have heP : e ∈ c.P := List.mem_of_find?_eq_some hfP
    rw [← frozen_keep hs hNl hN (inst := fun T => c.P.any (·.type == T)) hCT
      (mem_ids_of_find (htyp e heG)) (List.any_eq_true.2 ⟨e, heP, by simp⟩)]

end Step

/-! ## What a successful commit gives -/

/-- Everything known about the candidate of a successful commit on a `WF` graph. -/
structure K (c : Cand) : Prop where
  shp : Shp c
  nl : ∀ e ∈ c.N, e.live = true
  nN : ∀ e ∈ c.N, e ∈ Rules.N' c
  all : Rules.AllHold c
  wf : WF c.H c.g
  cas : ∀ l ∈ c.G, l.id ∉ c.C → ∀ s o, l.link = some (s, o) →
    s ∉ c.C ∧ ∀ x, o = .ref x → x ∈ c.C → (l.type = P.domain ∨ l.type = P.range)
  tlt : c.g.lastTx < c.t
  ntx : ∀ e ∈ c.N, e.tx = ⟨c.t, none⟩

theorem pairwise_mem {α} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a
  | [], _, a, ha, _, _ => by simp at ha
  | x :: xs, h, a, ha, b, hb => by
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact .inl rfl
    · exact .inr (.inl (h.1 b hb))
    · exact .inr (.inr (h.1 a ha))
    · exact pairwise_mem h.2 a ha b hb

theorem shape_domain {S : List Element} {e : Element} {s x : Id} (h : shapeOk S e = true)
    (hl : e.link = some (s, .ref x)) (ht : e.type = P.domain ∨ e.type = P.range) : PS.isType S x = true := by
  unfold shapeOk at h
  rw [hl] at h
  rcases ht with ht | ht <;> simp [ht, P.domain, P.range, P.sub_of, P.refines, P.key, P.conforms_to,
    P.extends_] at h <;> exact h.2


/-! ### Key hash: the parts -/

/-- The three parts of `Rules.keyHashOk`. -/
def markedOkB (S : List Element) (e : Element) : Bool :=
  match e.link with
  | some _ => !PS.isMarkedLinkType S e.type || PS.isKeyLink S e
  | none => true

def countsOkB (S : List Element) (e : Element) : Bool :=
  (PS.marks S e.type).all fun L =>
    let n := (S.filter fun l => l.subject? == some e.id && l.type == L).length
    let (lo, hi) := markCard S e.type L
    decide (lo ≤ n) && match hi with | some h => decide (n ≤ h) | none => true

def idOkB (H : Bytes → Bytes) (S : List Element) (e : Element) : Bool :=
  if e.isAtom && !(PS.marks S e.type).isEmpty then
    e.valid == Interval.always &&
    e.id == contentId H e.home e.type (entriesF S (PS.marks S) (fun _ => true) (S.length + 1) e.id e.type)
  else if PS.isKeyLink S e then
    e.valid == Interval.always &&
    (match e.link with
      | some (s, _) => (match PS.find S s with | some se => se.home == e.home | none => false) &&
        e.id == keyLinkId H s (keyEntryOf S (PS.marks S) (fun _ => true) e)
      | none => false)
  else true

theorem keyHashOk_eq (H : Bytes → Bytes) (S : List Element) (e : Element) :
    Rules.keyHashOk H S e = (markedOkB S e && countsOkB S e && idOkB H S e) := rfl

section Keep
variable {c : Cand} (k : K c)
include k

theorem K.el {e : Element} (he : e ∈ c.G) : wfEl c.H c.g c.G e = true := k.wf.2.2.1 e he

theorem K.parts {e : Element} (he : e ∈ c.G) :
    Rules.malformedEl c.G e = false ∧ Rules.danglingOf c.G e = [] ∧ layerOk c.G e = true ∧
    homeOk c.G e = true ∧ Rules.exceeded c.g c.G e = [] ∧
    (isPreludeId e.id = true ∨ (((e.id.isReserved = false ∨ shipped.contains e = true) ∧
      (needsShape c.G e = true → shapeOk c.G e = true)) ∧
      (PS.isContentAddressed c.G e == e.id.isHashed) = true) ∧ Rules.keyHashOk c.H c.G e = true) := by
  have h := k.el he
  simp only [wfEl, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Live ids are unique in a `WF` graph. -/
theorem K.uniq {a b : Element} (ha : a ∈ c.G) (hb : b ∈ c.G) (hid : a.id = b.id) : a = b := by
  have hp := (pairwiseB_iff _ _).1 k.wf.2.1
  have ha' := List.mem_filter.1 ha
  have hb' := List.mem_filter.1 hb
  have hsa : a.tx.stop = none := by simpa [Element.live, Interval.isOpen] using ha'.2
  have hsb : b.tx.stop = none := by simpa [Element.live, Interval.isOpen] using hb'.2
  rcases pairwise_mem (R := fun a b => disjointTx a b = true) hp a ha'.1 b hb'.1 with h | h | h
  · exact h
  · simp [disjointTx, hid, hsa, hsb] at h
  · simp [disjointTx, hid, hsa, hsb] at h

theorem K.find_self {e : Element} (he : e ∈ c.G) : PS.find c.G e.id = some e :=
  find_of_mem_unique _ e he fun _ h' hid => k.uniq h' he hid

omit k in
theorem K.find_mem {x : Id} {e : Element} (h : PS.find c.G x = some e) : e ∈ c.G ∧ e.id = x :=
  ⟨List.mem_of_find?_eq_some h, PS.find_id h⟩

theorem K.typeKind {e : Element} (he : e ∈ c.G) :
    (if e.isAtom then PS.isAtomType c.G e.type else PS.isLinkType c.G e.type) = true := by
  obtain ⟨l, -, h, -⟩ := (layer_check_iff _ _).1 (k.parts he).2.2.1
  exact h

theorem K.isType {e : Element} (he : e ∈ c.G) : PS.isType c.G e.type = true := by
  have h := k.typeKind he
  unfold PS.isType
  split at h <;> simp [h]

theorem K.type_found {e : Element} (he : e ∈ c.G) : (PS.find c.G e.type).isSome = true :=
  isSome_find_of_isType (k.isType he)

theorem K.type_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) : e.type ∉ c.C := fun hT =>
  hC (k.all.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e.type hT (k.isType he) e he (.inl rfl))

theorem K.home_ctx {e : Element} (he : e ∈ c.G) : PS.isContext c.G e.home = true := by
  have h := (k.parts he).2.2.2.1
  simp only [homeOk, Bool.and_eq_true] at h; exact h.1

theorem K.home_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) : e.home ∉ c.C := by
  intro hH
  by_cases hid : e.id = e.home
  · exact hC (hid ▸ hH)
  · exact hC (k.all.2.2.2.2.2.2.2.2.2.1 e.home hH (k.home_ctx he) e he rfl hid)

theorem K.has_keep {x : Id} (hx : x ∉ c.C) (h : PS.has c.G x = true) : PS.has c.P x = true := by
  obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 h
  have hyx' : y.id = x := by simpa using hyx
  exact List.any_eq_true.2 ⟨y, (mem_P k.shp k.nl).2 (.inl ⟨hy, hyx' ▸ hx⟩), hyx⟩

theorem K.find_some_of_has {x : Id} (h : PS.has c.G x = true) : (PS.find c.G x).isSome = true := by
  obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 h
  have hyx' : y.id = x := by simpa using hyx
  rw [← hyx', k.find_self hy]; rfl

theorem K.memP {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) : e ∈ c.P :=
  (mem_P k.shp k.nl).2 (.inl ⟨he, hC⟩)

theorem K.prelude_el {e : Element} (he : e ∈ c.G) (hp : isPreludeId e.id = true) : e ∈ prelude := by
  unfold isPreludeId preludeIds at hp
  obtain ⟨p, hp', hpid⟩ := List.mem_map.1 (List.contains_iff_mem.1 hp)
  have hpl : p.live = true := by
    have : ∀ q ∈ prelude, q.live = true := by decide
    exact this p hp'
  have hpG : p ∈ c.G := List.mem_filter.2 ⟨k.wf.1 p hp', hpl⟩
  rw [k.uniq he hpG hpid.symm]; exact hp'

/-- The object of a kept link is kept. -/
theorem K.obj_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) {s x : Id} (hl : e.link = some (s, .ref x)) :
    x ∉ c.C := by
  intro hx
  have hdr := (k.cas e he hC s _ hl).2 x rfl hx
  rcases (k.parts he).2.2.2.2.2 with hp | ⟨⟨⟨-, hsh⟩, -⟩, -⟩
  · have hpe := k.prelude_el he hp
    have : ∀ q ∈ prelude, q.type ≠ P.domain ∧ q.type ≠ P.range := by decide
    rcases hdr with h | h
    · exact (this e hpe).1 h
    · exact (this e hpe).2 h
  · have hns : needsShape c.G e = true := by
      have hlk : e.isLink = true := by simp [Element.isLink, hl]
      rcases hdr with h | h <;> simp [needsShape, hlk, h, preludeLinkTypes]
    have hx' := shape_domain (hsh hns) hl hdr
    exact hC (k.all.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx hx' e he (.inr ⟨hdr, by simp [Element.object?, hl]⟩))

/-! ### Malformed -/

theorem K.malformed_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) :
    Rules.malformedEl c.P e = false := by
  have hG := (k.parts he).1
  have hmt : e.isLink = true → PS.isMembershipType c.P e.type = PS.isMembershipType c.G e.type := fun hl =>
    member_keep k.shp k.nl k.nN k.all.2.2.2.2.2.2.2.2.2.2.1 (k.memP he hC) hl (k.type_found he)
  unfold Rules.malformedEl at hG ⊢
  cases hl : e.link with
  | none => simpa [hl] using hG
  | some p =>
    obtain ⟨s, o⟩ := p
    cases o with
    | ref x => simpa [hl] using hG
    | val v =>
      rw [hmt (by simp [Element.isLink, hl])]
      simpa [hl] using hG

/-! ### Dangling references -/

theorem K.chainAtom_keep : ∀ n x, x ∉ c.C → Rules.chainAtom c.G n x = true → Rules.chainAtom c.P n x = true
  | 0, _, _, h => by simp [Rules.chainAtom] at h
  | n + 1, x, hx, h => by
    simp only [Rules.chainAtom] at h ⊢
    cases hf : PS.find c.G x with
    | none => rw [hf] at h; cases h
    | some y =>
      rw [hf] at h
      rw [keep_find k.shp k.nl hx hf]
      simp only at h ⊢
      obtain ⟨hy, hyx⟩ := K.find_mem hf
      cases hl : y.link with
      | none => rfl
      | some p =>
        obtain ⟨s, o⟩ := p
        simp only [hl] at h ⊢
        exact K.chainAtom_keep n s (k.cas y hy (hyx ▸ hx) s o hl).1 h

theorem K.named_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) :
    e.type ∉ c.C ∧ e.home ∉ c.C ∧ ∀ s o, e.link = some (s, o) → s ∉ c.C ∧ ∀ x, o = .ref x → x ∉ c.C :=
  ⟨k.type_keep he hC, k.home_keep he hC, fun s o hl =>
    ⟨(k.cas e he hC s o hl).1, fun x hx => k.obj_keep he hC (hx ▸ hl)⟩⟩

theorem K.dangling_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) : Rules.danglingOf c.P e = [] := by
  have hG := (k.parts he).2.1
  obtain ⟨hT, hH, hL⟩ := k.named_keep he hC
  have hchain : ∀ s, s ∉ c.C → Rules.chainAtom c.G (c.G.length + 1) s = true →
      Rules.chainAtom c.P (c.P.length + 1) s = true := fun s hs h =>
    Walk.chainAtom_fuel (k.chainAtom_keep _ s hs h)
  have hmiss : ∀ L : List Id, (∀ a ∈ L, a ∉ c.C) → L.filter (fun x => !PS.has c.G x) = [] →
      L.filter (fun x => !PS.has c.P x) = [] := by
    intro L hL hm
    rw [List.filter_eq_nil_iff] at hm ⊢
    intro a ha
    have h1 : PS.has c.G a = true := by simpa using hm a ha
    simpa using k.has_keep (hL a ha) h1
  cases hl : e.link with
  | none =>
    simp only [Rules.danglingOf, hl, List.append_nil] at hG ⊢
    exact hmiss _ (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption) hG
  | some p =>
    obtain ⟨s, o⟩ := p
    obtain ⟨hs, hx⟩ := hL s o hl
    have hc : ∀ L : List Id, s ∈ L → L.filter (fun x => !PS.has c.G x) ++
        (if PS.has c.G s && !Rules.chainAtom c.G (c.G.length + 1) s then [s] else []) = [] →
        (∀ a ∈ L, a ∉ c.C) →
        L.filter (fun x => !PS.has c.P x) ++
        (if PS.has c.P s && !Rules.chainAtom c.P (c.P.length + 1) s then [s] else []) = [] := by
      intro L hsL h hL
      rw [List.append_eq_nil_iff] at h ⊢
      refine ⟨hmiss L hL h.1, ?_⟩
      have h2 := h.2
      by_cases hhs : PS.has c.G s = true
      · have hca : Rules.chainAtom c.G (c.G.length + 1) s = true := by
          revert h2; cases Rules.chainAtom c.G (c.G.length + 1) s <;> simp [hhs]
        simp [hchain s hs hca]
      · exact absurd (by simpa using (List.filter_eq_nil_iff.1 h.1) s hsL) hhs
    cases o with
    | ref x =>
      simp only [Rules.danglingOf, hl] at hG ⊢
      exact hc _ (by simp) hG (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl <;> first | assumption | exact hx _ rfl)
    | val v =>
      simp only [Rules.danglingOf, hl] at hG ⊢
      exact hc _ (by simp) hG (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> assumption)

/-! ### Layers -/

theorem K.layerF_keep : ∀ n (e : Element) l, e ∈ c.G → e.id ∉ c.C → layerF c.G n e = some l →
    layerF c.P n e = some l
  | 0, _, _, _, _, h => by simp [layerF] at h
  | n + 1, e, l, he, hC, h => by
    simp only [layerF] at h ⊢
    by_cases hp : isPreludeId e.id = true
    · simpa [hp] using h
    · simp only [hp, Bool.false_eq_true, ite_false] at h ⊢
      cases hl : e.link with
      | some p =>
        obtain ⟨s, o⟩ := p
        rw [hl] at h; simp only at h ⊢
        have hs := (k.cas e he hC s o hl).1
        cases hf : PS.find c.G s with
        | none => rw [hf] at h; cases h
        | some se =>
          rw [hf] at h; simp only at h
          rw [keep_find k.shp k.nl hs hf]; simp only
          obtain ⟨hse, hsid⟩ := K.find_mem hf
          exact K.layerF_keep n se l hse (hsid ▸ hs) h
      | none =>
        rw [hl] at h; simp only [List.contains_iff_mem] at h ⊢
        by_cases h1 : e.type ∈ schemaTypes
        · simpa [h1] using h
        · by_cases h2 : e.type ∈ dataTypes
          · simpa [h1, h2] using h
          · simp only [h1, h2, ite_false] at h ⊢
            have hT := k.type_keep he hC
            cases hf : PS.find c.G e.type with
            | none => rw [hf] at h; cases h
            | some te =>
              rw [hf] at h; simp only at h
              rw [keep_find k.shp k.nl hT hf]; simp only
              obtain ⟨hte, htid⟩ := K.find_mem hf
              split at h
              · rename_i hs
                have h3 := K.layerF_keep n te _ hte (htid ▸ hT) (by simpa using hs)
                simp [h3] at h ⊢; exact h
              · cases h

theorem K.layer_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) {l : Layer} (h : layer c.G e = some l) :
    layer c.P e = some l :=
  Walk.layerF_fuel (k.memP he hC) (k.layerF_keep _ e l he hC h)

theorem K.layerOk_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) : layerOk c.P e = true := by
  obtain ⟨l, hl, hkind, hrank⟩ := (layer_check_iff _ _).1 (k.parts he).2.2.1
  have hT := k.type_keep he hC
  have hty := keep_typeOf k.shp k.nl hT (k.type_found he)
  refine (layer_check_iff _ _).2 ⟨l, k.layer_keep he hC hl, ?_, ?_⟩
  · unfold PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn at hkind ⊢
    rw [hty]; exact hkind
  · rcases hrank with h | ⟨te, lt, hf, hlt, hr⟩
    · exact .inl h
    · obtain ⟨hte, htid⟩ := K.find_mem hf
      exact .inr ⟨te, lt, keep_find k.shp k.nl hT hf, k.layer_keep hte (htid ▸ hT) hlt, hr⟩

/-! ### Home -/

theorem K.homeReach_keep : ∀ n x, x ∉ c.C → homeReach c.G n x = true → homeReach c.P n x = true
  | 0, _, _, h => by simp [homeReach] at h
  | n + 1, x, hx, h => by
    simp only [homeReach] at h ⊢
    by_cases hr : (x == P.Root) = true
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
      cases hf : PS.find c.G x with
      | none => rw [hf] at h; cases h
      | some y =>
        rw [hf] at h
        rw [keep_find k.shp k.nl hx hf]; simp only at h ⊢
        obtain ⟨hy, hyx⟩ := K.find_mem hf
        exact K.homeReach_keep n y.home (k.home_keep hy (hyx ▸ hx)) h

theorem K.homeOk_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) : homeOk c.P e = true := by
  have hG := (k.parts he).2.2.2.1
  simp only [homeOk, Bool.and_eq_true] at hG ⊢
  have hH := k.home_keep he hC
  have hfH : (PS.find c.G e.home).isSome = true := by
    have := hG.1; unfold PS.isContext at this
    exact isSome_find_of_typeOf (by cases h : PS.typeOf c.G e.home <;> simp_all)
  refine ⟨?_, Walk.homeReach_fuel (k.homeReach_keep _ _ hH hG.2)⟩
  rw [ctx_keep k.shp k.nl k.nN k.all.2.2.2.2.2.2.2.2.2.2.2.1 hH hfH (fun e he => k.type_found he)]
  exact hG.1

/-! ### Key marks of instantiated types -/

omit k in
theorem marks_append (A B : List Element) (T : Id) : PS.marks (A ++ B) T = PS.marks A T ++ PS.marks B T := by
  unfold PS.marks; exact List.filterMap_append

omit k in
theorem marks_single_nil {a : Element} {T : Id} (h : ¬(a.type = P.key ∧ ∃ l, a.link = some (T, .ref l))) :
    PS.marks [a] T = [] := by
  unfold PS.marks
  simp only [List.filterMap_cons, List.filterMap_nil]
  by_cases hk : a.type = P.key
  · cases hl : a.link with
    | none => simp [hk, hl]
    | some p =>
      obtain ⟨s, o⟩ := p
      cases o with
      | val v => simp [hk, hl]
      | ref l =>
        by_cases hs : s = T
        · exact absurd ⟨hk, l, by rw [hl, hs]⟩ h
        · simp [hk, hl, hs]
  · simp [hk]

omit k in
theorem marks_nil_of {T : Id} : ∀ L : List Element, (∀ a ∈ L, ¬(a.type = P.key ∧ ∃ l, a.link = some (T, .ref l))) →
    PS.marks L T = []
  | [], _ => rfl
  | a :: L, h => by
    rw [show a :: L = [a] ++ L from rfl, marks_append, marks_single_nil (h a (by simp)),
      marks_nil_of L fun b hb => h b (by simp [hb])]
    rfl

omit k in
theorem marks_filter {T : Id} (q : Element → Bool) : ∀ L : List Element,
    (∀ a ∈ L, q a = false → ¬(a.type = P.key ∧ ∃ l, a.link = some (T, .ref l))) →
    PS.marks (L.filter q) T = PS.marks L T
  | [], _ => rfl
  | a :: L, h => by
    have ih := marks_filter q L fun b hb => h b (by simp [hb])
    rw [List.filter_cons, show a :: L = [a] ++ L from rfl, marks_append]
    cases hq : q a
    · simp only [Bool.false_eq_true, ite_false]
      rw [ih, marks_single_nil (h a (by simp) hq)]; rfl
    · simp only [ite_true]
      rw [show a :: List.filter q L = [a] ++ List.filter q L from rfl, marks_append, ih]

omit k in
theorem markedType_key {S : List Element} {e : Element} {T l : Id} (ht : e.type = P.key)
    (hl : e.link = some (T, .ref l)) : Rules.markedType S e = some T := by
  simp [Rules.markedType, ht, Element.subject?, hl]

/-- The key marks of a type with an instance in some version do not change. -/
theorem K.marks_keep {T : Id} (hT : c.g.any (·.type == T) = true) : PS.marks c.P T = PS.marks c.G T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hKM, -⟩ := k.all
  have hblk : ∀ e b, Rules.markBlocked c e b T = true := by
    intro e b; simp [Rules.markBlocked, hT]
  rw [P_eq k.shp k.nl, marks_append,
    marks_nil_of c.N (fun e he ⟨ht, l, hl⟩ => by
      have := hKM.1 e (k.nN e he) T (markedType_key ht hl)
      rw [hblk] at this; cases this), List.append_nil]
  apply marks_filter
  intro e he hq ⟨ht, l, hl⟩
  have hc : e.id ∈ c.C := by simpa using hq
  have := hKM.2 e he hc T (markedType_key ht hl)
  rw [hblk] at this; cases this

omit k in
theorem K.instance_any {x : Id} {se : Element} (hf : PS.find c.G x = some se) : c.g.any (·.type == se.type) = true :=
  List.any_eq_true.2 ⟨se, (List.mem_filter.1 (K.find_mem hf).1).1, by simp⟩

theorem K.isKeyLink_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) :
    PS.isKeyLink c.P e = PS.isKeyLink c.G e := by
  unfold PS.isKeyLink
  cases hl : e.link with
  | none => rfl
  | some p =>
    obtain ⟨s, o⟩ := p
    simp only
    have hs := (k.cas e he hC s o hl).1
    have hhas : PS.has c.G s = true := by
      have hG := (k.parts he).2.1
      unfold Rules.danglingOf at hG
      rw [hl] at hG
      cases o <;> simp_all
    have hfs := k.find_some_of_has hhas
    rw [keep_typeOf k.shp k.nl hs hfs]
    unfold PS.typeOf
    cases hf : PS.find c.G s with
    | none => rfl
    | some se => simp only [Option.map_some]; rw [k.marks_keep (K.instance_any hf)]

theorem K.contentAddressed_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) :
    PS.isContentAddressed c.P e = PS.isContentAddressed c.G e := by
  unfold PS.isContentAddressed
  rw [k.isKeyLink_keep he hC,
    k.marks_keep (List.any_eq_true.2 ⟨e, (List.mem_filter.1 he).1, by simp⟩)]

/-! ### Containment -/

theorem K.versionAt_keep {x : Id} (hx : x ∉ c.C) {t0 : Timestamp} (ht : t0 < c.t) :
    Rules.versionAt c.post x t0 = Rules.versionAt c.g x t0 := by
  unfold Rules.versionAt
  rw [k.shp, List.find?_append, List.find?_map]
  have hfun : ((fun v => v.id == x && v.tx.contains t0) ∘ closeAt c.C c.t) =
      (fun v => v.id == x && v.tx.contains t0) := by
    funext v
    simp only [Function.comp]
    by_cases hv : v.id = x
    · have : closeAt c.C c.t v = v := by unfold closeAt; simp [hv, hx]
      rw [this]
    · have : (closeAt c.C c.t v).id = v.id := by unfold closeAt; split <;> rfl
      have hb : (v.id == x) = false := by simpa using hv
      rw [this, hb]; rfl
  rw [hfun]
  cases hf : c.g.find? (fun v => v.id == x && v.tx.contains t0) with
  | some v =>
    have hv : v.id = x := by have := List.find?_some hf; simp at this; exact this.1
    have : closeAt c.C c.t v = v := by unfold closeAt; simp [hv, hx]
    simp [this]
  | none =>
    simp only [Option.map_none, Option.none_or]
    rw [List.find?_eq_none]
    intro n hn
    simp [k.ntx n hn, Interval.contains]; omega

theorem K.exceeded_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) :
    Rules.exceeded c.post c.P e = Rules.exceeded c.g c.G e := by
  have hst : e.tx.start < c.t := Int.lt_of_le_of_lt (le_lastTx (List.mem_filter.1 he).1).1 k.tlt
  unfold Rules.exceeded
  cases hl : e.link with
  | none => rfl
  | some p =>
    obtain ⟨s, o⟩ := p
    obtain ⟨hs, hx⟩ := (k.named_keep he hC).2.2 s o hl
    simp only [k.versionAt_keep hs hst, k.isKeyLink_keep he hC]
    cases o with
    | val v => rfl
    | ref x => simp only [k.versionAt_keep (hx x rfl) hst]

/-! ### Shapes -/

theorem K.prelude_find {q : Element} (hq : q ∈ prelude) : PS.find c.G q.id = some q := by
  have hql : q.live = true := by
    have : ∀ q ∈ prelude, q.live = true := by decide
    exact this q hq
  exact k.find_self (List.mem_filter.2 ⟨k.wf.1 q hq, hql⟩)

theorem K.isAtomType_of_prelude {b : Id} (hb : b = P.Context ∨ b = P.LinkType) : PS.isAtomType c.G b = true := by
  rcases hb with rfl | rfl
  · have hq : preludeAtom P.Context P.Type_ ∈ prelude := by decide
    have := k.prelude_find hq
    simp only [PS.isAtomType, PS.typeIs, PS.typeOf] at this ⊢
    rw [show P.Context = (preludeAtom P.Context P.Type_).id from rfl, this]; rfl
  · have hq : preludeAtom P.LinkType P.Type_ ∈ prelude := by decide
    have := k.prelude_find hq
    simp only [PS.isAtomType, PS.typeIs, PS.typeOf] at this ⊢
    rw [show P.LinkType = (preludeAtom P.LinkType P.Type_).id from rfl, this]; rfl

omit k in
theorem atom_not_link {S : List Element} {a : Id} (h : PS.isAtomType S a = true) : PS.isLinkType S a = false := by
  unfold PS.isAtomType PS.typeIs at h
  unfold PS.isLinkType PS.typeIn
  have : PS.typeOf S a = some P.Type_ := by simpa using h
  rw [this]; decide

/-- In a `WF` graph no Atom type descends from `Membership`. -/
theorem K.atom_not_member {t : Id} (h : PS.isAtomType c.G t = true) : PS.isMembershipType c.G t = false := by
  cases hm : PS.isMembershipType c.G t
  · rfl
  · exfalso
    unfold PS.isMembershipType at hm
    have hr := (descends_iff _ _ _).1 hm
    have hall : ∀ y, Reach (PS.subOfEdges c.G) t y → PS.isAtomType c.G y = true := by
      intro y hy
      induction hy with
      | refl => exact h
      | @step a b _ hab ih =>
        obtain ⟨l, hl, hlt, hlk⟩ := mem_subOfEdges.1 hab
        rcases (k.parts hl).2.2.2.2.2 with hp | ⟨⟨⟨-, hsh⟩, -⟩, -⟩
        · have hlp := k.prelude_el hl hp
          have hpre : ∀ p ∈ prelude, p.type = P.sub_of →
              p.link.map (·.2) = some (.ref P.Context) ∨ p.link.map (·.2) = some (.ref P.LinkType) := by decide
          apply k.isAtomType_of_prelude
          rcases hpre l hlp hlt with h1 | h1 <;> rw [hlk] at h1 <;> simp at h1 <;> simp [h1]
        · have hns : needsShape c.G l = true := by
            simp [needsShape, Element.isLink, hlk, hlt, preludeLinkTypes]
          have hs := hsh hns
          simp only [shapeOk, hlk, hlt, beq_self_eq_true, ite_true, Bool.and_eq_true] at hs
          have hk := hs.2.1
          simp only [sameKind, ih, atom_not_link ih, Bool.true_and, Bool.false_and, Bool.or_false] at hk
          exact hk
    have hM := hall _ hr
    have hq : preludeAtom P.Membership P.LinkType ∈ prelude := by decide
    have := k.prelude_find hq
    simp only [PS.isAtomType, PS.typeIs, PS.typeOf] at hM
    rw [show P.Membership = (preludeAtom P.Membership P.LinkType).id from rfl, this] at hM
    simp [preludeAtom] at hM
    exact absurd hM (by decide)

theorem K.link_has {e : Element} (he : e ∈ c.G) {s : Id} {o : Term} (hl : e.link = some (s, o)) :
    PS.has c.G s = true ∧ ∀ x, o = .ref x → PS.has c.G x = true := by
  have hG := (k.parts he).2.1
  unfold Rules.danglingOf at hG
  rw [hl] at hG
  cases o with
  | ref x =>
    simp only [List.append_eq_nil_iff, List.filter_eq_nil_iff] at hG
    exact ⟨by simpa using hG.1 s (by simp), fun y hy => by injection hy with hy; subst hy; simpa using hG.1 x (by simp)⟩
  | val v =>
    simp only [List.append_eq_nil_iff, List.filter_eq_nil_iff] at hG
    exact ⟨by simpa using hG.1 s (by simp), fun y hy => by cases hy⟩

theorem K.needsShape_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) :
    needsShape c.P e = needsShape c.G e := by
  unfold needsShape
  cases hlk : e.isLink
  · rfl
  · have e4 := member_keep k.shp k.nl k.nN k.all.2.2.2.2.2.2.2.2.2.2.1 (k.memP he hC) hlk (k.type_found he)
    have e5 := keep_typeOf k.shp k.nl (k.type_keep he hC) (k.type_found he)
    simp only [PS.typeIs, e4, e5]

theorem K.shape_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) (hG : shapeOk c.G e = true) :
    shapeOk c.P e = true := by
  cases hl : e.link with
  | none => simp [shapeOk, hl]
  | some p =>
    obtain ⟨s, o⟩ := p
    have hlk : e.isLink = true := by simp [Element.isLink, hl]
    obtain ⟨hs, hx⟩ := (k.named_keep he hC).2.2 s o hl
    obtain ⟨hhs, hhx⟩ := k.link_has he hl
    have hfs := k.find_some_of_has hhs
    have e1 := keep_find_eq k.shp k.nl hs hfs
    have e2 := keep_typeOf k.shp k.nl hs hfs
    have e3 := ctx_keep k.shp k.nl k.nN k.all.2.2.2.2.2.2.2.2.2.2.2.1 hs hfs (fun e he => k.type_found he)
    have e4 := member_keep k.shp k.nl k.nN k.all.2.2.2.2.2.2.2.2.2.2.1 (k.memP he hC) hlk (k.type_found he)
    have e5 := keep_typeOf k.shp k.nl (k.type_keep he hC) (k.type_found he)
    -- the Membership family of the subject's type, read by the `card` case
    have hcard : ∀ t, PS.typeOf c.G s = some t → PS.isMembershipType c.G t = true →
        PS.isMembershipType c.P t = true := by
      intro t ht hm
      unfold PS.typeOf at ht
      cases hf : PS.find c.G s with
      | none => rw [hf] at ht; cases ht
      | some se =>
        rw [hf] at ht; simp only [Option.map_some, Option.some.injEq] at ht; subst ht
        obtain ⟨hse, hsid⟩ := K.find_mem hf
        cases hsl : se.isLink
        · have hat : se.isAtom = true := by rw [Element.isAtom_xor_isLink, hsl]; rfl
          have := k.typeKind hse
          simp only [hat, ite_true] at this
          rw [k.atom_not_member this] at hm; cases hm
        · rw [member_keep k.shp k.nl k.nN k.all.2.2.2.2.2.2.2.2.2.2.1 (k.memP hse (hsid ▸ hs)) hsl
            (k.type_found hse)]
          exact hm
    cases o with
    | val v =>
      simp only [shapeOk, hl, PS.isType, PS.isAtomType, PS.isLinkType, PS.typeIs, PS.typeIn, sameKind,
        PS.isAtomId, e1, e2, e3, e4, e5] at hG ⊢
      by_cases hcd : e.type = P.card
      · simp only [hcd] at hG ⊢
        revert hG
        cases ht : PS.typeOf c.G s with
        | none => simp
        | some t =>
          have := hcard t ht
          cases hm : PS.isMembershipType c.G t <;> cases hm' : PS.isMembershipType c.P t <;> simp_all
      · have hcd' : (e.type == P.card) = false := by simpa using hcd
        simp only [hcd'] at hG ⊢
        exact hG
    | ref x =>
      have hfx := k.find_some_of_has (hhx x rfl)
      have e6 := keep_find_eq k.shp k.nl (hx x rfl) hfx
      have e7 := keep_typeOf k.shp k.nl (hx x rfl) hfx
      simp only [shapeOk, hl, PS.isType, PS.isAtomType, PS.isLinkType, PS.typeIs, PS.typeIn, sameKind,
        PS.isAtomId, e1, e2, e3, e4, e5, e6, e7] at hG ⊢
      by_cases hcd : e.type = P.card
      · simp only [hcd] at hG ⊢
        revert hG
        cases ht : PS.typeOf c.G s with
        | none => simp
        | some t =>
          have := hcard t ht
          cases hm : PS.isMembershipType c.G t <;> cases hm' : PS.isMembershipType c.P t <;> simp_all
      · have hcd' : (e.type == P.card) = false := by simpa using hcd
        simp only [hcd'] at hG ⊢
        exact hG

/-! ### Key hash: marks and counts -/

theorem K.filter_keep (p : Element → Bool) (hN : ∀ n ∈ c.N, p n = false)
    (hC : ∀ y ∈ c.G, y.id ∈ c.C → p y = false) : c.P.filter p = c.G.filter p := by
  have h1 : c.N.filter p = [] := List.filter_eq_nil_iff.2 (fun n hn h => by rw [hN n hn] at h; cases h)
  rw [P_eq k.shp k.nl, List.filter_append, h1, List.append_nil, List.filter_filter]
  apply List.filter_congr
  intro y hy
  cases hq : c.C.contains y.id
  · simp
  · simp [hC y hy (by simpa using hq)]

omit k in
theorem find?_filter_skip {α} (p q : α → Bool) : ∀ l : List α, (∀ y ∈ l, q y = false → p y = false) →
    (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | a :: l, h => by
    have ih := find?_filter_skip p q l fun y hy => h y (by simp [hy])
    rw [List.filter_cons]
    cases hq : q a
    · simp only [Bool.false_eq_true, ite_false, List.find?_cons, h a (by simp) hq, ih]
    · simp only [ite_true, List.find?_cons, ih]

theorem K.find?_keep (p : Element → Bool) (hN : ∀ n ∈ c.N, p n = false)
    (hC : ∀ y ∈ c.G, y.id ∈ c.C → p y = false) : c.P.find? p = c.G.find? p := by
  have h1 : c.N.find? p = none := List.find?_eq_none.2 (fun n hn h => by rw [hN n hn] at h; cases h)
  rw [P_eq k.shp k.nl, List.find?_append,
    find?_filter_skip p _ _ (fun y hy hq => hC y hy (by simpa using hq)), h1]
  simp

theorem K.find_P_self {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) : PS.find c.P e.id = some e :=
  keep_find k.shp k.nl hC (k.find_self he)

theorem K.markedOk_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) (hG : markedOkB c.G e = true) :
    markedOkB c.P e = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hKM, -⟩ := k.all
  unfold markedOkB at hG ⊢
  cases hl : e.link with
  | none => rfl
  | some p =>
    rw [hl] at hG; simp only at hG ⊢
    rw [k.isKeyLink_keep he hC]
    cases hkG : PS.isKeyLink c.G e
    · simp only [hkG, Bool.or_false, Bool.not_eq_true'] at hG ⊢
      unfold PS.isMarkedLinkType at hG ⊢
      rw [P_eq k.shp k.nl, List.any_append]
      simp only [Bool.or_eq_false_iff]
      refine ⟨?_, ?_⟩
      · rw [List.any_eq_false] at hG ⊢
        intro y hy; exact hG y (List.mem_filter.1 hy).1
      · rw [List.any_eq_false]
        intro n hn hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        obtain ⟨ht, hb⟩ := hb
        split at hb
        · rename_i a x hnl
          have hx : x = e.type := by simpa using hb
          subst hx
          have hmb := hKM.1 n (k.nN n hn) a (markedType_key ht hnl)
          have hany : c.P.any (fun x => x.isLink && x.type == e.type && !PS.isKeyLink c.P x) = true :=
            List.any_eq_true.2 ⟨e, k.memP he hC, by simp [Element.isLink, hl, k.isKeyLink_keep he hC, hkG]⟩
          have : Rules.markBlocked c n true a = true := by simp [Rules.markBlocked, ht, hnl, hany]
          rw [this] at hmb; cases hmb
        · cases hb
    · simp

theorem K.markCard_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) (L : Id) :
    markCard c.P e.type L = markCard c.G e.type L := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hKM, -⟩ := k.all
  have hinst : c.g.any (·.type == e.type) = true := List.any_eq_true.2 ⟨e, (List.mem_filter.1 he).1, by simp⟩
  have hblk : ∀ y b, Rules.markBlocked c y b e.type = true := by intro y b; simp [Rules.markBlocked, hinst]
  have hk : c.P.find? (fun y => y.type == P.key && y.link == some (e.type, .ref L)) =
      c.G.find? (fun y => y.type == P.key && y.link == some (e.type, .ref L)) := by
    apply k.find?_keep
    · intro n hn; refine Classical.byContradiction fun h => ?_
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
      have := hKM.1 n (k.nN n hn) _ (markedType_key h.1 h.2); rw [hblk] at this; cases this
    · intro y hy hyc; refine Classical.byContradiction fun h => ?_
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
      have := hKM.2 y hy hyc _ (markedType_key h.1 h.2); rw [hblk] at this; cases this
  unfold markCard
  simp only
  rw [hk]
  cases hf : c.G.find? (fun y => y.type == P.key && y.link == some (e.type, .ref L)) with
  | none => rfl
  | some kk =>
    simp only
    have hkk := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hkk
    have hkG : kk ∈ c.G := List.mem_of_find?_eq_some hf
    have hkC : kk.id ∉ c.C := fun hc => by
      have := hKM.2 kk hkG hc _ (markedType_key hkk.1 hkk.2); rw [hblk] at this; cases this
    have hfP := k.find_P_self hkG hkC
    have hfG := k.find_self hkG
    have hmt : ∀ S : List Element, PS.find S kk.id = some kk → ∀ y : Element, y.type = P.card →
        y.subject? = some kk.id → Rules.markedType S y = some e.type := by
      intro S hS y hyt hys
      have hne : (P.card == P.key) = false := by decide
      simp only [Rules.markedType, hyt, hne, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, hys, hS,
        hkk.1]
      simp [Element.subject?, hkk.2]
    rw [k.find?_keep]
    · intro n hn; refine Classical.byContradiction fun h => ?_
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
      have := hKM.1 n (k.nN n hn) _ (hmt _ hfP n h.1 h.2); rw [hblk] at this; cases this
    · intro y hy hyc; refine Classical.byContradiction fun h => ?_
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
      have := hKM.2 y hy hyc _ (hmt _ hfG y h.1 h.2); rw [hblk] at this; cases this

theorem K.countsOk_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) (hG : countsOkB c.G e = true) :
    countsOkB c.P e = true := by
  obtain ⟨-, hM, hD, -, -, -, -, -, -, -, -, -, -, -, -, -, hKS, -, hDup, -⟩ := k.all
  have hinst : c.g.any (·.type == e.type) = true := List.any_eq_true.2 ⟨e, (List.mem_filter.1 he).1, by simp⟩
  have hmk := k.marks_keep hinst
  unfold countsOkB at hG ⊢
  rw [hmk]
  rw [List.all_eq_true] at hG ⊢
  intro L hL
  have hty : ∀ S : List Element, PS.find S e.id = some e → ∀ y : Element, y.subject? = some e.id →
      y.type = L → PS.marks S e.type = PS.marks c.G e.type → PS.isKeyLink S y = true := by
    intro S hS y hys hyt hm
    unfold PS.isKeyLink
    cases hyl : y.link with
    | none => simp [Element.subject?, hyl] at hys
    | some p =>
      obtain ⟨a, o⟩ := p
      have ha : a = e.id := by simpa [Element.subject?, hyl] using hys
      subst ha
      simp [PS.typeOf, hS, hm, hyt, List.contains_iff_mem, hL]
  have hf : c.P.filter (fun l => l.subject? == some e.id && l.type == L) =
      c.G.filter (fun l => l.subject? == some e.id && l.type == L) := by
    apply k.filter_keep
    · intro n hn; refine Classical.byContradiction fun h => ?_
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
      have hkl := hty c.P (k.find_P_self he hC) n h.1 h.2 hmk
      have hnI := hKS.1 n (k.nN n hn) hkl e.id h.1
      obtain ⟨m, hm, hmid⟩ := List.mem_map.1 hnI
      have hN' := N_eq_N' hM hD
      have := (hDup e.id ((mem_dedupIds _ _).2 (by rw [hN']; exact List.mem_map.2 ⟨m, hm, hmid⟩))).1
        (List.any_eq_true.2 ⟨e, (List.mem_filter.1 he).1, by simp [(List.mem_filter.1 he).2]⟩)
      exact hC this
    · intro y hy hyc; refine Classical.byContradiction fun h => ?_
      simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
      exact hC (hKS.2 y hy hyc (hty c.G (k.find_self he) y h.1 h.2 rfl) e.id h.1)
  have := hG L hL
  simp only at this ⊢
  rw [hf, k.markCard_keep he hC]
  exact this

/-! ### Every element rule but the key-hash ids -/

/-- A kept live element satisfies every element rule after the commit, given
the id part of `key-hash` (`idOkB`). -/
theorem K.wfEl_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C)
    (hrest : isPreludeId e.id = false → idOkB c.H c.P e = true) :
    wfEl c.H c.post c.P e = true := by
  obtain ⟨-, -, -, -, hx, hpre⟩ := k.parts he
  simp only [wfEl, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨k.malformed_keep he hC, k.dangling_keep he hC⟩, k.layerOk_keep he hC⟩, k.homeOk_keep he hC⟩,
    by rw [k.exceeded_keep he hC]; exact hx⟩, ?_⟩
  rcases hpre with hp | ⟨⟨⟨hr, hsh⟩, hk⟩, hkh⟩
  · exact .inl hp
  · cases hp : isPreludeId e.id
    · have hs : needsShape c.P e = true → shapeOk c.P e = true := fun hn =>
        k.shape_keep he hC (hsh (by rwa [k.needsShape_keep he hC] at hn))
      rw [keyHashOk_eq] at hkh
      simp only [Bool.and_eq_true] at hkh
      exact .inr ⟨⟨⟨hr, hs⟩, by rw [k.contentAddressed_keep he hC]; exact hk⟩, by
        rw [keyHashOk_eq]
        simp only [Bool.and_eq_true]
        exact ⟨⟨k.markedOk_keep he hC hkh.1.1, k.countsOk_keep he hC hkh.1.2⟩, hrest hp⟩⟩
    · exact .inl rfl

end Keep

end CommitWf
end Metastrudel
