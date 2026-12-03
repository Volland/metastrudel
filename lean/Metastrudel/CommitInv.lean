import Metastrudel.CommitWfKeep

/-!
# The commit invariant

A copy of the reachability invariant of `CompactionLemmas` (`CL.RInv`, without
its `stopGt` and `keyEnd` parts), proved here for `base` and kept by every
commit from `CommitWf.K`, so that `Cascade` can use it without importing the
compaction modules (which import `Cascade`). It bounds the fuel of `entriesF`
(`entriesF_fuel`, `chain_nodup`) and says that the ids a version names have a
version (`refs`).
-/
namespace Metastrudel

/-- The ids a version names besides its home and type (as `Element.krefs`). -/
def Element.krefs (e : Element) : List Id :=
  match e.link with
  | some (s, .ref o) => [s, o]
  | some (s, .val _) => [s]
  | none => []

/-- `v` is content-addressed by the marks of the live set of `g`, reading the
type of its subject from any version: an Atom of a key-marked type, or a Link
whose type some version of its subject's id key-marks. -/
def caAny (g : Graph) (v : Element) : Bool :=
  (v.isAtom && !(PS.marks g.liveSet v.type).isEmpty) ||
  match v.link with
  | some (s, _) => g.any fun w => w.id == s && (PS.marks g.liveSet w.type).contains v.type
  | none => false

set_option linter.unusedSectionVars false

namespace CI
open Metastrudel.Typing

def stopLe (a b : Element) : Bool :=
  match a.tx.stop, b.tx.stop with
  | _, none => true
  | none, some _ => false
  | some x, some y => decide (x ≤ y)

def Par (g : Graph) (p q : Id × Timestamp) : Prop :=
  ∃ b ∈ g, b.id = q.1 ∧ b.tx.start = q.2 ∧ b.subject? = some p.1 ∧ p.2 = q.2

/-- The parts of `CL.RInv` that a commit needs. -/
structure RI (g : Graph) : Prop where
  uniqLive : ∀ a ∈ g, ∀ b ∈ g, a.live = true → b.live = true → a.id = b.id → a = b
  refs : ∀ e ∈ g, ∀ x ∈ e.krefs, ∃ e' ∈ g, e'.id = x ∧ stopLe e e' = true
  domType : ∀ e ∈ g, e.live = true → (e.type = P.domain ∨ e.type = P.range) →
    ∀ s x, e.link = some (s, .ref x) → PS.isType g.liveSet x = true
  acc : ∀ b ∈ g, Acc (Par g) (b.id, b.tx.start)

theorem stopLe_of_live {a b : Element} (h : b.live = true) : stopLe a b = true := by
  unfold Element.live Interval.isOpen at h
  unfold stopLe; cases a.tx.stop <;> cases hb : b.tx.stop <;> simp_all

theorem live_of_stopLe {a b : Element} (h : stopLe a b = true) (ha : a.live = true) : b.live = true := by
  unfold Element.live Interval.isOpen at *
  unfold stopLe at h
  cases hA : a.tx.stop <;> cases hB : b.tx.stop <;> simp_all

theorem stopLe_trans {a b c : Element} (h1 : stopLe a b = true) (h2 : stopLe b c = true) : stopLe a c = true := by
  unfold stopLe at *
  cases hA : a.tx.stop <;> cases hB : b.tx.stop <;> cases hC : c.tx.stop <;> simp_all <;> omega

theorem lastTx_foldl (l : List Element) (m1 m2 : Timestamp) :
    l.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) (max m1 m2) =
      max m1 (l.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) m2) := by
  induction l generalizing m2 with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [← ih, Int.max_assoc]

theorem lastTx_cons (a : Element) (l : List Element) :
    Graph.lastTx (a :: l) = max (max a.tx.start (a.tx.stop.getD a.tx.start)) (Graph.lastTx l) := by
  unfold Graph.lastTx; rw [List.foldl_cons, Int.max_comm 0, lastTx_foldl]

theorem lastTx_nonneg (g : Graph) : 0 ≤ g.lastTx := by
  induction g with
  | nil => simp [Graph.lastTx]
  | cons a l ih => rw [lastTx_cons]; omega

theorem le_lastTx {g : Graph} {e : Element} (he : e ∈ g) :
    max e.tx.start (e.tx.stop.getD e.tx.start) ≤ g.lastTx := by
  induction g with
  | nil => simp at he
  | cons a l ih =>
    rw [lastTx_cons]
    rcases List.mem_cons.1 he with rfl | h
    · omega
    · have := ih h; omega

theorem start_le_lastTx {g : Graph} {e : Element} (he : e ∈ g) : e.tx.start ≤ g.lastTx := by
  have := le_lastTx he; omega

theorem stop_le_lastTx {g : Graph} {e : Element} (he : e ∈ g) {s : Timestamp} (hs : e.tx.stop = some s) :
    s ≤ g.lastTx := by
  have := le_lastTx he; rw [hs] at this; simp at this; omega

theorem lastTx_le {g : Graph} {B : Timestamp} (h0 : 0 ≤ B)
    (h : ∀ e ∈ g, max e.tx.start (e.tx.stop.getD e.tx.start) ≤ B) : g.lastTx ≤ B := by
  induction g with
  | nil => simp [Graph.lastTx]; omega
  | cons a l ih =>
    rw [lastTx_cons]
    have := h a (by simp); have := ih (fun e he => h e (by simp [he])); omega

theorem lastTx_attained (g : Graph) :
    g.lastTx = 0 ∨ ∃ e ∈ g, max e.tx.start (e.tx.stop.getD e.tx.start) = g.lastTx := by
  induction g with
  | nil => simp [Graph.lastTx]
  | cons a l ih =>
    rw [lastTx_cons]
    rcases ih with h | ⟨e, he, h⟩
    · rw [h]
      by_cases hx : max a.tx.start (a.tx.stop.getD a.tx.start) ≤ 0
      · left; omega
      · right; exact ⟨a, by simp, by omega⟩
    · by_cases hx : max a.tx.start (a.tx.stop.getD a.tx.start) ≤ Graph.lastTx l
      · right; exact ⟨e, by simp [he], by omega⟩
      · right; exact ⟨a, by simp, by omega⟩

theorem find?_filter_of_imp {α} (p q : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih (fun x hx => h x (by simp [hx]))
    by_cases hp : p a = true
    · have hq := h a (by simp) hp
      simp [hq, hp]
    · simp only [List.filter_cons, List.find?_cons]
      split <;> simp_all

theorem find?_filter_of_some {α} (p q : α → Bool) (l : List α) {v : α} (h : l.find? p = some v) (hq : q v = true) :
    (l.filter q).find? p = some v := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.find?_cons] at h
    split at h
    · rename_i hp; cases h
      simp [hq, hp]
    · rename_i hp
      simp only [List.filter_cons]
      split
      · simp [hp, ih h]
      · exact ih h

theorem two_of_ne {α} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 1 < l.length := by
  match l, ha, hb with
  | [x], ha, hb => simp at ha hb; subst ha; subst hb; exact absurd rfl hne
  | _ :: _ :: _, _, _ => simp

theorem acc_irrefl {α} {r : α → α → Prop} {a : α} (h : Acc r a) : ¬ r a a := by
  induction h with
  | intro x _ ih => exact fun hxx => ih x hxx hxx

theorem acc_transport {α} {R R' : α → α → Prop} {P : α → Prop}
    (hR : ∀ p q, R' p q → P q → R p q ∧ P p) {a : α} (h : Acc R a) (ha : P a) : Acc R' a := by
  induction h with
  | intro x _ ih =>
    exact Acc.intro x fun y hy => (ih y (hR y x hy ha).1 (hR y x hy ha).2)


/-! ## `closeAt` -/

theorem closeAt_live {C : List Id} {t : Timestamp} {e : Element} :
    (closeAt C t e).live = true ↔ e.live = true ∧ e.id ∉ C := by
  unfold closeAt
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    simp [Element.live, Interval.isOpen]; intro; simpa using h.2
  · rename_i h; simp only [Bool.and_eq_true, not_and] at h
    constructor
    · intro hl; exact ⟨hl, fun hc => h hl (by simpa using hc)⟩
    · exact fun h => h.1

theorem closeAt_of_not {C : List Id} {t : Timestamp} {e : Element} (h : ¬ (e.live = true ∧ e.id ∈ C)) :
    closeAt C t e = e := by
  unfold closeAt; split
  · rename_i h'; simp only [Bool.and_eq_true] at h'; exact absurd ⟨h'.1, by simpa using h'.2⟩ h
  · rfl

theorem closeAt_of {C : List Id} {t : Timestamp} {e : Element} (h : e.live = true ∧ e.id ∈ C) :
    closeAt C t e = { e with tx := ⟨e.tx.start, some t⟩ } := by
  unfold closeAt; simp [h.1, h.2]

theorem closeAt_id (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).id = e.id := by
  unfold closeAt; split <;> rfl
theorem closeAt_type (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).type = e.type := by
  unfold closeAt; split <;> rfl
theorem closeAt_link (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).link = e.link := by
  unfold closeAt; split <;> rfl
theorem closeAt_start (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).tx.start = e.tx.start := by
  unfold closeAt; split <;> rfl
theorem closeAt_refs (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).krefs = e.krefs := by
  unfold Element.krefs; rw [closeAt_link]
theorem closeAt_subject (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).subject? = e.subject? := by
  unfold Element.subject?; rw [closeAt_link]

/-- The stop of a version after a commit at `t`: unchanged, or `t` for a closed live version. -/
theorem closeAt_stop (C : List Id) (t : Timestamp) (e : Element) :
    (closeAt C t e).tx.stop = (if e.live = true ∧ e.id ∈ C then some t else e.tx.stop) := by
  by_cases h : e.live = true ∧ e.id ∈ C
  · rw [closeAt_of h]; simp [h]
  · rw [closeAt_of_not h]; simp [h]


/-! ## Present sets -/

theorem mem_marks {S : List Element} {ty l : Id} :
    l ∈ PS.marks S ty ↔ ∃ e ∈ S, e.type = P.key ∧ e.link = some (ty, .ref l) := by
  unfold PS.marks
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨e, he, ?_⟩
    split at h
    · rename_i hk
      split at h
      · rename_i s l' hl
        split at h
        · rename_i hs; cases h; exact ⟨by simpa using hk, by simp at hs; rw [hl, hs]⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨e, he, hk, hl⟩
    exact ⟨e, he, by simp [hk, hl]⟩

theorem has_iff {S : List Element} {x : Id} : PS.has S x = true ↔ ∃ e ∈ S, e.id = x := by
  simp [PS.has]

theorem isType_congr {S S' : List Element} {x : Id} (h : PS.typeOf S x = PS.typeOf S' x) :
    PS.isType S x = PS.isType S' x := by
  simp only [PS.isType, PS.isAtomType, PS.isLinkType, PS.typeIs, PS.typeIn, h]

theorem shapeOk_domain {S : List Element} {e : Element} {s x : Id} (ht : e.type = P.domain ∨ e.type = P.range)
    (hl : e.link = some (s, .ref x)) (h : shapeOk S e = true) : PS.isType S x = true := by
  rcases ht with ht | ht <;> simp [shapeOk, hl, ht] at h <;> exact h.2

theorem needsShape_domain {S : List Element} {e : Element} {s x : Id} (ht : e.type = P.domain ∨ e.type = P.range)
    (hl : e.link = some (s, .ref x)) : needsShape S e = true := by
  rcases ht with ht | ht <;> simp [needsShape, hl, ht, Element.isLink] <;> exact Or.inl (Or.inl (by decide))

theorem refs_named {e : Element} {x : Id} (hx : x ∈ e.krefs) :
    x ∈ [e.type, e.home] ++ (match e.link with
      | some (s, .ref o) => [s, o] | some (s, .val _) => [s] | none => []) := by
  unfold Element.krefs at hx
  apply List.mem_append_right
  split at hx <;> simp_all

theorem refs_present {S : List Element} {e : Element} (h : Rules.danglingOf S e = []) {x : Id} (hx : x ∈ e.krefs) :
    PS.has S x = true := by
  unfold Rules.danglingOf at h
  simp only [List.append_eq_nil_iff, List.filter_eq_nil_iff] at h
  have := h.1 x (refs_named hx)
  simpa using this

theorem find_live_unique {S : List Element} {e : Element} (he : e ∈ S) (hl : ∀ a ∈ S, a.live = true)
    (hu : ∀ a ∈ S, ∀ b ∈ S, a.live = true → b.live = true → a.id = b.id → a = b) : PS.find S e.id = some e :=
  find_of_mem_unique S e he (fun e' h' hid => hu e' h' e he (hl e' h') (hl e he) hid)

theorem ite_pos' {α} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
theorem ite_neg' {α} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp [h]

theorem isType_mem {S : List Element} {x : Id} (h : PS.isType S x = true) : ∃ te ∈ S, te.id = x := by
  unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn PS.typeOf at h
  cases hf : PS.find S x with
  | none => simp [hf] at h
  | some te => exact ⟨te, List.mem_of_find?_eq_some hf, PS.find_id hf⟩

/-! ## One commit keeps `RI` -/

section Step
variable {c : Cand} (k : CommitWf.K c) (hI : RI c.g)
include k

theorem mem_P' {e : Element} : e ∈ c.P ↔ (e ∈ c.G ∧ e.id ∉ c.C) ∨ (e ∈ c.N ∧ e.live = true) := by
  rw [CommitWf.mem_P k.shp k.nl]
  constructor
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨h, k.nl e h⟩
  · rintro (h | h)
    · exact .inl h
    · exact .inr h.1

theorem N_live {e : Element} (he : e ∈ c.N) : e.live = true := by
  simp [Element.live, Interval.isOpen, k.ntx e he]

theorem N_mem_P {e : Element} (he : e ∈ c.N) : e ∈ c.P :=
  (mem_P' k).2 (Or.inr ⟨he, N_live k he⟩)

theorem N_N' : ∀ e ∈ c.N, e ∈ Rules.N' c := by
  obtain ⟨-, hMal, hDang, -⟩ := k.all
  intro e he
  have hm := (Rules.malformed.check_iff c).2 hMal
  unfold Rules.malformed.check Rules.malformed at hm
  rw [violIf_isEmpty] at hm
  have hm' : Rules.malformedEl c.P e = false := by simpa using hm e he
  unfold Rules.N'
  refine List.mem_filter.2 ⟨he, ?_⟩
  simp [hm', hDang e he hm']

theorem N_dang : ∀ e ∈ c.N, Rules.danglingOf c.P e = [] := by
  obtain ⟨-, hMal, hDang, -⟩ := k.all
  intro e he
  have hm := (Rules.malformed.check_iff c).2 hMal
  unfold Rules.malformed.check Rules.malformed at hm
  rw [violIf_isEmpty] at hm
  exact hDang e he (by simpa using hm e he)

theorem old_start {e : Element} (he : e ∈ c.g) : e.tx.start < c.t := by
  have := start_le_lastTx he; have := k.tlt; omega

theorem mem_post {e : Element} : e ∈ c.post ↔ (∃ e0 ∈ c.g, e = closeAt c.C c.t e0) ∨ e ∈ c.N := by
  rw [k.shp, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨e0, h0, rfl⟩ | h)
    · exact Or.inl ⟨e0, h0, rfl⟩
    · exact Or.inr h
  · rintro (⟨e0, h0, rfl⟩ | h)
    · exact Or.inl ⟨e0, h0, rfl⟩
    · exact Or.inr h

theorem post_start_t {e : Element} (he : e ∈ c.post) (h : e.tx.start = c.t) : e ∈ c.N := by
  rcases (mem_post k).1 he with ⟨e0, h0, rfl⟩ | h'
  · rw [closeAt_start] at h; have := old_start k h0; omega
  · exact h'

/-- An old live version that the commit does not retract stays. -/
theorem old_live {a0 : Element} (h : (closeAt c.C c.t a0).live = true) :
    a0.live = true ∧ a0.id ∉ c.C ∧ closeAt c.C c.t a0 = a0 := by
  have := closeAt_live.1 h
  exact ⟨this.1, this.2, closeAt_of_not (fun h' => this.2 h'.2)⟩

include hI in
theorem post_uniqLive : ∀ a ∈ c.post, ∀ b ∈ c.post, a.live = true → b.live = true → a.id = b.id → a = b := by
  have hDup := (k.all).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN' := N_N' k
  -- an old live version and an assert never share an id
  have hon : ∀ a0 ∈ c.g, a0.live = true → a0.id ∉ c.C → ∀ b ∈ c.N, b.id ≠ a0.id := by
    intro a0 h0 hl hnc b hb hid
    have hx : b.id ∈ dedupIds ((Rules.N' c).map (·.id)) :=
      (mem_dedupIds _ _).2 (List.mem_map.2 ⟨b, hN' b hb, rfl⟩)
    have := (hDup b.id hx).1 (by simp only [Graph.isLive, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; exact ⟨a0, h0, hl, hid.symm⟩)
    exact hnc (hid ▸ this)
  intro a ha b hb hla hlb hid
  rcases (mem_post k).1 ha with ⟨a0, ha0, rfl⟩ | haN <;>
    rcases (mem_post k).1 hb with ⟨b0, hb0, rfl⟩ | hbN
  · obtain ⟨l1, n1, e1⟩ := old_live k hla
    obtain ⟨l2, n2, e2⟩ := old_live k hlb
    rw [e1, e2] at hid ⊢; exact hI.uniqLive a0 ha0 b0 hb0 l1 l2 hid
  · obtain ⟨l1, n1, e1⟩ := old_live k hla
    rw [e1] at hid; exact absurd hid.symm (hon a0 ha0 l1 n1 b hbN)
  · obtain ⟨l2, n2, e2⟩ := old_live k hlb
    rw [e2] at hid; exact absurd hid (hon b0 hb0 l2 n2 a haN)
  · refine Classical.byContradiction fun hne => ?_
    have hx : a.id ∈ dedupIds ((Rules.N' c).map (·.id)) :=
      (mem_dedupIds _ _).2 (List.mem_map.2 ⟨a, hN' a haN, rfl⟩)
    have h2 := (hDup a.id hx).2
    have := two_of_ne (l := (Rules.N' c).filter (·.id == a.id))
      (List.mem_filter.2 ⟨hN' a haN, beq_self_eq_true _⟩)
      (List.mem_filter.2 ⟨hN' b hbN, by rw [hid]; exact beq_self_eq_true _⟩) hne
    omega

include hI in
theorem post_domType : ∀ e ∈ c.post, e.live = true → (e.type = P.domain ∨ e.type = P.range) →
    ∀ s x, e.link = some (s, .ref x) → PS.isType c.post.liveSet x = true := by
  obtain ⟨-, -, -, -, -, -, hMS, -, -, -, -, -, -, hTIU, -⟩ := k.all
  have hN' := N_N' k
  have huP := post_uniqLive k hI
  intro e he hl hty s x hlk
  rcases (mem_post k).1 he with ⟨e0, h0, rfl⟩ | hN
  · obtain ⟨l0, n0, e0eq⟩ := old_live k hl
    rw [e0eq] at hty hlk
    have hG : e0 ∈ c.G := List.mem_filter.2 ⟨h0, l0⟩
    have hT := hI.domType e0 h0 l0 hty s x hlk
    have hxC : x ∉ c.C := by
      intro hxC
      exact n0 (hTIU x hxC hT e0 hG (Or.inr ⟨hty, by simp [Element.object?, hlk]⟩))
    obtain ⟨te, hte, hid⟩ := isType_mem hT
    have hteG := (List.mem_filter.1 hte)
    have hfG : PS.find c.G x = some te := by
      rw [← hid]; exact find_live_unique hte (fun a ha => (List.mem_filter.1 ha).2)
        (fun a ha b hb => hI.uniqLive a (List.mem_filter.1 ha).1 b (List.mem_filter.1 hb).1)
    have hfP := CommitWf.keep_find k.shp k.nl hxC hfG
    show PS.isType c.P x = true
    rw [isType_congr (S' := c.G) (by simp [PS.typeOf, hfP, hfG])]
    exact hT
  · exact shapeOk_domain hty hlk (hMS e (hN' e hN) (needsShape_domain hty hlk))

include hI in
theorem post_refs : ∀ e ∈ c.post, ∀ x ∈ e.krefs, ∃ e' ∈ c.post, e'.id = x ∧ stopLe e e' = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hTIU, -⟩ := k.all
  intro e he x hx
  rcases (mem_post k).1 he with ⟨e0, h0, rfl⟩ | hN
  · rw [closeAt_refs] at hx
    obtain ⟨e1, h1, hid, hle⟩ := hI.refs e0 h0 x hx
    refine ⟨closeAt c.C c.t e1, (mem_post k).2 (Or.inl ⟨e1, h1, rfl⟩), by rw [closeAt_id, hid], ?_⟩
    unfold stopLe at hle ⊢
    rw [closeAt_stop, closeAt_stop]
    by_cases hc1 : e1.live = true ∧ e1.id ∈ c.C
    · rw [ite_pos' hc1]
      by_cases hc0 : e0.live = true ∧ e0.id ∈ c.C
      · rw [ite_pos' hc0]; simp
      · rw [ite_neg' hc0]
        cases hs0 : e0.tx.stop with
        | some s0 => have := stop_le_lastTx h0 hs0; have := k.tlt; simp; omega
        | none =>
          exfalso
          have hl0 : e0.live = true := by simp [Element.live, Interval.isOpen, hs0]
          have hn0 : e0.id ∉ c.C := fun h => hc0 ⟨hl0, h⟩
          have hG0 : e0 ∈ c.G := List.mem_filter.2 ⟨h0, hl0⟩
          unfold Element.krefs at hx
          split at hx
          · rename_i s o hlk
            have hcl := k.cas e0 hG0 hn0 s (.ref o) hlk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hcl.1 (hid ▸ hc1.2)
            · have hdr := hcl.2 x rfl (hid ▸ hc1.2)
              have hT := hI.domType e0 h0 hl0 hdr s x hlk
              exact hn0 (hTIU x (hid ▸ hc1.2) hT e0 hG0 (Or.inr ⟨hdr, by simp [Element.object?, hlk]⟩))
          · rename_i s v hlk
            have hcl := k.cas e0 hG0 hn0 s (.val v) hlk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            subst hx; exact hcl.1 (hid ▸ hc1.2)
          · simp at hx
    · rw [ite_neg' hc1]
      by_cases hc0 : e0.live = true ∧ e0.id ∈ c.C
      · rw [ite_pos' hc0]
        have : e1.tx.stop = none := by
          have hl1 := live_of_stopLe hle hc0.1
          simpa [Element.live, Interval.isOpen] using hl1
        simp [this]
      · rw [ite_neg' hc0]; exact hle
  · have hp := refs_present (N_dang k e hN) hx
    obtain ⟨e', he', hid⟩ := has_iff.1 hp
    have he'P := (mem_P' k).1 he'
    refine ⟨e', ?_, hid, stopLe_of_live ?_⟩
    · rcases he'P with ⟨hG, hn⟩ | ⟨hN', -⟩
      · obtain ⟨hg, hl⟩ := List.mem_filter.1 hG
        exact (mem_post k).2 (Or.inl ⟨e', hg, (closeAt_of_not (fun h => hn h.2)).symm⟩)
      · exact (mem_post k).2 (Or.inr hN')
    · rcases he'P with ⟨hG, -⟩ | ⟨-, hl⟩
      · exact (List.mem_filter.1 hG).2
      · exact hl

theorem par_post {p q : Id × Timestamp} (h : Par c.post p q) :
    (q.2 < c.t ∧ Par c.g p q ∧ p.2 < c.t) ∨ (q.2 = c.t ∧ ∃ w ∈ c.N, w.id = q.1 ∧ w.subject? = some p.1 ∧ p.2 = c.t) := by
  obtain ⟨w, hw, hid, hst, hsub, hp2⟩ := h
  rcases (mem_post k).1 hw with ⟨w0, hw0, rfl⟩ | hwN
  · left
    rw [closeAt_start] at hst; rw [closeAt_id] at hid; rw [closeAt_subject] at hsub
    have := old_start k hw0
    exact ⟨hst ▸ this, ⟨w0, hw0, hid, hst, hsub, hp2⟩, by omega⟩
  · right
    rw [k.ntx w hwN] at hst
    exact ⟨hst.symm, w, hwN, hid, hsub, by simp at hst; omega⟩

include hI in
theorem chain_acc : ∀ n s, Rules.chainAtom c.P n s = true → Acc (Par c.post) (s, c.t) := by
  have huP := post_uniqLive k hI
  intro n
  induction n with
  | zero => intro s h; simp [Rules.chainAtom] at h
  | succ n ih =>
    intro s h
    constructor
    intro p hp
    rcases par_post k hp with ⟨h1, -⟩ | ⟨-, w, hwN, hwid, hwsub, hp2⟩
    · simp at h1
    simp only [Rules.chainAtom] at h
    split at h
    · cases h
    · rename_i e hf
      have heP : e ∈ c.P := List.mem_of_find?_eq_some hf
      have hid : e.id = s := PS.find_id hf
      have hwP := N_mem_P k hwN
      have hew : e = w := huP e (List.mem_filter.1 heP).1 w (List.mem_filter.1 hwP).1
        (List.mem_filter.1 heP).2 (List.mem_filter.1 hwP).2 (by rw [hid, hwid])
      subst hew
      cases hlk : e.link with
      | none => simp [Element.subject?, hlk] at hwsub
      | some q =>
        obtain ⟨s2, o⟩ := q
        simp only [Element.subject?, hlk, Option.map_some, Option.some.injEq] at hwsub
        rw [hlk] at h; simp only at h
        have := ih s2 h
        rw [hwsub] at this
        have : p = (p.1, c.t) := by rw [← hp2]
        rw [this]; assumption

include hI in
theorem post_acc : ∀ b ∈ c.post, Acc (Par c.post) (b.id, b.tx.start) := by
  have huP := post_uniqLive k hI
  intro b hb
  rcases (mem_post k).1 hb with ⟨b0, hb0, rfl⟩ | hbN
  · rw [closeAt_id, closeAt_start]
    refine acc_transport (R := Par c.g) (P := fun q => q.2 < c.t) ?_ (hI.acc b0 hb0) (old_start k hb0)
    intro p q hpq hq
    rcases par_post k hpq with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd hq (by omega)
  · rw [(k.ntx b hbN)]
    constructor
    intro p hp
    rcases par_post k hp with ⟨h1, -⟩ | ⟨-, w, hwN, hwid, hwsub, hp2⟩
    · simp at h1
    have hwP := N_mem_P k hwN
    have hbP := N_mem_P k hbN
    have hwb : w = b := huP w (List.mem_filter.1 hwP).1 b (List.mem_filter.1 hbP).1
      (List.mem_filter.1 hwP).2 (List.mem_filter.1 hbP).2 hwid
    subst hwb
    have hpe : p = (p.1, c.t) := by rw [← hp2]
    rw [hpe]
    have hd := N_dang k w hwN
    unfold Rules.danglingOf at hd
    simp only [List.append_eq_nil_iff] at hd
    have hch := hd.2
    cases hlk : w.link with
    | none => simp [Element.subject?, hlk] at hwsub
    | some q =>
      obtain ⟨s2, o⟩ := q
      simp only [Element.subject?, hlk, Option.map_some, Option.some.injEq] at hwsub
      rw [hlk] at hch; simp only at hch
      subst hwsub
      by_cases hhas : PS.has c.P p.1 = true
      · have : Rules.chainAtom c.P (c.P.length + 1) p.1 = true := by
          revert hch; simp [hhas]
        exact chain_acc k hI _ _ this
      · constructor
        intro p' hp'
        rcases par_post k hp' with ⟨h1, -⟩ | ⟨-, w', hw'N, hw'id, -, -⟩
        · simp at h1
        exact absurd (has_iff.2 ⟨w', N_mem_P k hw'N, hw'id⟩) hhas

include hI in

include hI in
theorem post_ri : RI c.post :=
  ⟨post_uniqLive k hI, post_refs k hI, post_domType k hI, post_acc k hI⟩

end Step

inductive IsChain (S : List Element) (M : Id → List Id) (sel : Element → Bool) : Id → Id → List Element → Prop
  | nil {x xt : Id} : IsChain S M sel x xt []
  | cons {x xt : Id} {b : Element} {bs : List Element} : b ∈ S → sel b = true → b.subject? = some x →
      (M xt).contains b.type = true → IsChain S M sel b.id b.type bs → IsChain S M sel x xt (b :: bs)

theorem entriesF_mem {S : List Element} {M : Id → List Id} {sel : Element → Bool} {x xt : Id} {l : Element}
    (h : l ∈ S.filter fun l => sel l && l.subject? == some x && (M xt).contains l.type) :
    l ∈ S ∧ sel l = true ∧ l.subject? = some x ∧ (M xt).contains l.type = true := by
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩

/-- Enough fuel: past the longest chain, `entriesF` does not depend on its fuel. -/
theorem entriesF_fuel (S : List Element) (M : Id → List Id) (sel : Element → Bool) :
    ∀ k x xt n m, (∀ bs, IsChain S M sel x xt bs → bs.length < k) → k ≤ n → k ≤ m →
      entriesF S M sel n x xt = entriesF S M sel m x xt := by
  intro k
  induction k with
  | zero => intro x xt n m h; exact absurd (h [] .nil) (by simp)
  | succ k ih =>
    intro x xt n m h hn hm
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [entriesF]
    apply List.map_congr_left
    intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := entriesF_mem hl
    rw [ih l.id l.type n m (fun bs hb => by have := h (l :: bs) (.cons h1 h2 h3 h4 hb); simp at this; omega)
      (by omega) (by omega)]

/-- Filtering the graph by `r` keeps every key entry below a kept element when `r`
is closed along chains. -/
theorem entriesF_filter (S : List Element) (M : Id → List Id) (sel r : Element → Bool)
    (hcl : ∀ a ∈ S, r a = true → sel a = true → ∀ b ∈ S, sel b = true → b.subject? = some a.id →
      (M a.type).contains b.type = true → r b = true) :
    ∀ n a, a ∈ S → r a = true → sel a = true →
      entriesF (S.filter r) M sel n a.id a.type = entriesF S M sel n a.id a.type := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a ha hr hs
    simp only [entriesF]
    have hf : (S.filter r).filter (fun l => sel l && l.subject? == some a.id && (M a.type).contains l.type) =
        S.filter (fun l => sel l && l.subject? == some a.id && (M a.type).contains l.type) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro b hb
      cases hq : (sel b && b.subject? == some a.id && (M a.type).contains b.type)
      · simp
      · simp only [Bool.and_eq_true, beq_iff_eq] at hq
        simp [hcl a ha hr hs b hb hq.1.1 hq.1.2 hq.2]
    rw [hf]
    apply List.map_congr_left
    intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := entriesF_mem hl
    rw [ih l h1 (hcl a ha hr hs l h1 h2 h3 h4) h2]

theorem chain_kept {S : List Element} {M : Id → List Id} {sel r : Element → Bool}
    (hcl : ∀ a ∈ S, r a = true → sel a = true → ∀ b ∈ S, sel b = true → b.subject? = some a.id →
      (M a.type).contains b.type = true → r b = true) :
    ∀ bs a, a ∈ S → r a = true → sel a = true → IsChain S M sel a.id a.type bs → ∀ b ∈ bs, b ∈ S ∧ r b = true := by
  intro bs
  induction bs with
  | nil => intros; simp_all
  | cons b bs ih =>
    intro a ha hr hs hc
    cases hc with
    | cons h1 h2 h3 h4 hc' =>
      have hrb := hcl a ha hr hs b h1 h2 h3 h4
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨h1, hrb⟩
      · exact ih b h1 hrb h2 hc' c hc

theorem chain_transGen {S : List Element} {M : Id → List Id} {t0 : Timestamp} :
    ∀ bs x xt, IsChain S M (fun l => l.tx.start == t0) x xt bs → ∀ b ∈ bs, Relation.TransGen (Par S) (x, t0) (b.id, t0) := by
  intro bs
  induction bs with
  | nil => intros; simp_all
  | cons b bs ih =>
    intro x xt hc
    cases hc with
    | cons h1 h2 h3 h4 hc' =>
      have hp : Par S (x, t0) (b.id, t0) := ⟨b, h1, rfl, by simpa using h2, h3, rfl⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .single hp
      · exact Relation.TransGen.trans (.single hp) (ih b.id b.type hc' c hc)

theorem chain_nodup {S : List Element} {M : Id → List Id} {t0 : Timestamp}
    (hacc : ∀ b ∈ S, Acc (Par S) (b.id, b.tx.start)) :
    ∀ bs x xt, Acc (Par S) (x, t0) → IsChain S M (fun l => l.tx.start == t0) x xt bs → (x :: bs.map (·.id)).Nodup := by
  intro bs
  induction bs with
  | nil => intros; simp
  | cons b bs ih =>
    intro x xt hx hc
    have htg := chain_transGen _ _ _ hc
    cases hc with
    | cons h1 h2 h3 h4 hc' =>
      have hb0 : b.tx.start = t0 := by simpa using h2
      have hacb := hacc b h1; rw [hb0] at hacb
      have ihb := ih b.id b.type hacb hc'
      refine List.nodup_cons.2 ⟨?_, ihb⟩
      intro hmem
      obtain ⟨c, hc, hcid⟩ := List.mem_map.1 hmem
      have := htg c hc
      rw [hcid] at this
      exact acc_irrefl (Acc.transGen hx) this

/-- A bounded check that following subjects at one start time ends. -/
def depthB (g : Graph) : Nat → Id → Timestamp → Bool
  | 0, _, _ => false
  | n + 1, x, t => g.all fun b => !(b.id == x && b.tx.start == t) ||
      match b.subject? with
      | none => true
      | some s => depthB g n s t

theorem acc_of_depthB (g : Graph) : ∀ n x t, depthB g n x t = true → Acc (Par g) (x, t) := by
  intro n
  induction n with
  | zero => intro x t h; simp [depthB] at h
  | succ n ih =>
    intro x t h
    constructor
    intro p ⟨b, hb, hid, hst, hsub, hp2⟩
    simp only [depthB, List.all_eq_true] at h
    have := h b hb
    simp only at hid hst hp2
    rw [hid, hst, hsub] at this
    simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
    have := ih p.1 t this
    have hp : p = (p.1, t) := by rw [← hp2]
    rw [hp]; exact this

theorem base_stops : ∀ e ∈ base, e.tx.stop = none := by decide +kernel
theorem base_uniqLive : ∀ a ∈ base, ∀ b ∈ base, a.id = b.id → a = b := by decide +kernel
theorem base_refs : ∀ e ∈ base, ∀ x ∈ e.krefs, ∃ e' ∈ base, e'.id = x ∧ stopLe e e' = true := by decide +kernel
theorem base_domType : ∀ e ∈ base, (e.type = P.domain ∨ e.type = P.range) →
    ∀ s x, e.link = some (s, .ref x) → PS.isType (Graph.liveSet base) x = true := by
  have h : base.all (fun e => !(e.type == P.domain || e.type == P.range) || match e.link with
      | some (_, .ref x) => PS.isType (Graph.liveSet base) x | _ => true) = true := by decide +kernel
  intro e he ht s x hl
  have := List.all_eq_true.1 h e he
  rcases ht with ht | ht <;> simpa [ht, hl] using this
theorem base_depth : ∀ b ∈ base, depthB base 8 b.id b.tx.start = true := by decide +kernel

theorem base_ri : RI base where
  uniqLive a ha b hb _ _ h := base_uniqLive a ha b hb h
  refs := base_refs
  domType e he _ ht s x hl := base_domType e he ht s x hl
  acc b hb := acc_of_depthB base 8 _ _ (base_depth b hb)


/-! ## Key entries: congruence and fuel -/

theorem closeAt_home (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).home = e.home := by
  unfold closeAt; split <;> rfl
theorem closeAt_object (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).object? = e.object? := by
  unfold Element.object?; rw [closeAt_link]

/-- `entriesF` reads, at each node it reaches, only the ids, types and objects
of the entries it selects there. -/
theorem entriesF_congr {S S' : List Element} {M M' : Id → List Id} {sel sel' : Element → Bool}
    (Q : Id → Id → Prop)
    (h : ∀ x xt, Q x xt →
      (S.filter (fun l => sel l && l.subject? == some x && (M xt).contains l.type)).map
          (fun l => (l.id, l.type, l.object?)) =
        (S'.filter (fun l => sel' l && l.subject? == some x && (M' xt).contains l.type)).map
          (fun l => (l.id, l.type, l.object?)) ∧
      ∀ l ∈ S.filter (fun l => sel l && l.subject? == some x && (M xt).contains l.type), Q l.id l.type) :
    ∀ n x xt, Q x xt → entriesF S M sel n x xt = entriesF S' M' sel' n x xt := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x xt hq
    obtain ⟨h1, h2⟩ := h x xt hq
    simp only [entriesF]
    have e1 : (S.filter (fun l => sel l && l.subject? == some x && (M xt).contains l.type)).map
        (fun l => (⟨l.type, l.object?.getD (.ref 0), entriesF S M sel n l.id l.type⟩ : KeyEntry)) =
        ((S.filter (fun l => sel l && l.subject? == some x && (M xt).contains l.type)).map
          (fun l => (l.id, l.type, l.object?))).map
          (fun p => (⟨p.2.1, p.2.2.getD (.ref 0), entriesF S' M' sel' n p.1 p.2.1⟩ : KeyEntry)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro l hl
      simp only [Function.comp]
      rw [ih l.id l.type (h2 l hl)]
    rw [e1, h1, List.map_map]
    rfl

theorem chain_mem {S : List Element} {M : Id → List Id} {sel : Element → Bool} :
    ∀ bs x xt, IsChain S M sel x xt bs → ∀ b ∈ bs, b ∈ S := by
  intro bs
  induction bs with
  | nil => intros; simp_all
  | cons b bs ih =>
    intro x xt hc
    cases hc with
    | cons h1 _ _ _ hc' =>
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h1
      · exact ih _ _ hc' c hc

theorem chain_len {S : List Element} (hI : RI S) {M : Id → List Id} {v : Element} (hv : v ∈ S) :
    ∀ bs, IsChain S M (fun l => l.tx.start == v.tx.start) v.id v.type bs → bs.length < S.length + 1 := by
  intro bs hc
  have hnd := chain_nodup hI.acc bs v.id v.type (hI.acc v hv) hc
  have hnd' : bs.Nodup :=
    List.Pairwise.of_map (·.id) (fun a b h hab => h (hab ▸ rfl)) (List.nodup_cons.1 hnd).2
  have := hnd'.length_le_of_subset (l₂ := S) (fun b hb => chain_mem bs _ _ hc b hb)
  omega

theorem kc_fuel {S : List Element} (hI : RI S) (M : Id → List Id) {v : Element} (hv : v ∈ S) {n : Nat}
    (hn : S.length + 1 ≤ n) :
    entriesF S M (fun l => l.tx.start == v.tx.start) n v.id v.type =
      entriesF S M (fun l => l.tx.start == v.tx.start) (S.length + 1) v.id v.type :=
  entriesF_fuel S M _ (S.length + 1) v.id v.type n (S.length + 1) (chain_len hI hv) hn (Nat.le_refl _)

/-- Key content reads the marks only at the types of the graph and of the version. -/
theorem kc_marks {S : List Element} {M M' : Id → List Id} {sel : Element → Bool} {v : Element}
    (hM : M v.type = M' v.type) (hS : ∀ l ∈ S, M l.type = M' l.type) :
    keyContent S M sel v = keyContent S M' sel v := by
  unfold keyContent
  rw [entriesF_congr (S' := S) (M' := M') (sel' := sel) (fun _ xt => M xt = M' xt)
    (fun x xt hq => ⟨by rw [hq], fun l hl => hS l (List.mem_filter.1 hl).1⟩) _ _ _ hM]

/-! ### Acyclic subjects among live versions -/

/-- `p` is the subject of a version of `q`. -/
def Up (S : List Element) (p q : Id) : Prop := ∃ b ∈ S, b.id = q ∧ b.subject? = some p

theorem acc_of_chainAtom {S : List Element} (hu : ∀ a ∈ S, ∀ b ∈ S, a.id = b.id → a = b) :
    ∀ n x, Rules.chainAtom S n x = true → Acc (Up S) x := by
  intro n
  induction n with
  | zero => intro x h; simp [Rules.chainAtom] at h
  | succ n ih =>
    intro x h
    simp only [Rules.chainAtom] at h
    split at h
    · cases h
    · rename_i e hf
      have heS : e ∈ S := List.mem_of_find?_eq_some hf
      have hid : e.id = x := PS.find_id hf
      constructor
      intro p ⟨b, hb, hbid, hsub⟩
      have hbe : b = e := hu b hb e heS (by rw [hbid, hid])
      subst hbe
      cases hl : b.link with
      | none => simp [Element.subject?, hl] at hsub
      | some q =>
        obtain ⟨s, o⟩ := q
        rw [hl] at h
        simp only [Element.subject?, hl, Option.map_some, Option.some.injEq] at hsub
        subst hsub
        exact ih _ h

theorem chain_transGen_up {S : List Element} {M : Id → List Id} {sel : Element → Bool} :
    ∀ bs x xt, IsChain S M sel x xt bs → ∀ b ∈ bs, Relation.TransGen (Up S) x b.id := by
  intro bs
  induction bs with
  | nil => intros; simp_all
  | cons b bs ih =>
    intro x xt hc
    cases hc with
    | cons h1 _ h3 _ hc' =>
      have hp : Up S x b.id := ⟨b, h1, rfl, h3⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact .single hp
      · exact Relation.TransGen.trans (.single hp) (ih b.id b.type hc' c hc)

theorem chain_nodup_up {S : List Element} {M : Id → List Id} {sel : Element → Bool}
    (hacc : ∀ b ∈ S, Acc (Up S) b.id) :
    ∀ bs x xt, Acc (Up S) x → IsChain S M sel x xt bs → (x :: bs.map (·.id)).Nodup := by
  intro bs
  induction bs with
  | nil => intros; simp
  | cons b bs ih =>
    intro x xt hx hc
    have htg := chain_transGen_up _ _ _ hc
    cases hc with
    | cons h1 _ _ _ hc' =>
      have ihb := ih b.id b.type (hacc b h1) hc'
      refine List.nodup_cons.2 ⟨?_, ihb⟩
      intro hmem
      obtain ⟨c, hc, hcid⟩ := List.mem_map.1 hmem
      have := htg c hc
      rw [hcid] at this
      exact acc_irrefl (Acc.transGen hx) this

/-! ## One commit: old versions, new versions, kept live versions -/

/-- Versions of one id agree on home, type and link. -/
def SameFields (g : Graph) : Prop :=
  ∀ v ∈ g, ∀ w ∈ g, v.id = w.id → v.home = w.home ∧ v.type = w.type ∧ v.link = w.link

/-- A node of the key entries of a kept live version. -/
def Kept (c : Cand) (x xt : Id) : Prop := ∃ y ∈ c.G, y.id ∉ c.C ∧ y.id = x ∧ y.type = xt

theorem find_of_has {S : List Element} {x : Id} (h : PS.has S x = true) : ∃ s0, PS.find S x = some s0 := by
  cases hf : PS.find S x with
  | some s0 => exact ⟨s0, rfl⟩
  | none =>
    exfalso
    obtain ⟨e, he, hid⟩ := has_iff.1 h
    unfold PS.find at hf
    have := List.find?_eq_none.1 hf e he
    simp [hid] at this

theorem subj_krefs {e : Element} {s : Id} {o : Term} (hl : e.link = some (s, o)) : s ∈ e.krefs := by
  unfold Element.krefs; rw [hl]; cases o <;> simp

section Commit
variable {c : Cand} (k : CommitWf.K c)
include k

theorem post_node {M : Id → List Id} {t0 : Timestamp} (ht0 : t0 < c.t) (x xt : Id) :
    (c.post.filter (fun l => (l.tx.start == t0) && l.subject? == some x && (M xt).contains l.type)).map
        (fun l => (l.id, l.type, l.object?)) =
      (c.g.filter (fun l => (l.tx.start == t0) && l.subject? == some x && (M xt).contains l.type)).map
        (fun l => (l.id, l.type, l.object?)) := by
  rw [k.shp, List.filter_append, List.filter_map]
  have hN : c.N.filter (fun l => (l.tx.start == t0) && l.subject? == some x && (M xt).contains l.type) = [] := by
    apply List.filter_eq_nil_iff.2
    intro l hl h
    rw [k.ntx l hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, -⟩, -⟩ := h
    omega
  rw [hN, List.append_nil, List.map_map]
  have hf : ((fun l => (l.tx.start == t0) && l.subject? == some x && (M xt).contains l.type) ∘ closeAt c.C c.t) =
      (fun l => (l.tx.start == t0) && l.subject? == some x && (M xt).contains l.type) := by
    funext l; simp only [Function.comp, closeAt_start, closeAt_subject, closeAt_type]
  rw [hf]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp, closeAt_id, closeAt_type, closeAt_object]

/-- An old version has the same key content after the commit. -/
theorem kc_old (hI : RI c.g) (M : Id → List Id) {v : Element} (hv : v ∈ c.g) :
    keyContent c.post M (fun l => l.tx.start == v.tx.start) (closeAt c.C c.t v) =
      keyContent c.g M (fun l => l.tx.start == v.tx.start) v := by
  unfold keyContent
  rw [closeAt_home, closeAt_type, closeAt_link, closeAt_id]
  have ht0 := old_start k hv
  rw [entriesF_congr (S := c.post) (S' := c.g) (M' := M) (sel' := fun l => l.tx.start == v.tx.start)
    (fun _ _ => True) (fun x xt _ => ⟨post_node k ht0 x xt, fun _ _ => trivial⟩) _ _ _ trivial]
  rw [kc_fuel hI M hv (by rw [k.shp, List.length_append, List.length_map]; omega)]

theorem marks_old {w : Element} (hw : w ∈ c.g) : PS.marks c.post.liveSet w.type = PS.marks c.g.liveSet w.type :=
  k.marks_keep (List.any_eq_true.2 ⟨w, hw, by simp⟩)

theorem kc_old' (hI : RI c.g) {v : Element} (hv : v ∈ c.g) :
    keyContent c.post (PS.marks c.post.liveSet) (fun l => l.tx.start == v.tx.start) (closeAt c.C c.t v) =
      keyContent c.g (PS.marks c.g.liveSet) (fun l => l.tx.start == v.tx.start) v := by
  rw [kc_old k hI _ hv]
  exact kc_marks (marks_old k hv) (fun l hl => marks_old k hl)

theorem same_post (hI : RI c.g) (hS : SameFields c.g) : SameFields c.post := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNU⟩ := k.all
  intro a ha b hb hid
  rcases (mem_post k).1 ha with ⟨a0, ha0, rfl⟩ | haN <;>
    rcases (mem_post k).1 hb with ⟨b0, hb0, rfl⟩ | hbN
  · simp only [closeAt_home, closeAt_type, closeAt_link, closeAt_id] at hid ⊢
    exact hS a0 ha0 b0 hb0 hid
  · rw [closeAt_id] at hid
    simp only [closeAt_home, closeAt_type, closeAt_link]
    exact hNU b (k.nN b hbN) a0 ha0 hid
  · rw [closeAt_id] at hid
    simp only [closeAt_home, closeAt_type, closeAt_link]
    obtain ⟨h1, h2, h3⟩ := hNU a (k.nN a haN) b0 hb0 hid.symm
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · have := post_uniqLive k hI a ha b hb (N_live k haN) (N_live k hbN) hid
    subst this; exact ⟨rfl, rfl, rfl⟩

/-! ### Kept live versions: their key entries -/

theorem child_kept {x xt : Id} (hq : Kept c x xt) {l : Element} (hl : l ∈ c.G) (hsub : l.subject? = some x)
    (hm : (PS.marks c.G xt).contains l.type = true) : l.id ∉ c.C := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hKS, -⟩ := k.all
  obtain ⟨y, hy, hyC, rfl, rfl⟩ := hq
  intro hlC
  have hkl : PS.isKeyLink c.G l = true := by
    unfold PS.isKeyLink
    cases hll : l.link with
    | none => simp [Element.subject?, hll] at hsub
    | some p =>
      obtain ⟨a, o⟩ := p
      have ha : a = y.id := by simpa [Element.subject?, hll] using hsub
      subst ha
      simp [PS.typeOf, k.find_self hy]
      exact List.contains_iff_mem.1 hm
  exact hyC (hKS.2 l hl hlC hkl y.id hsub)

theorem node_keep {x xt : Id} (hq : Kept c x xt) :
    c.P.filter (fun l => true && l.subject? == some x && (PS.marks c.P xt).contains l.type) =
      c.G.filter (fun l => true && l.subject? == some x && (PS.marks c.G xt).contains l.type) := by
  obtain ⟨-, hM, hD, -, -, -, -, -, -, -, -, -, -, -, -, -, hKS, -, hDup, -⟩ := k.all
  obtain ⟨y, hy, hyC, hyx, hyt⟩ := hq
  have hm : PS.marks c.P xt = PS.marks c.G xt := by
    rw [← hyt]; exact k.marks_keep (List.any_eq_true.2 ⟨y, (List.mem_filter.1 hy).1, by simp⟩)
  rw [hm]
  apply k.filter_keep
  · intro n hn
    refine Classical.byContradiction fun h => ?_
    simp only [Bool.not_eq_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
    have hkl : PS.isKeyLink c.P n = true := by
      unfold PS.isKeyLink
      cases hnl : n.link with
      | none => simp [Element.subject?, hnl] at h
      | some p =>
        obtain ⟨a, o⟩ := p
        have ha : a = x := by simpa [Element.subject?, hnl] using h.1
        subst ha
        rw [← hyx]
        simp [PS.typeOf, k.find_P_self hy hyC, hyt, hm]
        exact List.contains_iff_mem.1 h.2
    have hnI := hKS.1 n (k.nN n hn) hkl x h.1
    obtain ⟨m, hmN, hmid⟩ := List.mem_map.1 hnI
    have hN' := CommitWf.N_eq_N' hM hD
    have := (hDup x ((mem_dedupIds _ _).2 (by rw [hN']; exact List.mem_map.2 ⟨m, hmN, hmid⟩))).1
      (List.any_eq_true.2 ⟨y, (List.mem_filter.1 hy).1, by simp [(List.mem_filter.1 hy).2, hyx]⟩)
    exact hyC (hyx ▸ this)
  · intro z hz hzC
    refine Classical.byContradiction fun h => ?_
    simp only [Bool.not_eq_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
    exact child_kept k ⟨y, hy, hyC, hyx, hyt⟩ hz h.1 h.2 hzC

theorem entries_keep {y : Element} (hy : y ∈ c.G) (hyC : y.id ∉ c.C) (n : Nat) :
    entriesF c.P (PS.marks c.P) (fun _ => true) n y.id y.type =
      entriesF c.G (PS.marks c.G) (fun _ => true) n y.id y.type := by
  refine entriesF_congr (Kept c) (fun x xt hq => ⟨?_, ?_⟩) n _ _ ⟨y, hy, hyC, rfl, rfl⟩
  · exact congrArg (List.map _) (node_keep k hq)
  · intro l hl
    have hl' : l ∈ c.G.filter (fun l => true && l.subject? == some x && (PS.marks c.G xt).contains l.type) := by
      rw [← node_keep k hq]; exact hl
    obtain ⟨hlG, hlF⟩ := List.mem_filter.1 hl'
    simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at hlF
    exact ⟨l, hlG, child_kept k hq hlG hlF.1 hlF.2, rfl, rfl⟩

theorem acc_G : ∀ b ∈ c.G, Acc (Up c.G) b.id := by
  intro b hb
  apply acc_of_chainAtom (fun a ha b hb hid => k.uniq ha hb hid) (c.G.length + 1 + 1)
  rw [Rules.chainAtom, k.find_self hb]
  dsimp only
  cases hl : b.link with
  | none => rfl
  | some p =>
    obtain ⟨s, o⟩ := p
    dsimp only
    have hG := (k.parts hb).2.1
    unfold Rules.danglingOf at hG
    rw [hl] at hG
    simp only [List.append_eq_nil_iff] at hG
    have hhas := (k.link_has hb hl).1
    have := hG.2
    simp only [hhas, Bool.true_and] at this
    revert this
    cases Rules.chainAtom c.G (c.G.length + 1) s <;> simp

theorem chain_kept_G : ∀ bs x xt, Kept c x xt →
    IsChain c.G (PS.marks c.G) (fun _ => true) x xt bs → ∀ b ∈ bs, b ∈ c.G ∧ b.id ∉ c.C := by
  intro bs
  induction bs with
  | nil => intros; simp_all
  | cons b bs ih =>
    intro x xt hq hc
    cases hc with
    | cons h1 _ h3 h4 hc' =>
      have hbC := child_kept k hq h1 h3 h4
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨h1, hbC⟩
      · exact ih b.id b.type ⟨b, h1, hbC, rfl, rfl⟩ hc' z hz

theorem entries_fuel_G {y : Element} (hy : y ∈ c.G) (hyC : y.id ∉ c.C) :
    entriesF c.G (PS.marks c.G) (fun _ => true) (c.P.length + 1) y.id y.type =
      entriesF c.G (PS.marks c.G) (fun _ => true) (c.G.length + 1) y.id y.type := by
  have hP : c.P.length = (c.G.filter (fun e => !c.C.contains e.id)).length + c.N.length := by
    rw [CommitWf.P_eq k.shp k.nl, List.length_append]
  have hG := List.length_filter_le (fun e => !c.C.contains e.id) c.G
  refine entriesF_fuel _ _ _ ((c.G.filter (fun e => !c.C.contains e.id)).length + 1) y.id y.type _ _ ?_
    (by omega) (by omega)
  intro bs hc
  have hkept := chain_kept_G k bs y.id y.type ⟨y, hy, hyC, rfl, rfl⟩ hc
  have hnd := chain_nodup_up (acc_G k) bs y.id y.type (acc_G k y hy) hc
  have hnd' : bs.Nodup :=
    List.Pairwise.of_map (·.id) (fun a b h hab => h (hab ▸ rfl)) (List.nodup_cons.1 hnd).2
  have := hnd'.length_le_of_subset (l₂ := c.G.filter (fun e => !c.C.contains e.id))
    (fun b hb => List.mem_filter.2 ⟨(hkept b hb).1, by simpa using (hkept b hb).2⟩)
  omega

/-- A kept live version has the same content id after the commit. -/
theorem idOk_keep {e : Element} (he : e ∈ c.G) (hC : e.id ∉ c.C) :
    CommitWf.idOkB c.H c.P e = CommitWf.idOkB c.H c.G e := by
  have hE : entriesF c.P (PS.marks c.P) (fun _ => true) (c.P.length + 1) e.id e.type =
      entriesF c.G (PS.marks c.G) (fun _ => true) (c.G.length + 1) e.id e.type := by
    rw [entries_keep k he hC, entries_fuel_G k he hC]
  unfold CommitWf.idOkB keyEntryOf
  rw [hE, k.isKeyLink_keep he hC,
    k.marks_keep (List.any_eq_true.2 ⟨e, (List.mem_filter.1 he).1, by simp⟩)]
  cases hl : e.link with
  | none => rfl
  | some p =>
    obtain ⟨s, o⟩ := p
    have hs := (k.cas e he hC s o hl).1
    have hf := k.find_some_of_has (k.link_has he hl).1
    simp only
    rw [CommitWf.keep_find_eq k.shp k.nl hs hf]

/-! ### Content addressing -/

omit k in
theorem caAny_congr {g : Graph} {v w : Element} (ht : v.type = w.type) (hl : v.link = w.link) :
    caAny g v = caAny g w := by
  unfold caAny Element.isAtom; rw [ht, hl]

theorem caAny_old (hI : RI c.g) {v : Element} (hv : v ∈ c.g) (h : caAny c.post (closeAt c.C c.t v) = true) :
    caAny c.g v = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNU⟩ := k.all
  unfold caAny at h ⊢
  simp only [Element.isAtom, closeAt_link, closeAt_type] at h
  rw [marks_old k hv] at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Element.isAtom]; exact Bool.or_eq_true_iff.2 (.inl h)
  · refine Bool.or_eq_true_iff.2 (.inr ?_)
    cases hl : v.link with
    | none => rw [hl] at h; cases h
    | some p =>
      obtain ⟨s, o⟩ := p
      rw [hl] at h
      simp only at h ⊢
      obtain ⟨w, hw, hw'⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq] at hw'
      rcases (mem_post k).1 hw with ⟨w0, hw0, rfl⟩ | hwN
      · rw [closeAt_id, closeAt_type, marks_old k hw0] at hw'
        exact List.any_eq_true.2 ⟨w0, hw0, by simp [hw'.1, List.contains_iff_mem.1 hw'.2]⟩
      · obtain ⟨e', he', hid, -⟩ := hI.refs v hv s (subj_krefs hl)
        have ht := (hNU w (k.nN w hwN) e' he' (by rw [hid, hw'.1])).2.1
        rw [← ht, marks_old k he'] at hw'
        exact List.any_eq_true.2 ⟨e', he', by simp [hid, List.contains_iff_mem.1 hw'.2]⟩

theorem ca_new (hSp : SameFields c.post) {e : Element} (he : e ∈ c.N) (h : caAny c.post e = true) :
    PS.isContentAddressed c.P e = true := by
  unfold caAny at h
  unfold PS.isContentAddressed
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Bool.or_eq_true_iff.2 (.inl h)
  · refine Bool.or_eq_true_iff.2 (.inr ?_)
    cases hl : e.link with
    | none => rw [hl] at h; cases h
    | some p =>
      obtain ⟨s, o⟩ := p
      rw [hl] at h
      simp only at h
      obtain ⟨w, hw, hw'⟩ := List.any_eq_true.1 h
      simp only [Bool.and_eq_true, beq_iff_eq] at hw'
      have hhas := refs_present (N_dang k e he) (subj_krefs hl)
      obtain ⟨s0, hf⟩ := find_of_has hhas
      have hs0 : s0 ∈ c.post := (List.mem_filter.1 (List.mem_of_find?_eq_some hf)).1
      have hst := (hSp s0 hs0 w hw (by rw [PS.find_id hf, hw'.1])).2.1
      unfold PS.isKeyLink
      rw [hl]
      simp only [PS.typeOf, hf, Option.map_some, hst]
      exact hw'.2

/-- Content-addressed versions of one id agree on key content after the commit. -/
theorem key_post (hI : RI c.g) (hS : SameFields c.g)
    (hK : ∀ v ∈ c.g, ∀ w ∈ c.g, v.id = w.id → caAny c.g v = true →
      keyContent c.g (PS.marks c.g.liveSet) (fun l => l.tx.start == v.tx.start) v =
      keyContent c.g (PS.marks c.g.liveSet) (fun l => l.tx.start == w.tx.start) w) :
    ∀ v ∈ c.post, ∀ w ∈ c.post, v.id = w.id → caAny c.post v = true →
      keyContent c.post (PS.marks c.post.liveSet) (fun l => l.tx.start == v.tx.start) v =
      keyContent c.post (PS.marks c.post.liveSet) (fun l => l.tx.start == w.tx.start) w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hIC, -, -⟩ := k.all
  have hSp := same_post k hI hS
  have hIC' : ∀ e ∈ c.N, PS.isContentAddressed c.P e = true → ∀ v ∈ c.g, v.id = e.id →
      keyContent c.post (PS.marks c.post.liveSet) (fun l => l.tx.start == v.tx.start) (closeAt c.C c.t v) =
      keyContent c.post (PS.marks c.post.liveSet) (fun l => l.tx.start == e.tx.start) e := by
    intro e he hca v hv hid
    rw [kc_old k hI _ hv, k.ntx e he]
    exact hIC e (k.nN e he) hca v hv hid
  intro a ha b hb hid hca
  rcases (mem_post k).1 ha with ⟨a0, ha0, rfl⟩ | haN <;>
    rcases (mem_post k).1 hb with ⟨b0, hb0, rfl⟩ | hbN
  · rw [closeAt_id, closeAt_id] at hid
    rw [closeAt_start, closeAt_start, kc_old' k hI ha0, kc_old' k hI hb0]
    exact hK a0 ha0 b0 hb0 hid (caAny_old k hI ha0 hca)
  · have hSf := hSp _ ha b hb hid
    rw [closeAt_id] at hid
    have hcaB : caAny c.post b = true := by rw [← caAny_congr hSf.2.1 hSf.2.2]; exact hca
    rw [closeAt_start]
    exact hIC' b hbN (ca_new k hSp hbN hcaB) a0 ha0 hid
  · rw [closeAt_id] at hid
    rw [closeAt_start]
    exact (hIC' a haN (ca_new k hSp haN hca) b0 hb0 hid.symm).symm
  · have := post_uniqLive k hI a ha b hb (N_live k haN) (N_live k hbN) hid
    subst this; rfl

end Commit

end CI

/-- The invariant a commit carries besides `WF`: `CI.RI` (live ids are unique,
the ids a version names have a version that ends no earlier, the subject chains
of one commit are acyclic), versions of one id agree on home, type and link,
and versions of one id that are content-addressed (in the sense of `caAny`)
agree on key content, each read in the transaction that wrote it. Unlike
`noCollisionB` it does not depend on the subject of a key Link being live
(`Sc.commit_preserves_wf_needs_reachability`). -/
structure KInv (_H : Bytes → Bytes) (g : Graph) : Prop where
  ri : CI.RI g
  same : CI.SameFields g
  key : ∀ v ∈ g, ∀ w ∈ g, v.id = w.id → caAny g v = true →
    keyContent g (PS.marks g.liveSet) (fun l => l.tx.start == v.tx.start) v =
    keyContent g (PS.marks g.liveSet) (fun l => l.tx.start == w.tx.start) w

/-- What a commit adds to `CommitWfKeep`: the content ids (`idOkB`) of the
content-addressed live versions it keeps, and `KInv` after it. -/
theorem commit_rest {c : Cand} (hk : CommitWf.K c) (hI : KInv c.H c.g) :
    (∀ e ∈ c.G, e.id ∉ c.C → isPreludeId e.id = false → CommitWf.idOkB c.H c.P e = true) ∧
      KInv c.H c.post := by
  refine ⟨fun e he hC hp => ?_,
    ⟨CI.post_ri hk hI.ri, CI.same_post hk hI.ri hI.same, CI.key_post hk hI.ri hI.same hI.key⟩⟩
  rw [CI.idOk_keep hk he hC]
  obtain ⟨-, -, -, -, -, hpre⟩ := hk.parts he
  rcases hpre with h | ⟨-, hkh⟩
  · rw [hp] at h; cases h
  · rw [CommitWf.keyHashOk_eq] at hkh
    simp only [Bool.and_eq_true] at hkh
    exact hkh.2

/-- `KInv` passes to a subgraph with the same live set, whose versions keep
their key content and that keeps `CI.RI` (compaction is one). -/
theorem KInv.sub {H : Bytes → Bytes} {g g' : Graph} (hI : KInv H g) (hsub : ∀ e ∈ g', e ∈ g)
    (hlive : g'.liveSet = g.liveSet) (hri : CI.RI g')
    (hkc : ∀ v ∈ g', keyContent g' (PS.marks g.liveSet) (fun l => l.tx.start == v.tx.start) v =
      keyContent g (PS.marks g.liveSet) (fun l => l.tx.start == v.tx.start) v) : KInv H g' := by
  refine ⟨hri, fun v hv w hw => hI.same v (hsub v hv) w (hsub w hw), fun v hv w hw hid hca => ?_⟩
  rw [hlive, hkc v hv, hkc w hw]
  refine hI.key v (hsub v hv) w (hsub w hw) hid ?_
  unfold caAny at hca ⊢
  rw [hlive] at hca
  rcases Bool.or_eq_true_iff.1 hca with h | h
  · exact Bool.or_eq_true_iff.2 (.inl h)
  · refine Bool.or_eq_true_iff.2 (.inr ?_)
    split at h
    · obtain ⟨u, hu, h'⟩ := List.any_eq_true.1 h
      exact List.any_eq_true.2 ⟨u, hsub u hu, h'⟩
    · cases h

end Metastrudel
