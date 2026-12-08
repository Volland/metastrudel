import Metastrudel.ViewWf

/-!
# Lemmas for compaction

The invariant `RInv` that every graph a store reaches keeps (`Compaction.lean`
states reachability as `StoreReachable`): closed versions have a non-empty
transaction interval, ids have at most one live version, every version a
version names ends no earlier than it, a live `domain`/`range` link names a
type, a link that a key mark makes part of its subject's key content ends no
earlier than the subject, and the subject chains of the versions of one commit
are acyclic. `RInv` is proved for `base` and kept by every commit here
(`RInv.commit`), without `commit_preserves_wf`.
-/
namespace Metastrudel

/-- The ids a version names besides its home and type: its subject, and its
object when that is an element. -/
def Element.refs (e : Element) : List Id :=
  match e.link with
  | some (s, .ref o) => [s, o]
  | some (s, .val _) => [s]
  | none => []

set_option linter.unusedSectionVars false

namespace CL
open Metastrudel.Eval Metastrudel.Typing

/-- `a`'s transaction interval ends no later than `b`'s (an open end is last). -/
def stopLe (a b : Element) : Bool :=
  match a.tx.stop, b.tx.stop with
  | _, none => true
  | none, some _ => false
  | some x, some y => decide (x ≤ y)

/-- The parent of a version's (id, start) node: its subject, at the same start. -/
def Par (g : Graph) (p q : Id × Timestamp) : Prop :=
  ∃ b ∈ g, b.id = q.1 ∧ b.tx.start = q.2 ∧ b.subject? = some p.1 ∧ p.2 = q.2

/-- The invariant of the graphs a store reaches. -/
structure RInv (g : Graph) : Prop where
  stopGt : ∀ e ∈ g, ∀ s, e.tx.stop = some s → e.tx.start < s
  uniqLive : ∀ a ∈ g, ∀ b ∈ g, a.live = true → b.live = true → a.id = b.id → a = b
  refs : ∀ e ∈ g, ∀ x ∈ e.refs, ∃ e' ∈ g, e'.id = x ∧ stopLe e e' = true
  domType : ∀ e ∈ g, e.live = true → (e.type = P.domain ∨ e.type = P.range) →
    ∀ s x, e.link = some (s, .ref x) → PS.isType g.liveSet x = true
  keyEnd : ∀ a ∈ g, ∀ b ∈ g, b.subject? = some a.id → b.tx.start = a.tx.start →
    (PS.marks g.liveSet a.type).contains b.type = true → stopLe a b = true
  acc : ∀ b ∈ g, Acc (Par g) (b.id, b.tx.start)

/-! ## Generic lemmas -/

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

/-! ## The cascade is closed -/

theorem cascade_closed' (g : Graph) (R : List Id) :
    ∀ l ∈ g.liveSet, l.id ∉ cascade g R → ∀ s o, l.link = some (s, o) →
      s ∉ cascade g R ∧ ∀ x, o = .ref x → x ∈ cascade g R → (l.type = P.domain ∨ l.type = P.range) := by
  intro l hl hid s o hlk
  unfold cascade at hid ⊢
  rw [mem_sortIds] at hid
  have hfix := cascadeF_fix g.liveSet (g.liveSet.length + 1)
    (dedupIds (R.filter g.isLive)) (by
      have := List.length_filter_le (fun x => !(dedupIds (R.filter g.isLive)).contains x)
        (g.liveSet.map (·.id))
      simp only [List.length_map] at this; omega)
  unfold cascadeStep at hfix
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hfix
  have := hfix l hl
  rw [hlk] at this
  simp only at this
  have hid' : (cascadeF g.liveSet (g.liveSet.length + 1) (dedupIds (R.filter g.isLive))).contains l.id = false := by
    simpa using hid
  simp only [hid', Bool.not_false, Bool.true_and, Bool.or_eq_true, not_or] at this
  refine ⟨?_, ?_⟩
  · rw [mem_sortIds]; simpa using this.1
  · intro x hx hxC
    rw [mem_sortIds] at hxC
    subst hx
    have h2 := this.2
    simp only [Bool.and_eq_true, not_and, Bool.not_eq_true'] at h2
    have := h2 (by simpa using hxC)
    by_cases hd : l.type = P.domain
    · exact Or.inl hd
    · right; revert this; simp [hd]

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
theorem closeAt_refs (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).refs = e.refs := by
  unfold Element.refs; rw [closeAt_link]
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

theorem refs_named {e : Element} {x : Id} (hx : x ∈ e.refs) :
    x ∈ [e.type, e.home] ++ (match e.link with
      | some (s, .ref o) => [s, o] | some (s, .val _) => [s] | none => []) := by
  unfold Element.refs at hx
  apply List.mem_append_right
  split at hx <;> simp_all

theorem refs_present {S : List Element} {e : Element} (h : Rules.danglingOf S e = []) {x : Id} (hx : x ∈ e.refs) :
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

theorem markedType_key {S : List Element} {e : Element} {ty l : Id} (hk : e.type = P.key)
    (hl : e.link = some (ty, .ref l)) : Rules.markedType S e = some ty := by
  simp [Rules.markedType, hk, Element.subject?, hl]

/-! ## One commit keeps `RInv` -/

section Step
variable {c : Cand} (hs : c.Shaped) (hk : Rules.all c = []) (hNt : ∀ e ∈ c.N, e.tx = ⟨c.t, none⟩)
  (ht : c.g.lastTx < c.t) (hC : c.C = cascade c.g c.R) (hI : RInv c.g)
include hs hk hNt ht

theorem N_live {e : Element} (he : e ∈ c.N) : e.live = true := by
  simp [Element.live, Interval.isOpen, hNt e he]

theorem N_mem_P {e : Element} (he : e ∈ c.N) : e ∈ c.P :=
  (mem_P hs).2 (Or.inr ⟨he, N_live hs hk hNt ht he⟩)

theorem N_N' : ∀ e ∈ c.N, e ∈ Rules.N' c := by
  obtain ⟨-, hMal, hDang, -⟩ := (Rules.all_eq_nil_iff c).1 hk
  intro e he
  have hm := (Rules.malformed.check_iff c).2 hMal
  unfold Rules.malformed.check Rules.malformed at hm
  rw [violIf_isEmpty] at hm
  have hm' : Rules.malformedEl c.P e = false := by simpa using hm e he
  unfold Rules.N'
  refine List.mem_filter.2 ⟨he, ?_⟩
  simp [hm', hDang e he hm']

theorem N_dang : ∀ e ∈ c.N, Rules.danglingOf c.P e = [] := by
  obtain ⟨-, hMal, hDang, -⟩ := (Rules.all_eq_nil_iff c).1 hk
  intro e he
  have hm := (Rules.malformed.check_iff c).2 hMal
  unfold Rules.malformed.check Rules.malformed at hm
  rw [violIf_isEmpty] at hm
  exact hDang e he (by simpa using hm e he)

theorem old_start {e : Element} (he : e ∈ c.g) : e.tx.start < c.t := by
  have := start_le_lastTx he; omega

theorem mem_post {e : Element} : e ∈ c.post ↔ (∃ e0 ∈ c.g, e = closeAt c.C c.t e0) ∨ e ∈ c.N := by
  rw [hs, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨e0, h0, rfl⟩ | h)
    · exact Or.inl ⟨e0, h0, rfl⟩
    · exact Or.inr h
  · rintro (⟨e0, h0, rfl⟩ | h)
    · exact Or.inl ⟨e0, h0, rfl⟩
    · exact Or.inr h

theorem post_start_t {e : Element} (he : e ∈ c.post) (h : e.tx.start = c.t) : e ∈ c.N := by
  rcases (mem_post hs hk hNt ht).1 he with ⟨e0, h0, rfl⟩ | h'
  · rw [closeAt_start] at h; have := old_start hs hk hNt ht h0; omega
  · exact h'

/-- An old live version that the commit does not retract stays. -/
theorem old_live {a0 : Element} (h : (closeAt c.C c.t a0).live = true) :
    a0.live = true ∧ a0.id ∉ c.C ∧ closeAt c.C c.t a0 = a0 := by
  have := closeAt_live.1 h
  exact ⟨this.1, this.2, closeAt_of_not (fun h' => this.2 h'.2)⟩

include hI in
theorem post_uniqLive : ∀ a ∈ c.post, ∀ b ∈ c.post, a.live = true → b.live = true → a.id = b.id → a = b := by
  have hDup := ((Rules.all_eq_nil_iff c).1 hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN' := N_N' hs hk hNt ht
  -- an old live version and an assert never share an id
  have hon : ∀ a0 ∈ c.g, a0.live = true → a0.id ∉ c.C → ∀ b ∈ c.N, b.id ≠ a0.id := by
    intro a0 h0 hl hnc b hb hid
    have hx : b.id ∈ dedupIds ((Rules.N' c).map (·.id)) :=
      (mem_dedupIds _ _).2 (List.mem_map.2 ⟨b, hN' b hb, rfl⟩)
    have := (hDup b.id hx).1 (by simp only [Graph.isLive, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; exact ⟨a0, h0, hl, hid.symm⟩)
    exact hnc (hid ▸ this)
  intro a ha b hb hla hlb hid
  rcases (mem_post hs hk hNt ht).1 ha with ⟨a0, ha0, rfl⟩ | haN <;>
    rcases (mem_post hs hk hNt ht).1 hb with ⟨b0, hb0, rfl⟩ | hbN
  · obtain ⟨l1, n1, e1⟩ := old_live hs hk hNt ht hla
    obtain ⟨l2, n2, e2⟩ := old_live hs hk hNt ht hlb
    rw [e1, e2] at hid ⊢; exact hI.uniqLive a0 ha0 b0 hb0 l1 l2 hid
  · obtain ⟨l1, n1, e1⟩ := old_live hs hk hNt ht hla
    rw [e1] at hid; exact absurd hid.symm (hon a0 ha0 l1 n1 b hbN)
  · obtain ⟨l2, n2, e2⟩ := old_live hs hk hNt ht hlb
    rw [e2] at hid; exact absurd hid (hon b0 hb0 l2 n2 a haN)
  · refine Classical.byContradiction fun hne => ?_
    have hx : a.id ∈ dedupIds ((Rules.N' c).map (·.id)) :=
      (mem_dedupIds _ _).2 (List.mem_map.2 ⟨a, hN' a haN, rfl⟩)
    have h2 := (hDup a.id hx).2
    have := two_of_ne (l := (Rules.N' c).filter (·.id == a.id))
      (List.mem_filter.2 ⟨hN' a haN, beq_self_eq_true _⟩)
      (List.mem_filter.2 ⟨hN' b hbN, by rw [hid]; exact beq_self_eq_true _⟩) hne
    omega

theorem post_stopGt (hI : RInv c.g) : ∀ e ∈ c.post, ∀ s, e.tx.stop = some s → e.tx.start < s := by
  intro e he s hst
  rcases (mem_post hs hk hNt ht).1 he with ⟨e0, h0, rfl⟩ | hN
  · rw [closeAt_stop] at hst; rw [closeAt_start]
    split at hst
    · cases hst; exact old_start hs hk hNt ht h0
    · exact hI.stopGt e0 h0 s hst
  · rw [hNt e hN] at hst; cases hst

include hI in
theorem post_domType : ∀ e ∈ c.post, e.live = true → (e.type = P.domain ∨ e.type = P.range) →
    ∀ s x, e.link = some (s, .ref x) → PS.isType c.post.liveSet x = true := by
  obtain ⟨-, -, -, -, -, -, hMS, -, -, -, -, -, -, hTIU, -⟩ := (Rules.all_eq_nil_iff c).1 hk
  have hN' := N_N' hs hk hNt ht
  have huP := post_uniqLive hs hk hNt ht hI
  intro e he hl hty s x hlk
  rcases (mem_post hs hk hNt ht).1 he with ⟨e0, h0, rfl⟩ | hN
  · obtain ⟨l0, n0, e0eq⟩ := old_live hs hk hNt ht hl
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
    have hfP := keep_find hs hxC hfG
    show PS.isType c.P x = true
    rw [isType_congr (S' := c.G) (by simp [PS.typeOf, hfP, hfG])]
    exact hT
  · exact shapeOk_domain hty hlk (hMS e (hN' e hN) (needsShape_domain hty hlk))

include hC hI in
theorem post_refs : ∀ e ∈ c.post, ∀ x ∈ e.refs, ∃ e' ∈ c.post, e'.id = x ∧ stopLe e e' = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hTIU, -⟩ := (Rules.all_eq_nil_iff c).1 hk
  intro e he x hx
  rcases (mem_post hs hk hNt ht).1 he with ⟨e0, h0, rfl⟩ | hN
  · rw [closeAt_refs] at hx
    obtain ⟨e1, h1, hid, hle⟩ := hI.refs e0 h0 x hx
    refine ⟨closeAt c.C c.t e1, (mem_post hs hk hNt ht).2 (Or.inl ⟨e1, h1, rfl⟩), by rw [closeAt_id, hid], ?_⟩
    unfold stopLe at hle ⊢
    rw [closeAt_stop, closeAt_stop]
    by_cases hc1 : e1.live = true ∧ e1.id ∈ c.C
    · rw [ite_pos' hc1]
      by_cases hc0 : e0.live = true ∧ e0.id ∈ c.C
      · rw [ite_pos' hc0]; simp
      · rw [ite_neg' hc0]
        cases hs0 : e0.tx.stop with
        | some s0 => have := stop_le_lastTx h0 hs0; simp; omega
        | none =>
          exfalso
          have hl0 : e0.live = true := by simp [Element.live, Interval.isOpen, hs0]
          have hn0 : e0.id ∉ c.C := fun h => hc0 ⟨hl0, h⟩
          have hG0 : e0 ∈ c.G := List.mem_filter.2 ⟨h0, hl0⟩
          unfold Element.refs at hx
          split at hx
          · rename_i s o hlk
            have hcl := cascade_closed' c.g c.R e0 hG0 (hC ▸ hn0) s (.ref o) hlk
            rw [← hC] at hcl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hcl.1 (hid ▸ hc1.2)
            · have hdr := hcl.2 x rfl (hid ▸ hc1.2)
              have hT := hI.domType e0 h0 hl0 hdr s x hlk
              exact hn0 (hTIU x (hid ▸ hc1.2) hT e0 hG0 (Or.inr ⟨hdr, by simp [Element.object?, hlk]⟩))
          · rename_i s v hlk
            have hcl := cascade_closed' c.g c.R e0 hG0 (hC ▸ hn0) s (.val v) hlk
            rw [← hC] at hcl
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
  · have hp := refs_present (N_dang hs hk hNt ht e hN) hx
    obtain ⟨e', he', hid⟩ := has_iff.1 hp
    have he'P := (mem_P hs).1 he'
    refine ⟨e', ?_, hid, stopLe_of_live ?_⟩
    · rcases he'P with ⟨hG, hn⟩ | ⟨hN', -⟩
      · obtain ⟨hg, hl⟩ := List.mem_filter.1 hG
        exact (mem_post hs hk hNt ht).2 (Or.inl ⟨e', hg, (closeAt_of_not (fun h => hn h.2)).symm⟩)
      · exact (mem_post hs hk hNt ht).2 (Or.inr hN')
    · rcases he'P with ⟨hG, -⟩ | ⟨-, hl⟩
      · exact (List.mem_filter.1 hG).2
      · exact hl

theorem markBlocked_of {e : Element} {a : Bool} {t : Id} (h : ∃ v ∈ c.g, v.type = t) :
    Rules.markBlocked c e a t = true := by
  obtain ⟨v, hv, hvt⟩ := h
  simp only [Rules.markBlocked, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact Or.inl ⟨v, hv, hvt⟩

/-- A key mark changes only on a type with no version before the commit. -/
theorem marks_P_mem {ty : Id} (hty : ∃ v ∈ c.g, v.type = ty) (l : Id) :
    l ∈ PS.marks c.P ty ↔ l ∈ PS.marks c.G ty := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hKM, -⟩ := (Rules.all_eq_nil_iff c).1 hk
  have hN' := N_N' hs hk hNt ht
  rw [mem_marks, mem_marks]
  constructor
  · rintro ⟨e, he, hkey, hl⟩
    rcases (mem_P hs).1 he with ⟨hG, -⟩ | ⟨hN, -⟩
    · exact ⟨e, hG, hkey, hl⟩
    · have := hKM.1 e (hN' e hN) ty (markedType_key hkey hl)
      rw [markBlocked_of hs hk hNt ht hty] at this; cases this
  · rintro ⟨e, he, hkey, hl⟩
    by_cases hC : e.id ∈ c.C
    · have := hKM.2 e he hC ty (markedType_key hkey hl)
      rw [markBlocked_of hs hk hNt ht hty] at this; cases this
    · exact ⟨e, (mem_P hs).2 (Or.inl ⟨he, hC⟩), hkey, hl⟩

theorem marks_P_contains {ty : Id} (hty : ∃ v ∈ c.g, v.type = ty) (l : Id) :
    (PS.marks c.P ty).contains l = (PS.marks c.G ty).contains l := by
  have := marks_P_mem hs hk hNt ht hty l
  cases h1 : (PS.marks c.P ty).contains l <;> cases h2 : (PS.marks c.G ty).contains l <;>
    simp_all

include hI in
theorem post_keyEnd : ∀ a ∈ c.post, ∀ b ∈ c.post, b.subject? = some a.id → b.tx.start = a.tx.start →
    (PS.marks c.post.liveSet a.type).contains b.type = true → stopLe a b = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hKS, -⟩ := (Rules.all_eq_nil_iff c).1 hk
  intro a ha b hb hsub hst hm
  rcases (mem_post hs hk hNt ht).1 hb with ⟨b0, hb0, rfl⟩ | hbN
  rotate_left
  · exact stopLe_of_live (N_live hs hk hNt ht hbN)
  rcases (mem_post hs hk hNt ht).1 ha with ⟨a0, ha0, rfl⟩ | haN
  rotate_left
  · rw [closeAt_start, (hNt a haN)] at hst; have := old_start hs hk hNt ht hb0; simp at hst; omega
  rw [closeAt_subject, closeAt_id] at hsub
  rw [closeAt_start, closeAt_start] at hst
  rw [closeAt_type, closeAt_type] at hm
  have hm' : (PS.marks c.G a0.type).contains b0.type = true := by
    rw [← marks_P_contains hs hk hNt ht ⟨a0, ha0, rfl⟩]; exact hm
  have hle := hI.keyEnd a0 ha0 b0 hb0 hsub hst hm'
  unfold stopLe at hle ⊢
  rw [closeAt_stop, closeAt_stop]
  by_cases hcb : b0.live = true ∧ b0.id ∈ c.C
  · rw [ite_pos' hcb]
    by_cases hca : a0.live = true ∧ a0.id ∈ c.C
    · rw [ite_pos' hca]; simp
    · rw [ite_neg' hca]
      cases hs0 : a0.tx.stop with
      | some s0 => have := stop_le_lastTx ha0 hs0; simp; omega
      | none =>
        exfalso
        have hl0 : a0.live = true := by simp [Element.live, Interval.isOpen, hs0]
        have hG0 : a0 ∈ c.G := List.mem_filter.2 ⟨ha0, hl0⟩
        have hGb : b0 ∈ c.G := List.mem_filter.2 ⟨hb0, hcb.1⟩
        have hkl : PS.isKeyLink c.G b0 = true := by
          unfold PS.isKeyLink
          cases hlk : b0.link with
          | none => simp [Element.subject?, hlk] at hsub
          | some p =>
            obtain ⟨s, o⟩ := p
            simp only [Element.subject?, hlk, Option.map_some, Option.some.injEq] at hsub
            subst hsub
            have hf : PS.find c.G a0.id = some a0 := find_live_unique hG0 (fun x hx => (List.mem_filter.1 hx).2)
              (fun x hx y hy => hI.uniqLive x (List.mem_filter.1 hx).1 y (List.mem_filter.1 hy).1)
            simp only [PS.typeOf, hf, Option.map_some]
            exact hm'
        exact hca ⟨hl0, hKS.2 b0 hGb hcb.2 hkl a0.id hsub⟩
  · rw [ite_neg' hcb]
    by_cases hca : a0.live = true ∧ a0.id ∈ c.C
    · rw [ite_pos' hca]
      have hl1 := live_of_stopLe (by unfold stopLe; exact hle) hca.1
      have : b0.tx.stop = none := by simpa [Element.live, Interval.isOpen] using hl1
      simp [this]
    · rw [ite_neg' hca]; exact hle

theorem par_post {p q : Id × Timestamp} (h : Par c.post p q) :
    (q.2 < c.t ∧ Par c.g p q ∧ p.2 < c.t) ∨ (q.2 = c.t ∧ ∃ w ∈ c.N, w.id = q.1 ∧ w.subject? = some p.1 ∧ p.2 = c.t) := by
  obtain ⟨w, hw, hid, hst, hsub, hp2⟩ := h
  rcases (mem_post hs hk hNt ht).1 hw with ⟨w0, hw0, rfl⟩ | hwN
  · left
    rw [closeAt_start] at hst; rw [closeAt_id] at hid; rw [closeAt_subject] at hsub
    have := old_start hs hk hNt ht hw0
    exact ⟨hst ▸ this, ⟨w0, hw0, hid, hst, hsub, hp2⟩, by omega⟩
  · right
    rw [hNt w hwN] at hst
    exact ⟨hst.symm, w, hwN, hid, hsub, by simp at hst; omega⟩

include hI in
theorem chain_acc : ∀ n s, Rules.chainAtom c.P n s = true → Acc (Par c.post) (s, c.t) := by
  have huP := post_uniqLive hs hk hNt ht hI
  intro n
  induction n with
  | zero => intro s h; simp [Rules.chainAtom] at h
  | succ n ih =>
    intro s h
    constructor
    intro p hp
    rcases par_post hs hk hNt ht hp with ⟨h1, -⟩ | ⟨-, w, hwN, hwid, hwsub, hp2⟩
    · simp at h1
    simp only [Rules.chainAtom] at h
    split at h
    · cases h
    · rename_i e hf
      have heP : e ∈ c.P := List.mem_of_find?_eq_some hf
      have hid : e.id = s := PS.find_id hf
      have hwP := N_mem_P hs hk hNt ht hwN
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
  have huP := post_uniqLive hs hk hNt ht hI
  intro b hb
  rcases (mem_post hs hk hNt ht).1 hb with ⟨b0, hb0, rfl⟩ | hbN
  · rw [closeAt_id, closeAt_start]
    refine acc_transport (R := Par c.g) (P := fun q => q.2 < c.t) ?_ (hI.acc b0 hb0) (old_start hs hk hNt ht hb0)
    intro p q hpq hq
    rcases par_post hs hk hNt ht hpq with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd hq (by omega)
  · rw [(hNt b hbN)]
    constructor
    intro p hp
    rcases par_post hs hk hNt ht hp with ⟨h1, -⟩ | ⟨-, w, hwN, hwid, hwsub, hp2⟩
    · simp at h1
    have hwP := N_mem_P hs hk hNt ht hwN
    have hbP := N_mem_P hs hk hNt ht hbN
    have hwb : w = b := huP w (List.mem_filter.1 hwP).1 b (List.mem_filter.1 hbP).1
      (List.mem_filter.1 hwP).2 (List.mem_filter.1 hbP).2 hwid
    subst hwb
    have hpe : p = (p.1, c.t) := by rw [← hp2]
    rw [hpe]
    have hd := N_dang hs hk hNt ht w hwN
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
        exact chain_acc hs hk hNt ht hI _ _ this
      · constructor
        intro p' hp'
        rcases par_post hs hk hNt ht hp' with ⟨h1, -⟩ | ⟨-, w', hw'N, hw'id, -, -⟩
        · simp at h1
        exact absurd (has_iff.2 ⟨w', N_mem_P hs hk hNt ht hw'N, hw'id⟩) hhas

include hC hI in
/-- One accepted commit keeps the invariant. -/
theorem post_rinv : RInv c.post :=
  ⟨post_stopGt hs hk hNt ht hI, post_uniqLive hs hk hNt ht hI, post_refs hs hk hNt ht hC hI,
   post_domType hs hk hNt ht hI, post_keyEnd hs hk hNt ht hI, post_acc hs hk hNt ht hI⟩

end Step


/-- Every accepted commit keeps `RInv`. -/
theorem RInv.of_commit {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult}
    (hI : RInv g) (h : Metastrudel.commit H g d clock = .ok (g', r)) : RInv g' := by
  unfold Metastrudel.commit at h
  simp only at h
  split at h
  · simp at h
  · rename_i hk
    split at h
    · simp at h; rw [← h.1]; exact hI
    · simp at h; rw [← h.1]
      exact post_rinv (mkCand_shaped H g d _) hk (mkCand_N_tx H g d _) (txTime_gt g clock) rfl hI

/-! ## Key entries over a filtered graph -/

/-- A chain of key entries below `(x, xt)`: each link's subject is the previous one. -/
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

/-- The key content of a version kept by `r` is the same over the graph filtered
by `r`, when `r` keeps what ends no earlier than what it keeps. -/
theorem keyContent_filter {S : List Element} (hI : RInv S) {M : Id → List Id}
    (hM : ∀ a ∈ S, ∀ y, (M a.type).contains y = (PS.marks (Graph.liveSet S) a.type).contains y)
    {r : Element → Bool} (hr : ∀ a ∈ S, ∀ b ∈ S, r a = true → stopLe a b = true → r b = true)
    {v : Element} (hv : v ∈ S) (hrv : r v = true) :
    keyContent (S.filter r) M (fun l => l.tx.start == v.tx.start) v =
      keyContent S M (fun l => l.tx.start == v.tx.start) v := by
  have hcl : ∀ a ∈ S, r a = true → (a.tx.start == v.tx.start) = true → ∀ b ∈ S, (b.tx.start == v.tx.start) = true →
      b.subject? = some a.id → (M a.type).contains b.type = true → r b = true := by
    intro a ha hra hsa b hb hsb hsub hm
    have hst : b.tx.start = a.tx.start := by simp at hsa hsb; rw [hsa, hsb]
    exact hr a ha b hb hra (hI.keyEnd a ha b hb hsub hst (by rw [← hM a ha]; exact hm))
  unfold keyContent
  have hsv : (v.tx.start == v.tx.start) = true := beq_self_eq_true _
  rw [entriesF_filter S M _ r hcl _ v hv hrv hsv]
  have hlen : (S.filter r).length ≤ S.length := List.length_filter_le _ _
  rw [entriesF_fuel S M (fun l => l.tx.start == v.tx.start) ((S.filter r).length + 1) v.id v.type
    ((S.filter r).length + 1) (S.length + 1) ?_ (Nat.le_refl _) (by omega)]
  intro bs hbs
  have hkept := chain_kept hcl bs v hv hrv hsv hbs
  have hnd := chain_nodup hI.acc bs v.id v.type (hI.acc v hv) hbs
  have hnd' : bs.Nodup :=
    List.Pairwise.of_map (·.id) (fun a b h hab => h (hab ▸ rfl)) (List.nodup_cons.1 hnd).2
  have := hnd'.length_le_of_subset (l₂ := S.filter r) (fun b hb => List.mem_filter.2 (hkept b hb))
  omega

/-! ## The initial graph -/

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
theorem base_refs : ∀ e ∈ base, ∀ x ∈ e.refs, ∃ e' ∈ base, e'.id = x ∧ stopLe e e' = true := by decide +kernel
theorem base_domType : ∀ e ∈ base, (e.type = P.domain ∨ e.type = P.range) →
    ∀ s x, e.link = some (s, .ref x) → PS.isType (Graph.liveSet base) x = true := by
  have h : base.all (fun e => !(e.type == P.domain || e.type == P.range) || match e.link with
      | some (_, .ref x) => PS.isType (Graph.liveSet base) x | _ => true) = true := by decide +kernel
  intro e he ht s x hl
  have := List.all_eq_true.1 h e he
  rcases ht with ht | ht <;> simpa [ht, hl] using this
theorem base_depth : ∀ b ∈ base, depthB base 8 b.id b.tx.start = true := by decide +kernel

theorem base_rinv : RInv base where
  stopGt e he s hs := by rw [base_stops e he] at hs; cases hs
  uniqLive a ha b hb _ _ h := base_uniqLive a ha b hb h
  refs := base_refs
  domType e he _ ht s x hl := base_domType e he ht s x hl
  keyEnd a _ b hb _ _ _ := stopLe_of_live (by simp [Element.live, Interval.isOpen, base_stops b hb])
  acc b hb := acc_of_depthB base 8 _ _ (base_depth b hb)

/-! ## Sorting kernel violations -/

def RuleRef.ofIndex (n : Nat) : RuleRef :=
  if n < 20 then .kernel (RuleId.all.getD n .unknownId)
  else if n < 30 then .typing (TypingRuleId.all.getD (n - 20) .allowedType)
  else .checker (CheckerRuleId.all.getD (n - 30) .externalShape)

theorem RuleRef.ofIndex_index (r : RuleRef) : RuleRef.ofIndex r.index = r := by
  cases r with
  | kernel r => cases r <;> rfl
  | typing r => cases r <;> rfl
  | checker r => cases r <;> rfl

theorem RuleRef.index_inj {a b : RuleRef} (h : a.index = b.index) : a = b := by
  rw [← RuleRef.ofIndex_index a, ← RuleRef.ofIndex_index b, h]

theorem map_raw_inj : ∀ (a b : List Id), a.map (fun i => (i.raw : Int)) = b.map (fun i => (i.raw : Int)) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hx : x = y := by cases x; cases y; simp only [Int.natCast_inj] at h; rw [h.1]
    rw [hx, map_raw_inj xs ys h.2]

theorem key_inj_kernel {a b : Violation} (ha : a.source = .kernel) (hb : b.source = .kernel) (h : a.key = b.key) :
    a = b := by
  obtain ⟨sa, ra, ea, ca⟩ := a
  obtain ⟨sb, rb, eb, cb⟩ := b
  simp only at ha hb; subst ha; subst hb
  simp only [Violation.key, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨hr, h⟩ := h
  have hr' : ra = rb := RuleRef.index_inj (by omega)
  subst hr'
  cases ca <;> cases cb <;> simp at h
  · rw [map_raw_inj _ _ h]
  · rename_i x y; obtain ⟨hxy, h⟩ := h
    have : x = y := by cases x; cases y; simp only [Int.natCast_inj] at hxy; rw [hxy]
    subst this; rw [map_raw_inj _ _ h]

/-- Strictly ordered by key. -/
def VLt (a b : Violation) : Prop := a.key ≤ b.key ∧ a ≠ b

theorem dedupAdj_sorted : ∀ (l : List Violation), l.Pairwise (fun a b => decide (a.key ≤ b.key) = true) →
    (∀ a ∈ l, a.source = .kernel) → (dedupAdj l).Pairwise VLt
  | [], _, _ => by simp [dedupAdj]
  | [a], _, _ => by simp [dedupAdj]
  | a :: b :: rest, hp, hk => by
    have ih := dedupAdj_sorted (b :: rest) (List.pairwise_cons.1 hp).2 (fun x hx => hk x (by simp [hx]))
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
      · have hbx : b.key ≤ a.key := by simpa using (List.pairwise_cons.1 (List.pairwise_cons.1 hp).2).1 a hr
        have hab' : a.key ≤ b.key := by simpa using (List.pairwise_cons.1 hp).1 b (by simp)
        exact hab (key_inj_kernel (hk a (by simp)) (hk b (by simp)) (List.le_antisymm hab' hbx))

theorem sortViolations_sorted (L : List Violation) (hk : ∀ a ∈ L, a.source = .kernel) :
    (sortViolations L).Pairwise VLt := by
  unfold sortViolations
  apply dedupAdj_sorted
  · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact List.le_trans h1 h2)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact List.le_total _ _) L
  · intro a ha; exact hk a ((List.mergeSort_perm L _).mem_iff.1 ha)

theorem mem_dedupAdj_iff' {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ dedupAdj l ↔ x ∈ l
  | [], x => by simp [dedupAdj]
  | [a], x => by simp [dedupAdj]
  | a :: b :: rest, x => by
    have ih := mem_dedupAdj_iff' (b :: rest) x
    simp only [dedupAdj]
    split
    · rename_i h; subst h; rw [ih]; simp
    · rw [List.mem_cons, ih]; exact List.mem_cons.symm

theorem mem_sortViolations_iff {L : List Violation} {v : Violation} : v ∈ sortViolations L ↔ v ∈ L := by
  unfold sortViolations
  rw [mem_dedupAdj_iff', List.mem_mergeSort]

theorem eq_of_VLt {l₁ l₂ : List Violation} (hk₁ : ∀ a ∈ l₁, a.source = .kernel) (hk₂ : ∀ a ∈ l₂, a.source = .kernel)
    (h₁ : l₁.Pairwise VLt) (h₂ : l₂.Pairwise VLt) (hm : ∀ v, v ∈ l₁ ↔ v ∈ l₂) : l₁ = l₂ := by
  have nd₁ : l₁.Nodup := h₁.imp (fun h => h.2)
  have nd₂ : l₂.Nodup := h₂.imp (fun h => h.2)
  apply List.Perm.eq_of_pairwise (le := VLt) _ h₁ h₂ ((List.perm_ext_iff_of_nodup nd₁ nd₂).2 hm)
  intro a b ha hb hab hba
  exact absurd (key_inj_kernel (hk₁ a ha) (hk₂ b hb) (List.le_antisymm hab.1 hba.1)) hab.2

/-- Filtering a sorted kernel violation set depends only on the filtered input. -/
theorem filter_sortViolations {L L' : List Violation} (hk : ∀ a ∈ L, a.source = .kernel)
    (hk' : ∀ a ∈ L', a.source = .kernel) (p : Violation → Bool) (h : L.filter p = L'.filter p) :
    (sortViolations L).filter p = (sortViolations L').filter p := by
  apply eq_of_VLt
  · intro a ha; exact hk a (mem_sortViolations_iff.1 (List.mem_filter.1 ha).1)
  · intro a ha; exact hk' a (mem_sortViolations_iff.1 (List.mem_filter.1 ha).1)
  · exact (sortViolations_sorted L hk).filter p
  · exact (sortViolations_sorted L' hk').filter p
  · intro v
    rw [List.mem_filter, List.mem_filter, mem_sortViolations_iff, mem_sortViolations_iff, ← List.mem_filter, h,
      List.mem_filter]

/-! ## Every kernel violation names its rule -/

def KV (r : RuleId) (l : List Violation) : Prop := ∀ v ∈ l, v.source = .kernel ∧ v.rule = .kernel r

theorem KV_violIf {α} {r : RuleId} {l : List α} {b : α → Bool} {f : α → Id} {g : α → List Id} {h : α → Option Id} :
    KV r (violIf l b (fun x => kv r (f x) (g x) (h x))) := by
  intro v hv; obtain ⟨x, -, rfl⟩ := mem_violIf hv; exact ⟨rfl, rfl⟩

theorem KV_append {r : RuleId} {a b : List Violation} (ha : KV r a) (hb : KV r b) : KV r (a ++ b) := by
  intro v hv; rcases List.mem_append.1 hv with h | h
  · exact ha v h
  · exact hb v h

theorem KV_filterMap {α} {r : RuleId} {l : List α} {f : α → Option Violation}
    (h : ∀ x v, f x = some v → v.source = .kernel ∧ v.rule = .kernel r) : KV r (l.filterMap f) := by
  intro v hv; obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hv; exact h x v hx

section
variable (c : Cand)

theorem kv_unknownId : KV .unknownId (Rules.unknownId c) := KV_violIf
theorem kv_malformed : KV .malformed (Rules.malformed c) := KV_violIf
theorem kv_danglingRef : KV .danglingRef (Rules.danglingRef c) := KV_violIf
theorem kv_idKind : KV .idKind (Rules.idKind c) := KV_violIf
theorem kv_layer : KV .layer (Rules.layer c) := KV_violIf
theorem kv_prelude : KV .prelude (Rules.prelude c) := KV_append KV_violIf KV_violIf
theorem kv_metaShape : KV .metaShape (Rules.metaShape c) := KV_violIf
theorem kv_subCycle : KV .subCycle (Rules.subCycle c) := by
  unfold Rules.subCycle
  apply KV_filterMap; intro x v h; split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩
theorem kv_home : KV .home (Rules.home c) := KV_violIf
theorem kv_homeInUse : KV .homeInUse (Rules.homeInUse c) := by
  unfold Rules.homeInUse
  apply KV_filterMap; intro x v h; split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  · cases h
theorem kv_memberType : KV .memberType (Rules.memberType c) := by
  unfold Rules.memberType
  apply KV_filterMap; intro x v h; split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩
theorem kv_contextType : KV .contextType (Rules.contextType c) := by
  unfold Rules.contextType
  apply KV_filterMap; intro x v h; split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩
theorem kv_containment : KV .containment (Rules.containment c) := KV_violIf
theorem kv_typeInUse : KV .typeInUse (Rules.typeInUse c) := by
  unfold Rules.typeInUse
  apply KV_filterMap; intro x v h; split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  · cases h
theorem kv_keyMark : KV .keyMark (Rules.keyMark c) := by
  unfold Rules.keyMark
  apply KV_filterMap; intro x v h
  obtain ⟨e, a, t?⟩ := x
  cases t? with
  | none => simp at h
  | some t =>
    by_cases hb : Rules.markBlocked c e a t = true
    · simp [hb] at h; subst h; exact ⟨rfl, rfl⟩
    · simp [hb] at h
theorem kv_keyHash : KV .keyHash (Rules.keyHash c) := KV_violIf
theorem kv_keyStable : KV .keyStable (Rules.keyStable c) := KV_append KV_violIf KV_violIf
theorem kv_idCollision : KV .idCollision (Rules.idCollision c) := KV_violIf
theorem kv_duplicateId : KV .duplicateId (Rules.duplicateId c) := KV_violIf
theorem kv_noUpdate : KV .noUpdate (Rules.noUpdate c) := KV_violIf

end

end CL
end Metastrudel
