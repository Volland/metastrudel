import Metastrudel.Laws
import Metastrudel.Vocab

/-!
# Well-formedness and the laws of commit

`WF` is the conjunction of every state rule of [[kernel-invariants]] over the
live elements of a graph. Then: layers, home and membership on well-formed
graphs, and the laws of `commit`.
-/
namespace Metastrudel

/-! ## Layers -/

/-- The Prop form of [[kernel-invariants#^layer]]. -/
def LayerOk (S : List Element) (e : Element) : Prop :=
  ∃ l, layer S e = some l ∧
    (if e.isAtom then PS.isAtomType S e.type else PS.isLinkType S e.type) = true ∧
    (l = .meta_ ∨ ∃ te lt, PS.find S e.type = some te ∧ layer S te = some lt ∧ l.rank < lt.rank)

-- @tg: verifies:: [[openspec:kernel#Layer rule]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^layer-fn]] {level: proof}
theorem layer_check_iff (S : List Element) (e : Element) : layerOk S e = true ↔ LayerOk S e := by
  unfold layerOk LayerOk
  cases hl : layer S e with
  | none => simp
  | some l =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.some.injEq, exists_eq_left']
    apply and_congr_right'
    apply or_congr_right
    cases hf : PS.find S e.type with
    | none => simp
    | some te =>
      cases ht : layer S te with
      | none => simp [ht]
      | some lt => simp [ht]

/-! ## Membership -/

/-- The Prop form of membership: home, or the object of a present Membership link. -/
def Member (S : List Element) (m x : Id) : Prop :=
  (∃ e, PS.find S x = some e ∧ e.home = m) ∨
  (∃ l ∈ S, PS.isMembershipType S l.type = true ∧ l.link = some (m, .ref x) ∧ PS.has S x = true)

-- @tg: verifies:: [[openspec:kernel#Membership]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Global view]] {level: proof}
theorem member_check_iff (S : List Element) (m x : Id) : memberB S m x = true ↔ Member S m x := by
  unfold memberB Member
  cases hf : PS.find S x <;> simp [and_assoc]

theorem find_of_mem_unique (S : List Element) (e : Element) (he : e ∈ S)
    (hu : ∀ e' ∈ S, e'.id = e.id → e' = e) : PS.find S e.id = some e := by
  unfold PS.find
  induction S with
  | nil => simp at he
  | cons x xs ih =>
    simp only [List.find?_cons]
    by_cases hx : x.id = e.id
    · simp [hx, hu x (by simp) hx]
    · have hb : (x.id == e.id) = false := by simpa using hx
      simp only [hb]
      apply ih
      · simp at he; rcases he with rfl | h
        · exact absurd rfl hx
        · exact h
      · intro e' h' hid; exact hu e' (by simp [h']) hid

-- @tg: verifies:: [[openspec:kernel#Membership]] {level: proof}
/-- Home implies member: in a state where ids are unique, every present
element is a member of its home. -/
theorem member_of_home (S : List Element) (e : Element) (he : e ∈ S)
    (hu : ∀ e' ∈ S, e'.id = e.id → e' = e) : memberB S e.home e.id = true := by
  rw [member_check_iff]; exact Or.inl ⟨e, find_of_mem_unique S e he hu, rfl⟩

/-- Membership is not transitive: Root's members are what Root homes (ADR 0028). -/
example : memberB [preludeAtom P.Root P.Context, ⟨70004, P.Root, P.Context, none, Interval.always, preludeTx⟩,
    ⟨70001, 70004, P.Type_, none, Interval.always, preludeTx⟩] P.Root 70001 = false := by decide

/-! ## Well-formed graphs -/

/-- Two versions of one id have disjoint transaction intervals. -/
def disjointTx (a b : Element) : Bool :=
  a.id != b.id || match a.tx.stop, b.tx.stop with
    | some ea, some eb => decide (ea ≤ b.tx.start) || decide (eb ≤ a.tx.start)
    | some ea, none => decide (ea ≤ b.tx.start)
    | none, some eb => decide (eb ≤ a.tx.start)
    | none, none => false

def pairwiseB {α} (f : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (f x) && pairwiseB f xs

/-- Every state rule for one live element of a graph. -/
def wfEl (H : Bytes → Bytes) (g : Graph) (S : List Element) (e : Element) : Bool :=
  !Rules.malformedEl S e && (Rules.danglingOf S e).isEmpty && layerOk S e && homeOk S e &&
  (Rules.exceeded g S e).isEmpty &&
  (isPreludeId e.id ||
    ((!e.id.isReserved || shipped.contains e) && (needsShape S e → shapeOk S e) &&
     (PS.isContentAddressed S e == e.id.isHashed) && Rules.keyHashOk H S e))

/-- Content ids: every version of a content-addressed id has one key content. -/
def noCollisionB (g : Graph) (S : List Element) : Bool :=
  pairwiseB (fun v w => v.id != w.id || !(PS.isContentAddressed S v) ||
    keyContent g (PS.marks S) (fun l => l.tx.start == v.tx.start) v ==
    keyContent g (PS.marks S) (fun l => l.tx.start == w.tx.start) w) g

/-- The executable well-formedness check. -/
def WF.check (H : Bytes → Bytes) (g : Graph) : Bool :=
  let S := g.liveSet
  prelude.all (fun p => g.contains p) &&
  pairwiseB disjointTx g &&
  S.all (wfEl H g S) &&
  (Rules.subOfLinks S).all (fun l => !PS.descends S (Rules.linkEnds l).2 (Rules.linkEnds l).1) &&
  noCollisionB g S

/-- A well-formed graph: the prelude is present, versions of one id are
disjoint (so at most one is live), every live element satisfies every
element rule, `sub_of` is acyclic, and there is no content-id collision. -/
def WF (H : Bytes → Bytes) (g : Graph) : Prop :=
  let S := g.liveSet
  (∀ p ∈ prelude, p ∈ g) ∧
  pairwiseB disjointTx g = true ∧
  (∀ e ∈ S, wfEl H g S e = true) ∧
  (∀ l ∈ Rules.subOfLinks S, PS.descends S (Rules.linkEnds l).2 (Rules.linkEnds l).1 = false) ∧
  noCollisionB g S = true

theorem WF.check_iff (H : Bytes → Bytes) (g : Graph) : WF.check H g = true ↔ WF H g := by
  simp only [WF.check, WF, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.not_eq_true']
  simp only [and_assoc]

instance (H : Bytes → Bytes) (g : Graph) : Decidable (WF H g) :=
  decidable_of_iff _ (WF.check_iff H g)

-- @tg: verifies:: [[openspec:kernel#Prelude]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Well-formed graphs]] {level: proof}
-- @tg: verifies:: [[kernel-invariants#^prelude-table]] {level: proof}
-- @tg: verifies:: [[openspec:typing#Refinement predicates]] {level: proof}
/-- The shipped prelude is well-formed (by decision, evaluated by the kernel). -/
theorem prelude_wf : WF blake3 prelude := by decide +kernel

-- @tg: verifies:: [[openspec:query-codec#Shipped q: vocabulary]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Prelude]] {level: proof}
/-- The initial graph, the prelude followed by the shipped `q:` vocabulary, is
well-formed (by decision, evaluated by the kernel). -/
theorem base_wf : WF blake3 base := by decide +kernel

-- @tg: verifies:: [[openspec:kernel#Layers]] {level: proof}
/-- Every live element of a well-formed graph has a layer. -/
theorem layer_some_of_wf {H : Bytes → Bytes} {g : Graph} (hw : WF H g) :
    ∀ e ∈ g.liveSet, (layer g.liveSet e).isSome := by
  intro e he
  have h := hw.2.2.1 e he
  simp only [wfEl, Bool.and_eq_true] at h
  obtain ⟨l, hl, -⟩ := (layer_check_iff _ _).1 h.1.1.1.2
  simp [hl]

-- @tg: verifies:: [[openspec:kernel#Layer rule]] {level: proof}
/-- Outside Meta, the declared type of a live element of a well-formed graph
is in a strictly higher layer. -/
theorem universe_strict {H : Bytes → Bytes} {g : Graph} (hw : WF H g) :
    ∀ e ∈ g.liveSet, ∀ l, layer g.liveSet e = some l → l ≠ .meta_ →
      ∃ te lt, PS.find g.liveSet e.type = some te ∧ layer g.liveSet te = some lt ∧ l.rank < lt.rank := by
  intro e he l hl hm
  have h := hw.2.2.1 e he
  simp only [wfEl, Bool.and_eq_true] at h
  obtain ⟨l', hl', -, hor⟩ := (layer_check_iff _ _).1 h.1.1.1.2
  rw [hl] at hl'; cases hl'
  rcases hor with h | h
  · exact absurd h hm
  · exact h

-- @tg: verifies:: [[openspec:kernel#Home]] {level: proof}
/-- In a well-formed graph, the home chain of every live element reaches Root. -/
theorem home_reaches_root {H : Bytes → Bytes} {g : Graph} (hw : WF H g) :
    ∀ e ∈ g.liveSet, homeReach g.liveSet (g.liveSet.length + 1) e.home = true := by
  intro e he
  have h := hw.2.2.1 e he
  simp only [wfEl, Bool.and_eq_true, homeOk] at h
  exact h.1.1.2.2

/-! ## The laws of commit -/

/-- The fields a version never changes after it is stored. -/
def Element.stable (e : Element) : Id × Id × Id × Option (Id × Term) × Interval × Timestamp :=
  (e.id, e.home, e.type, e.link, e.valid, e.tx.start)

theorem closeAt_stable (C : List Id) (t : Timestamp) (e : Element) : (closeAt C t e).stable = e.stable := by
  unfold closeAt Element.stable; split <;> rfl

theorem mkCand_post (H g d t) : (mkCand H g d t).post = g.map (closeAt (mkCand H g d t).C t) ++ (mkCand H g d t).N := rfl

theorem mkCand_N_tx (H g d t) : ∀ e ∈ (mkCand H g d t).N, e.tx = ⟨t, none⟩ := by
  intro e he
  simp only [mkCand] at he
  have := List.mem_eraseDups.1 he
  simp only [List.mem_filter, List.mem_map] at this
  obtain ⟨⟨n, _, rfl⟩, _⟩ := this
  rfl

/-- The shape of every successful commit: either nothing changes, or the
graph is the old one with some transaction intervals closed at `t`, plus new
versions that start at `t`. -/
theorem commit_shape {H g d clock g' r} (h : commit H g d clock = .ok (g', r)) :
    g' = g ∨ ∃ C N, g' = g.map (closeAt C (txTime g clock)) ++ N ∧ ∀ e ∈ N, e.tx = ⟨txTime g clock, none⟩ := by
  unfold commit at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h; exact Or.inl h.1.symm
    · simp at h
      exact Or.inr ⟨_, _, h.1.symm, mkCand_N_tx H g d _⟩

-- @tg: verifies:: [[openspec:kernel#Immutability]] {level: proof}
-- @tg: verifies:: [[openspec:kernel#Re-assertion creates a version]] {level: proof}
/-- Commit only closes transaction intervals: every earlier version is still
there, at the same position, with the same id, home, type, link, valid
interval and transaction start, and a closed transaction end stays closed. -/
theorem apply_preserves_fields {H g d clock g' r} (h : commit H g d clock = .ok (g', r)) :
    g.length ≤ g'.length ∧ ∀ i (hi : i < g.length) (hi' : i < g'.length),
      (g'[i]'hi').stable = (g[i]'hi).stable ∧
      (∀ e, (g[i]'hi).tx.stop = some e → (g'[i]'hi').tx.stop = some e) := by
  rcases commit_shape h with rfl | ⟨C, N, rfl, -⟩
  · exact ⟨Nat.le_refl _, fun i hi _ => ⟨rfl, fun _ h => h⟩⟩
  · refine ⟨by simp, fun i hi hi' => ?_⟩
    have hget : (g.map (closeAt C (txTime g clock)) ++ N)[i]'(by simp; omega) =
        closeAt C (txTime g clock) (g[i]'hi) := by
      rw [List.getElem_append_left (by simpa using hi)]; simp
    rw [hget]
    refine ⟨closeAt_stable _ _ _, fun e he => ?_⟩
    unfold closeAt; split
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      simp [Element.live, Interval.isOpen, he] at hc
    · exact he

theorem txTime_gt (g : Graph) (clock : Timestamp) : g.lastTx < txTime g clock := by
  unfold txTime; exact Int.lt_of_lt_of_le (Int.lt_add_one_iff.2 (Int.le_refl _)) (Int.le_max_right _ _)

theorem visible_closeAt (C : List Id) (t : Timestamp) (a : AsOf) (e : Element) (ha : a.txTime < t) :
    visible a (closeAt C t e) = visible a e := by
  unfold closeAt; split
  · rename_i hc
    simp only [Bool.and_eq_true, Element.live, Interval.isOpen, Option.isNone_iff_eq_none] at hc
    cases a with
    | tx t0 => simp only [AsOf.txTime] at ha; simp [visible, Interval.contains, hc.1]; omega
    | bitemporal v t0 => simp only [AsOf.txTime] at ha; simp [visible, Interval.contains, hc.1]; grind
  · rfl

theorem view_close_stable (C : List Id) (t : Timestamp) (a : AsOf) (ha : a.txTime < t) :
    ∀ g : Graph, ((g.map (closeAt C t)).filter (visible a)).map Element.stable =
      (g.filter (visible a)).map Element.stable
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons, visible_closeAt C t a x ha]
    split <;> simp [closeAt_stable, view_close_stable C t a ha xs]

-- @tg: verifies:: [[openspec:kernel#Commits preserve the past]] {level: proof}
/-- Reads as of any time before a commit's transaction time see the same
versions before and after the commit (the transaction end of a version that
the commit retracts becomes known; every other field is unchanged). -/
theorem commit_monotone_time {H g d clock g' r} (h : commit H g d clock = .ok (g', r)) :
    ∀ a : AsOf, a.txTime < txTime g clock → (view g' a).map Element.stable = (view g a).map Element.stable := by
  intro a ha
  rcases commit_shape h with rfl | ⟨C, N, rfl, hN⟩
  · rfl
  · unfold view
    rw [List.filter_append]
    have hn : N.filter (visible a) = [] := by
      rw [List.filter_eq_nil_iff]; intro e he
      have := hN e he
      cases a with
      | tx t0 => simp only [AsOf.txTime] at ha; simp [visible, Interval.contains, this]; omega
      | bitemporal v t0 => simp only [AsOf.txTime] at ha; simp [visible, Interval.contains, this]; omega
    rw [hn, List.append_nil]
    exact view_close_stable C _ a ha g

end Metastrudel
