import Metastrudel.CompactionLemmas

/-!
# Compaction

Compaction removes the versions whose transaction interval ended strictly
before a horizon `h` (design D1 of `add-persistent-stores`). It is a function,
not a judgment, so it has no Prop/Bool pair; its laws relate it to `view`,
`lastTx`, `WF` and `commit`. `Db` is the store-level state: a graph and its
horizon, which starts at `Timestamp.min` and never decreases.
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Metastrudel

/-- A version survives compaction to `h` unless its transaction interval ended
strictly before `h`. -/
def retained (h : Timestamp) (e : Element) : Bool :=
  match e.tx.stop with
  | none => true
  | some t => decide (h ≤ t)

/-- Compaction to horizon `h`. -/
def compact (h : Timestamp) (g : Graph) : Graph := g.filter (retained h)

inductive CompactError
  | futureHorizon (h last : Timestamp)
  deriving DecidableEq, Repr

inductive ViewError
  | futureView (t last : Timestamp)
  | compactedView (t horizon : Timestamp)
  deriving DecidableEq, Repr

/-- A store's state: its graph and its compaction horizon. -/
structure Db where
  graph : Graph
  horizon : Timestamp
  deriving DecidableEq, Repr

namespace Db

/-- A store that has never compacted: the horizon is `Timestamp.min`, never `0`. -/
def empty (g : Graph) : Db := ⟨g, Timestamp.min⟩

/-- Compact to `h`: refused past the last commit; the horizon reached is
`max horizon h`; the result also counts the versions removed. -/
def compact (db : Db) (h : Timestamp) : Except CompactError (Db × Nat) :=
  if h > db.graph.lastTx then .error (.futureHorizon h db.graph.lastTx)
  else
    let h' := max db.horizon h
    let g' := Metastrudel.compact h' db.graph
    .ok (⟨g', h'⟩, db.graph.length - g'.length)

/-- Compaction clamped by the transaction times of the open views `vs`. -/
def compactClamped (db : Db) (h : Timestamp) (vs : List Timestamp) : Except CompactError (Db × Nat) :=
  db.compact (vs.foldl min h)

/-- A view of the store: refused below the horizon and after the last commit,
otherwise the M0 as-of filter. -/
def view (db : Db) (a : AsOf) : Except ViewError (List Element) :=
  if a.txTime < db.horizon then .error (.compactedView a.txTime db.horizon)
  else if a.txTime > db.graph.lastTx then .error (.futureView a.txTime db.graph.lastTx)
  else .ok (Metastrudel.view db.graph a)

end Db

/-! ## Laws -/

theorem retained_of_live {h : Timestamp} {e : Element} (he : e.live = true) : retained h e = true := by
  unfold Element.live Interval.isOpen at he
  unfold retained
  cases hs : e.tx.stop <;> simp_all

-- @tg: verifies:: [[openspec:store#Compaction removes closed history]] {level: proof}
-- @tg: verifies:: [[openspec:store#Retraction never deletes]] {level: proof}
theorem compact_removes_exactly {h : Timestamp} {g : Graph} {e : Element} :
    e ∈ compact h g ↔ e ∈ g ∧ retained h e = true := by
  simp [compact, List.mem_filter]

/-- Compaction keeps every live version. -/
theorem compact_liveSet (h : Timestamp) (g : Graph) : (compact h g).liveSet = g.liveSet := by
  unfold compact Graph.liveSet
  rw [List.filter_filter]
  congr 1; funext e
  cases hl : e.live
  · simp
  · simp [retained_of_live hl]

theorem retained_max (h₁ h₂ : Timestamp) (e : Element) :
    (retained h₂ e && retained h₁ e) = retained (max h₁ h₂) e := by
  unfold retained
  cases e.tx.stop with
  | none => rfl
  | some t => by_cases a : h₁ ≤ t <;> by_cases b : h₂ ≤ t <;> simp [a, b, Int.max_le] <;> omega

-- @tg: verifies:: [[openspec:store#Compaction horizon]] {level: proof}
-- @tg: verifies:: [[openspec:persistence#Policy runs are batched]] {level: proof}
theorem compact_compose (h₁ h₂ : Timestamp) (g : Graph) :
    compact h₂ (compact h₁ g) = compact (max h₁ h₂) g := by
  unfold compact
  rw [List.filter_filter]
  congr 1; funext e
  exact retained_max h₁ h₂ e

-- @tg: verifies:: [[openspec:store#Compaction is idempotent]] {level: proof}
-- @tg: verifies:: [[openspec:persistence#Policy runs are idempotent and survive crashes]] {level: proof}
theorem compact_idem (h : Timestamp) (g : Graph) : compact h (compact h g) = compact h g := by
  rw [compact_compose, Int.max_self]

theorem retained_of_visible {h : Timestamp} {a : AsOf} {e : Element}
    (hle : h ≤ a.txTime) (hv : visible a e = true) : retained h e = true := by
  have hc : e.tx.contains a.txTime = true := by
    cases a <;> simp_all [visible, AsOf.txTime]
  unfold Interval.contains at hc
  unfold retained
  cases hs : e.tx.stop with
  | none => rfl
  | some t => simp_all; omega

-- @tg: verifies:: [[openspec:store#Compaction preserves views at or above the horizon]] {level: proof}
theorem compact_visible {h : Timestamp} {a : AsOf} (g : Graph) (hle : h ≤ a.txTime) :
    view (compact h g) a = view g a := by
  unfold view compact
  rw [List.filter_filter]
  congr 1; funext e
  cases hv : visible a e
  · simp
  · simp [retained_of_visible hle hv]

/-! ## Reachable graphs

`WF` constrains live versions only, so the laws below about closed history
(`compact_lastTx`, `compact_closed`, `compact_preserves_wf`,
`compact_commit_accepts`, `compact_violations_agree`) are stated for the graphs
a store reaches, as `view_wf` is (`CompactionCex` shows two `WF` graphs where
they fail). A store interleaves commits and compactions, and a commit after a
compaction may be accepted where the uncompacted graph rejects it (ADR 0056),
so reachability takes both steps. -/

/-- The graphs a store reaches from `base` by commits and compactions. -/
inductive StoreReachable (H : Bytes → Bytes) : Graph → Prop
  | base : StoreReachable H base
  | commit {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult} :
      StoreReachable H g → Metastrudel.commit H g d clock = .ok (g', r) → StoreReachable H g'
  | compact {g : Graph} {h : Timestamp} :
      StoreReachable H g → h ≤ g.lastTx → StoreReachable H (Metastrudel.compact h g)

open CL in
theorem retained_of_stopLe {h : Timestamp} {a b : Element} (ha : retained h a = true) (hab : stopLe a b = true) :
    retained h b = true := by
  unfold retained at *; unfold stopLe at hab
  cases hA : a.tx.stop <;> cases hB : b.tx.stop <;> simp_all <;> omega

open CL in
theorem rinv_compact {g : Graph} (h : Timestamp) (hI : RInv g) : RInv (compact h g) := by
  have hm : ∀ {e}, e ∈ compact h g → e ∈ g := fun he => (compact_removes_exactly.1 he).1
  refine ⟨fun e he => hI.stopGt e (hm he), fun a ha b hb => hI.uniqLive a (hm ha) b (hm hb), ?_, ?_, ?_, ?_⟩
  · intro e he x hx
    obtain ⟨heg, hr⟩ := compact_removes_exactly.1 he
    obtain ⟨e', he', hid, hle⟩ := hI.refs e heg x hx
    exact ⟨e', compact_removes_exactly.2 ⟨he', retained_of_stopLe hr hle⟩, hid, hle⟩
  · intro e he; rw [compact_liveSet]; exact hI.domType e (hm he)
  · intro a ha b hb; rw [compact_liveSet]; exact hI.keyEnd a (hm ha) b (hm hb)
  · intro b hb
    refine acc_transport (R := Par g) (P := fun _ => True) ?_ (hI.acc b (hm hb)) trivial
    intro p q ⟨w, hw, h1, h2, h3, h4⟩ _
    exact ⟨⟨w, hm hw, h1, h2, h3, h4⟩, trivial⟩

open CL in
theorem StoreReachable.rinv {H : Bytes → Bytes} {g : Graph} (h : StoreReachable H g) : RInv g := by
  induction h with
  | base => exact base_rinv
  | commit _ hc ih => exact RInv.of_commit ih hc
  | compact _ _ ih => exact rinv_compact _ ih

open CL in
theorem compact_lastTx_of {g : Graph} {h : Timestamp} (hI : RInv g) (hl : h ≤ g.lastTx) :
    (compact h g).lastTx = g.lastTx := by
  apply Int.le_antisymm
  · exact lastTx_le (lastTx_nonneg g) (fun e he => le_lastTx (compact_removes_exactly.1 he).1)
  · rcases lastTx_attained g with h0 | ⟨e, he, hf⟩
    · rw [h0]; exact lastTx_nonneg _
    · have hr : retained h e = true := by
        unfold retained
        cases hs : e.tx.stop with
        | none => rfl
        | some s =>
          have := hI.stopGt e he s hs
          rw [hs] at hf; simp at hf
          simp; omega
      rw [← hf]; exact le_lastTx (compact_removes_exactly.2 ⟨he, hr⟩)

-- @tg: verifies:: [[openspec:store#Commits after compaction]] {level: proof}
-- @tg: verifies:: [[openspec:store#Transaction time]] {level: proof}
/-- Compaction to a horizon at or before the last commit keeps the last
commit's time: the last commit asserted a version that starts then or closed
one that ends then, and both are retained. -/
theorem compact_lastTx {H : Bytes → Bytes} {g : Graph} {h : Timestamp} (hr : StoreReachable H g)
    (hl : h ≤ g.lastTx) : (compact h g).lastTx = g.lastTx :=
  compact_lastTx_of hr.rinv hl

-- @tg: verifies:: [[openspec:store#Compaction keeps the graph well-formed]] {level: proof}
/-- Every id a retained version names has a retained version: what it names
ends no earlier than it (the cascade, `type-in-use`). -/
theorem compact_closed {H : Bytes → Bytes} {g : Graph} {h : Timestamp} (_wf : WF H g) (hr : StoreReachable H g)
    (_hl : h ≤ g.lastTx) : ∀ e ∈ compact h g, ∀ x ∈ e.refs, ∃ e' ∈ compact h g, e'.id = x := by
  intro e he x hx
  obtain ⟨e', he', hid, -⟩ := (rinv_compact h hr.rinv).refs e he x hx
  exact ⟨e', he', hid⟩

theorem pairwiseB_filter_congr {α} {f f' : α → α → Bool} {q : α → Bool} :
    ∀ l : List α, pairwiseB f l = true → (∀ a ∈ l, ∀ b ∈ l, q a = true → q b = true → f' a b = f a b) →
      pairwiseB f' (l.filter q) = true
  | [], _, _ => rfl
  | x :: xs, hp, hc => by
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at hp
    have ih := pairwiseB_filter_congr xs hp.2 (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb]))
    rw [List.filter_cons]
    split
    · rename_i hq
      simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true, ih, and_true]
      intro y hy
      have hy' := List.mem_filter.1 hy
      rw [hc x (by simp) y (by simp [hy'.1]) hq hy'.2]; exact hp.1 y hy'.1
    · exact ih

theorem versionAt_compact {h : Timestamp} {g : Graph} {x : Id} {t : Timestamp} {v : Element}
    (hv : Rules.versionAt g x t = some v) (hl : v.live = true) : Rules.versionAt (compact h g) x t = some v := by
  unfold Rules.versionAt compact at *
  exact CL.find?_filter_of_some _ _ _ hv (retained_of_live hl)

theorem within_compact {h : Timestamp} {g : Graph} {e : Element} (he : e.tx.stop = none) (x : Id) (b : Bool)
    (hw : (match Rules.versionAt g x e.tx.start with
      | some v => (!b || e.valid.sub v.valid) && e.tx.sub v.tx | none => false) = true) :
    (match Rules.versionAt (compact h g) x e.tx.start with
      | some v => (!b || e.valid.sub v.valid) && e.tx.sub v.tx | none => false) = true := by
  cases hv : Rules.versionAt g x e.tx.start with
  | none => rw [hv] at hw; cases hw
  | some v =>
    rw [hv] at hw
    have hs : (e.tx.sub v.tx) = true := by simp only [Bool.and_eq_true] at hw; exact hw.2
    have hvl : v.live = true := by
      unfold Interval.sub at hs; rw [he] at hs
      cases hvs : v.tx.stop <;> simp_all [Element.live, Interval.isOpen]
    rw [versionAt_compact hv hvl]; exact hw

theorem ite_nil_iff {c : Bool} {s : Id} : ((if c = true then [] else [s]) : List Id) = [] ↔ c = true := by
  cases c <;> simp

theorem exceeded_compact {h : Timestamp} {g : Graph} {S : List Element} {e : Element} (he : e.live = true)
    (hx : Rules.exceeded g S e = []) : Rules.exceeded (compact h g) S e = [] := by
  have hst : e.tx.stop = none := by simpa [Element.live, Interval.isOpen] using he
  unfold Rules.exceeded at hx ⊢
  cases hl : e.link with
  | none => rfl
  | some p =>
    obtain ⟨s, o⟩ := p
    rw [hl] at hx
    simp only [List.append_eq_nil_iff] at hx ⊢
    obtain ⟨h1, h2⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [ite_nil_iff] at h1 ⊢; exact within_compact hst s true h1
    · cases o with
      | val _ => rfl
      | ref y =>
        simp only at h2 ⊢
        rw [ite_nil_iff] at h2 ⊢; exact within_compact hst y _ h2

theorem prelude_live : ∀ p ∈ prelude, p.live = true := by decide

-- @tg: verifies:: [[openspec:store#Compaction keeps the graph well-formed]] {level: proof}
/-- Compaction of a reachable well-formed graph is well-formed. -/
theorem compact_preserves_wf {H : Bytes → Bytes} {g : Graph} {h : Timestamp} (wf : WF H g)
    (hr : StoreReachable H g) (_hl : h ≤ g.lastTx) : WF H (compact h g) := by
  have hI := hr.rinv
  obtain ⟨h1, h2, h3, h4, h5⟩ := wf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact compact_removes_exactly.2 ⟨h1 p hp, retained_of_live (prelude_live p hp)⟩
  · exact pairwiseB_filter_congr g h2 (fun _ _ _ _ _ _ => rfl)
  · show ∀ e ∈ (compact h g).liveSet, wfEl H (compact h g) (compact h g).liveSet e = true
    rw [compact_liveSet]
    intro e he
    have := h3 e he
    have hl : e.live = true := (List.mem_filter.1 he).2
    have hx : Rules.exceeded g g.liveSet e = [] := by
      simp only [wfEl, Bool.and_eq_true, List.isEmpty_iff] at this; exact this.1.2
    unfold wfEl at this ⊢
    rw [exceeded_compact hl hx]; rw [hx] at this; exact this
  · show ∀ l ∈ Rules.subOfLinks (compact h g).liveSet, _
    rw [compact_liveSet]; exact h4
  · show noCollisionB (compact h g) (compact h g).liveSet = true
    rw [compact_liveSet]
    unfold noCollisionB at h5 ⊢
    unfold compact
    apply pairwiseB_filter_congr g h5
    intro v hv w hw hrv hrw
    have hM : ∀ a ∈ g, ∀ y, (PS.marks g.liveSet a.type).contains y = (PS.marks (Graph.liveSet g) a.type).contains y :=
      fun _ _ _ => rfl
    have hrr : ∀ a ∈ g, ∀ b ∈ g, retained h a = true → CL.stopLe a b = true → retained h b = true :=
      fun _ _ _ _ ha hab => retained_of_stopLe ha hab
    rw [CL.keyContent_filter hI hM hrr hv hrv, CL.keyContent_filter hI hM hrr hw hrw]

/-! ## Commits after compaction -/

theorem isLive_compact (h : Timestamp) (g : Graph) : Graph.isLive (compact h g) = Graph.isLive g := by
  funext x
  unfold Graph.isLive compact
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, -⟩, hl⟩; exact ⟨e, he, hl⟩
  · rintro ⟨e, he, hl⟩; exact ⟨e, ⟨he, retained_of_live hl.1⟩, hl⟩

theorem cascade_compact (h : Timestamp) (g : Graph) (R : List Id) : cascade (compact h g) R = cascade g R := by
  unfold cascade; rw [compact_liveSet, isLive_compact]

theorem retained_closeAt {h t : Timestamp} (hle : h ≤ t) (C : List Id) (e : Element) :
    retained h (closeAt C t e) = retained h e := by
  by_cases hc : e.live = true ∧ e.id ∈ C
  · rw [CL.closeAt_of hc, retained_of_live hc.1]
    simp [retained]; exact hle
  · rw [CL.closeAt_of_not hc]

theorem map_closeAt_compact {h t : Timestamp} (hle : h ≤ t) (C : List Id) (g : Graph) :
    (compact h g).map (closeAt C t) = compact h (g.map (closeAt C t)) := by
  unfold compact
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  simp [Function.comp, retained_closeAt hle]

theorem liveSet_append (a b : Graph) : Graph.liveSet (a ++ b) = Graph.liveSet a ++ Graph.liveSet b := by
  unfold Graph.liveSet; rw [List.filter_append]

section CommitCompact
variable (H : Bytes → Bytes) (g : Graph) (d : Delta) {h t : Timestamp} (hle : h ≤ t)
include hle

omit hle in
theorem mkCand_compact_C : (mkCand H (compact h g) d t).C = (mkCand H g d t).C := by
  simp only [mkCand, cascade_compact]

theorem mkCand_compact_N : (mkCand H (compact h g) d t).N = (mkCand H g d t).N := by
  simp only [mkCand, cascade_compact, map_closeAt_compact hle, liveSet_append, compact_liveSet]

theorem mkCand_compact_noops : (mkCand H (compact h g) d t).noops = (mkCand H g d t).noops := by
  simp only [mkCand, cascade_compact, map_closeAt_compact hle, liveSet_append, compact_liveSet]

theorem mkCand_compact_post : (mkCand H (compact h g) d t).post = compact h (mkCand H g d t).post := by
  rw [mkCand_post, mkCand_post H g, mkCand_compact_C H g d (h := h) (t := t), mkCand_compact_N H g d hle]
  show (compact h g).map _ ++ _ = compact h _
  rw [map_closeAt_compact hle]
  unfold compact
  rw [List.filter_append]
  congr 1
  symm; rw [List.filter_eq_self]
  intro e he
  apply retained_of_live
  simp [Element.live, Interval.isOpen, mkCand_N_tx H g d t e he]

end CommitCompact

/-- Two candidates that agree on everything but their graphs before and after,
whose live sets also agree. -/
structure CandAgree (c c' : Cand) : Prop where
  H : c'.H = c.H
  t : c'.t = c.t
  R : c'.R = c.R
  C : c'.C = c.C
  N : c'.N = c.N
  P : c'.P = c.P
  G : c'.G = c.G
  live : Graph.isLive c'.g = Graph.isLive c.g

namespace CandAgree
variable {c c' : Cand} (a : CandAgree c c')
include a

theorem N' : Rules.N' c' = Rules.N' c := by simp only [Rules.N', a.N, a.P]

theorem unknownId : Rules.unknownId c' = Rules.unknownId c := by
  simp only [Rules.unknownId, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem malformed : Rules.malformed c' = Rules.malformed c := by
  simp only [Rules.malformed, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem danglingRef : Rules.danglingRef c' = Rules.danglingRef c := by
  simp only [Rules.danglingRef, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem idKind : Rules.idKind c' = Rules.idKind c := by
  simp only [Rules.idKind, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem layer : Rules.layer c' = Rules.layer c := by
  simp only [Rules.layer, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem prelude : Rules.prelude c' = Rules.prelude c := by
  simp only [Rules.prelude, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem metaShape : Rules.metaShape c' = Rules.metaShape c := by
  simp only [Rules.metaShape, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem subCycle : Rules.subCycle c' = Rules.subCycle c := by
  simp only [Rules.subCycle, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem home : Rules.home c' = Rules.home c := by
  simp only [Rules.home, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem homeInUse : Rules.homeInUse c' = Rules.homeInUse c := by
  simp only [Rules.homeInUse, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem memberType : Rules.memberType c' = Rules.memberType c := by
  simp only [Rules.memberType, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem contextType : Rules.contextType c' = Rules.contextType c := by
  simp only [Rules.contextType, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem typeInUse : Rules.typeInUse c' = Rules.typeInUse c := by
  simp only [Rules.typeInUse, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem keyHash : Rules.keyHash c' = Rules.keyHash c := by
  simp only [Rules.keyHash, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem keyStable : Rules.keyStable c' = Rules.keyStable c := by
  simp only [Rules.keyStable, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

theorem duplicateId : Rules.duplicateId c' = Rules.duplicateId c := by
  simp only [Rules.duplicateId, a.N', Cand.nIds, Cand.marks, Rules.survivors, Rules.changedSubOf, Rules.frozenBlockers,
    a.H, a.t, a.R, a.C, a.N, a.P, a.G, a.live]

end CandAgree

theorem KS_app {a b : List Violation} (ha : ∀ v ∈ a, v.source = .kernel) (hb : ∀ v ∈ b, v.source = .kernel) :
    ∀ v ∈ a ++ b, v.source = .kernel := by
  intro v hv; rcases List.mem_append.1 hv with h | h
  · exact ha v h
  · exact hb v h

theorem all_kernel (c : Cand) : ∀ v ∈ Rules.unknownId c ++ Rules.malformed c ++ Rules.danglingRef c ++ Rules.idKind c ++ Rules.layer c ++ Rules.prelude c ++ Rules.metaShape c ++ Rules.subCycle c ++ Rules.home c ++ Rules.homeInUse c ++ Rules.memberType c ++ Rules.contextType c ++ Rules.containment c ++ Rules.typeInUse c ++ Rules.keyMark c ++ Rules.keyHash c ++ Rules.keyStable c ++ Rules.idCollision c ++ Rules.duplicateId c ++ Rules.noUpdate c, v.source = .kernel :=
  (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (KS_app (fun v hv => (CL.kv_unknownId c v hv).1) (fun v hv => (CL.kv_malformed c v hv).1)) (fun v hv => (CL.kv_danglingRef c v hv).1)) (fun v hv => (CL.kv_idKind c v hv).1)) (fun v hv => (CL.kv_layer c v hv).1)) (fun v hv => (CL.kv_prelude c v hv).1)) (fun v hv => (CL.kv_metaShape c v hv).1)) (fun v hv => (CL.kv_subCycle c v hv).1)) (fun v hv => (CL.kv_home c v hv).1)) (fun v hv => (CL.kv_homeInUse c v hv).1)) (fun v hv => (CL.kv_memberType c v hv).1)) (fun v hv => (CL.kv_contextType c v hv).1)) (fun v hv => (CL.kv_containment c v hv).1)) (fun v hv => (CL.kv_typeInUse c v hv).1)) (fun v hv => (CL.kv_keyMark c v hv).1)) (fun v hv => (CL.kv_keyHash c v hv).1)) (fun v hv => (CL.kv_keyStable c v hv).1)) (fun v hv => (CL.kv_idCollision c v hv).1)) (fun v hv => (CL.kv_duplicateId c v hv).1)) (fun v hv => (CL.kv_noUpdate c v hv).1))

theorem KV_filter_nil {r r' : RuleId} {l : List Violation} (h : CL.KV r l) (hne : r ≠ r') :
    l.filter (·.rule == .kernel r') = [] := by
  rw [List.filter_eq_nil_iff]; intro v hv; rw [(h v hv).2]; simp [hne]

/-- Every kernel violation of committing `d` on `g` at clock reading `clock`. -/
def violations (H : Bytes → Bytes) (g : Graph) (d : Delta) (clock : Timestamp) : List Violation :=
  Rules.all (mkCand H g d (txTime g clock))

section Accept
variable {H : Bytes → Bytes} {g : Graph} {d : Delta} {clock h : Timestamp}

theorem txTime_compact (hr : StoreReachable H g) (hl : h ≤ g.lastTx) :
    txTime (compact h g) clock = txTime g clock := by
  unfold txTime; rw [compact_lastTx hr hl]

theorem h_lt_txTime (hl : h ≤ g.lastTx) : h ≤ txTime g clock := by
  have := txTime_gt g clock; omega

theorem cand_agree (hl : h ≤ g.lastTx) :
    CandAgree (mkCand H g d (txTime g clock)) (mkCand H (compact h g) d (txTime g clock)) where
  H := rfl
  t := rfl
  R := by simp only [mkCand]
  C := mkCand_compact_C H g d
  N := mkCand_compact_N H g d (h_lt_txTime hl)
  P := by rw [Cand.P, Cand.P, mkCand_compact_post H g d (h_lt_txTime hl), compact_liveSet]
  G := by simp only [Cand.G]; show Graph.liveSet (compact h g) = _; rw [compact_liveSet]; rfl
  live := by show Graph.isLive (compact h g) = _; rw [isLive_compact]; rfl

theorem violIf_congr {α} {l : List α} {b b' : α → Bool} {f f' : α → Violation}
    (hc : ∀ x ∈ l, b x = b' x ∧ f x = f' x) : violIf l b f = violIf l b' f' := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [violIf, List.filterMap_cons] at ih ⊢
    rw [(hc x (by simp)).1, (hc x (by simp)).2, ih (fun y hy => hc y (by simp [hy]))]

theorem post_stop_le {c : Cand} (hs : c.Shaped) (hNt : ∀ e ∈ c.N, e.tx = ⟨c.t, none⟩) (ht : c.g.lastTx < c.t)
    {w : Element} (hw : w ∈ c.post) {s : Timestamp} (hst : w.tx.stop = some s) : s ≤ c.t := by
  rw [hs, List.mem_append, List.mem_map] at hw
  rcases hw with ⟨w0, hw0, rfl⟩ | hwN
  · rw [CL.closeAt_stop] at hst
    split at hst
    · cases hst; omega
    · have := CL.stop_le_lastTx hw0 hst; omega
  · rw [hNt w hwN] at hst; cases hst

theorem containment_agree (hl : h ≤ g.lastTx) :
    Rules.containment (mkCand H (compact h g) d (txTime g clock)) = Rules.containment (mkCand H g d (txTime g clock)) := by
  have a := cand_agree (H := H) (d := d) (clock := clock) hl
  have hs := Typing.mkCand_shaped H g d (txTime g clock)
  have hNt := mkCand_N_tx H g d (txTime g clock)
  have ht := txTime_gt g clock
  have hv : ∀ x, Rules.versionAt (mkCand H (compact h g) d (txTime g clock)).post x (txTime g clock) =
      Rules.versionAt (mkCand H g d (txTime g clock)).post x (txTime g clock) := by
    intro x
    rw [mkCand_compact_post H g d (h_lt_txTime hl)]
    unfold Rules.versionAt compact
    apply CL.find?_filter_of_imp
    intro w hw hp
    simp only [Bool.and_eq_true, Interval.contains] at hp
    cases hst : w.tx.stop with
    | none => exact retained_of_live (by simp [Element.live, Interval.isOpen, hst])
    | some s =>
      have := post_stop_le hs hNt ht hw hst
      have htt : (mkCand H g d (txTime g clock)).t = txTime g clock := rfl
      rw [htt] at this
      rw [hst] at hp; simp at hp; omega
  unfold Rules.containment
  rw [a.N', a.P]
  apply violIf_congr
  intro e he
  have heN : e ∈ (mkCand H g d (txTime g clock)).N := (List.mem_filter.1 he).1
  have hst : e.tx.start = txTime g clock := by rw [hNt e heN]
  have hx : Rules.exceeded (mkCand H (compact h g) d (txTime g clock)).post (mkCand H g d (txTime g clock)).P e =
      Rules.exceeded (mkCand H g d (txTime g clock)).post (mkCand H g d (txTime g clock)).P e := by
    unfold Rules.exceeded; rw [hst]; simp only [hv]
  rw [hx]; exact ⟨rfl, rfl⟩

-- @tg: verifies:: [[openspec:store#Commits after compaction]] {level: proof}
-- @tg: verifies:: [[openspec:store#Transaction time]] {level: proof}
/-- Every kernel rule but `no-update`, `id-collision` and `key-mark` (which
read every version, ADR 0056) reports the same violations on a reachable graph
and its compaction. -/
theorem compact_violations_agree {rule : RuleId} (_wf : WF H g) (hr : StoreReachable H g) (hl : h ≤ g.lastTx)
    (hrule : rule ∉ [.noUpdate, .idCollision, .keyMark]) :
    (violations H g d clock).filter (·.rule == .kernel rule) =
      (violations H (compact h g) d clock).filter (·.rule == .kernel rule) := by
  have a := cand_agree (H := H) (d := d) (clock := clock) hl
  have hc := containment_agree (H := H) (d := d) (clock := clock) hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrule
  obtain ⟨hnu, hic, hkm⟩ := hrule
  unfold violations
  rw [txTime_compact hr hl]
  unfold Rules.all
  apply CL.filter_sortViolations (all_kernel _) (all_kernel _)
  simp only [List.filter_append, a.unknownId, a.malformed, a.danglingRef, a.idKind, a.layer, a.prelude, a.metaShape, a.subCycle, a.home, a.homeInUse, a.memberType, a.contextType, a.typeInUse, a.keyHash, a.keyStable, a.duplicateId, hc,
    KV_filter_nil (CL.kv_keyMark _) (Ne.symm hkm), KV_filter_nil (CL.kv_idCollision _) (Ne.symm hic),
    KV_filter_nil (CL.kv_noUpdate _) (Ne.symm hnu)]

theorem markBlocked_compact {c c' : Cand} (hP : c'.P = c.P) (hg : ∀ v ∈ c'.g, v ∈ c.g) {e : Element} {b : Bool} {t : Id}
    (h : Rules.markBlocked c e b t = false) : Rules.markBlocked c' e b t = false := by
  unfold Rules.markBlocked at *
  rw [hP]
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at h ⊢
  exact ⟨fun v hv => h.1 v (hg v hv), h.2⟩

-- @tg: verifies:: [[openspec:store#Commits after compaction]] {level: proof}
-- @tg: verifies:: [[openspec:store#Transaction time]] {level: proof}
/-- A commit accepted on a reachable graph is accepted on its compaction, with
the same result, and the two graphs after it are related by the same
compaction.

Proof sketch: every kernel rule rejects on the presence of a version or on the
absence of a *live* version (`unknown-id`, `dangling-ref` reject on the absence
of a live version), and compaction keeps every live version
(`compact_liveSet`), so the candidates agree on everything they read but the
versions before (`CandAgree`). The rules that read every version (`key-mark`,
`no-update`, `id-collision`) see fewer versions after compaction, so they
reject no more; `id-collision` compares key contents, which the retained
versions keep (`CL.keyContent_filter`: a key entry ends no earlier than its
subject). Every version a commit closes is live and hence retained,
`compact_lastTx` gives both graphs the same transaction time, and new
transaction ends are that time, after `h`, so commit and compaction commute. -/
theorem compact_commit_accepts {g' : Graph} {r : CommitResult} (_wf : WF H g) (hr : StoreReachable H g)
    (hl : h ≤ g.lastTx) (hc : commit H g d clock = .ok (g', r)) :
    commit H (compact h g) d clock = .ok (compact h g', r) := by
  have hI := hr.rinv
  have a := cand_agree (H := H) (d := d) (clock := clock) hl
  have hcont := containment_agree (H := H) (d := d) (clock := clock) hl
  have hle := h_lt_txTime (clock := clock) hl
  unfold commit at hc ⊢
  simp only at hc ⊢
  rw [txTime_compact hr hl]
  split at hc
  · simp at hc
  rename_i hk
  have hs := Typing.mkCand_shaped H g d (txTime g clock)
  have hNt := mkCand_N_tx H g d (txTime g clock)
  have ht := txTime_gt g clock
  have hall := (Rules.all_eq_nil_iff _).1 hk
  have hk' := hk
  unfold Rules.all at hk'
  rw [Rules.sortViolations_eq_nil] at hk'
  simp only [List.append_eq_nil_iff] at hk'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h_unknownId, h_malformed⟩, h_danglingRef⟩, h_idKind⟩, h_layer⟩, h_prelude⟩, h_metaShape⟩, h_subCycle⟩, h_home⟩, h_homeInUse⟩, h_memberType⟩, h_contextType⟩, h_containment⟩, h_typeInUse⟩, h_keyMark⟩, h_keyHash⟩, h_keyStable⟩, h_idCollision⟩, h_duplicateId⟩, h_noUpdate⟩ := hk'
  have hg : ∀ v ∈ (mkCand H (compact h g) d (txTime g clock)).g, v ∈ g :=
    fun v hv => (compact_removes_exactly.1 hv).1
  -- key-mark
  have hKM : Rules.keyMark (mkCand H (compact h g) d (txTime g clock)) = [] := by
    have h1 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : Rules.KeyMark (mkCand H (compact h g) d (txTime g clock)) := by
      unfold Rules.KeyMark
      rw [a.N', a.P, a.G, a.C]
      exact ⟨fun e he t hm => markBlocked_compact a.P hg (h1.1 e he t hm),
        fun e he hC t hm => markBlocked_compact a.P hg (h1.2 e he hC t hm)⟩
    have := (Rules.keyMark.check_iff _).2 h2
    simpa [Rules.keyMark.check] using this
  -- no-update
  have hNU : Rules.noUpdate (mkCand H (compact h g) d (txTime g clock)) = [] := by
    have h1 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h2 : Rules.NoUpdate (mkCand H (compact h g) d (txTime g clock)) := by
      unfold Rules.NoUpdate
      rw [a.N']
      intro e he v hv hid; exact h1 e he v (hg v hv) hid
    have := (Rules.noUpdate.check_iff _).2 h2
    simpa [Rules.noUpdate.check] using this
  -- id-collision
  have hIC : Rules.idCollision (mkCand H (compact h g) d (txTime g clock)) = [] := by
    have h1 := hall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hpost := CL.post_rinv hs hk hNt ht rfl hI
    have h2 : Rules.IdCollision (mkCand H (compact h g) d (txTime g clock)) := by
      unfold Rules.IdCollision
      rw [a.N']
      intro e he hca v hv hid
      have hmk : Cand.marks (mkCand H (compact h g) d (txTime g clock)) = Cand.marks (mkCand H g d (txTime g clock)) := by
        unfold Cand.marks; rw [a.P]
      rw [hmk, mkCand_compact_post H g d hle]
      rw [a.P] at hca
      obtain ⟨hvg, hrv⟩ := compact_removes_exactly.1 hv
      have heN : e ∈ (mkCand H g d (txTime g clock)).N := (List.mem_filter.1 he).1
      have hst : e.tx.start = (mkCand H g d (txTime g clock)).t := by rw [hNt e heN]; rfl
      have hrr : ∀ (S : Graph), ∀ x ∈ S, ∀ y ∈ S, retained h x = true → CL.stopLe x y = true → retained h y = true :=
        fun _ _ _ _ _ hx hxy => retained_of_stopLe hx hxy
      have hM : ∀ x ∈ g, ∀ y, (Cand.marks (mkCand H g d (txTime g clock)) x.type).contains y =
          (PS.marks (Graph.liveSet g) x.type).contains y :=
        fun x hx y => CL.marks_P_contains hs hk hNt ht ⟨x, hx, rfl⟩ y
      have heP : e ∈ (mkCand H g d (txTime g clock)).post := by
        rw [hs]; exact List.mem_append_right _ heN
      have hre : retained h e = true := retained_of_live (CL.N_live hs hk hNt ht heN)
      show keyContent (g.filter (retained h)) _ _ v = keyContent ((mkCand H g d (txTime g clock)).post.filter (retained h)) _ _ e
      rw [CL.keyContent_filter hI hM (hrr g) hvg hrv]
      have hse : (fun l : Element => l.tx.start == (mkCand H g d (txTime g clock)).t) =
          (fun l => l.tx.start == e.tx.start) := by rw [hst]
      rw [a.t, hse, CL.keyContent_filter hpost (M := Cand.marks (mkCand H g d (txTime g clock))) (fun _ _ _ => rfl) (hrr _) heP hre, ← hse]
      exact h1 e he hca v hvg hid
    have := (Rules.idCollision.check_iff _).2 h2
    simpa [Rules.idCollision.check] using this
  have hall' : Rules.all (mkCand H (compact h g) d (txTime g clock)) = [] := by
    unfold Rules.all
    rw [Rules.sortViolations_eq_nil]
    simp only [a.unknownId, a.malformed, a.danglingRef, a.idKind, a.layer, a.prelude, a.metaShape, a.subCycle, a.home, a.homeInUse, a.memberType, a.contextType, a.typeInUse, a.keyHash, a.keyStable, a.duplicateId, hcont, hKM, hNU, hIC, h_unknownId, h_malformed, h_danglingRef, h_idKind, h_layer, h_prelude, h_metaShape, h_subCycle, h_home, h_homeInUse, h_memberType, h_contextType, h_containment, h_typeInUse, h_keyHash, h_keyStable, h_duplicateId, List.append_nil]
  rw [hall']
  simp only
  rw [a.N, a.C]
  split at hc
  · rename_i hif
    rw [CL.ite_pos' hif]
    simp only [Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [compact_lastTx hr hl, mkCand_compact_noops H g d hle]
  · rename_i hif
    rw [CL.ite_neg' hif]
    simp only [Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [mkCand_compact_post H g d hle, mkCand_compact_noops H g d hle]

end Accept

/-! ## The store-level laws -/

namespace Db

/-- The invariant every store keeps: a well-formed graph that the store reached,
compacted to its horizon, which lies between `Timestamp.min` and the last commit. -/
def Inv (H : Bytes → Bytes) (db : Db) : Prop :=
  WF H db.graph ∧ db.horizon ≤ db.graph.lastTx ∧ db.graph = Metastrudel.compact db.horizon db.graph ∧
    StoreReachable H db.graph ∧ Timestamp.min ≤ db.horizon

theorem compact_ok {db db' : Db} {h : Timestamp} {n : Nat} (hc : db.compact h = .ok (db', n)) :
    h ≤ db.graph.lastTx ∧ db' = ⟨Metastrudel.compact (max db.horizon h) db.graph, max db.horizon h⟩ := by
  unfold Db.compact at hc
  split at hc
  · cases hc
  · rename_i hh
    simp only [Except.ok.injEq, Prod.mk.injEq] at hc
    exact ⟨by omega, hc.1.symm⟩

-- @tg: verifies:: [[openspec:store#Compaction horizon]] {level: proof}
theorem compact_horizon_mono {db db' : Db} {h : Timestamp} {n : Nat} (hc : db.compact h = .ok (db', n)) :
    db.horizon ≤ db'.horizon := by
  rw [(compact_ok hc).2]; exact Int.le_max_left _ _

-- @tg: verifies:: [[openspec:store#Compaction preserves views at or above the horizon]] {level: proof}
theorem view_compact {H : Bytes → Bytes} {db db' : Db} {h : Timestamp} {n : Nat} {a : AsOf} (hi : db.Inv H)
    (ht : db'.horizon ≤ a.txTime) (hc : db.compact h = .ok (db', n)) : db'.view a = db.view a := by
  obtain ⟨hl, rfl⟩ := compact_ok hc
  simp only at ht
  have hm := Int.le_max_left db.horizon h
  have hlast := compact_lastTx hi.2.2.2.1 (Int.max_le.2 ⟨hi.2.1, hl⟩)
  unfold Db.view
  simp only [hlast]
  have h1 : ¬ a.txTime < max db.horizon h := by omega
  have h2 : ¬ a.txTime < db.horizon := by omega
  rw [CL.ite_neg' h1, CL.ite_neg' h2]
  by_cases h3 : a.txTime > db.graph.lastTx
  · rw [CL.ite_pos' h3, CL.ite_pos' h3]
  · rw [CL.ite_neg' h3, CL.ite_neg' h3, compact_visible _ ht]

-- @tg: verifies:: [[openspec:store#Views are bounded by the compaction horizon]] {level: proof}
theorem view_refused {db : Db} {a : AsOf} (ht : a.txTime < db.horizon) :
    db.view a = .error (.compactedView a.txTime db.horizon) := by
  unfold Db.view; rw [CL.ite_pos' ht]

-- @tg: verifies:: [[openspec:store#Compaction keeps the graph well-formed]] {level: proof}
theorem inv_preserved {H : Bytes → Bytes} {db db' : Db} {h : Timestamp} {n : Nat} (hi : db.Inv H)
    (hc : db.compact h = .ok (db', n)) : db'.Inv H := by
  obtain ⟨hl, rfl⟩ := compact_ok hc
  obtain ⟨hwf, hhl, hfix, hr, hmin⟩ := hi
  have hle : max db.horizon h ≤ db.graph.lastTx := Int.max_le.2 ⟨hhl, hl⟩
  refine ⟨compact_preserves_wf hwf hr hle, ?_, ?_, StoreReachable.compact hr hle, ?_⟩
  · simp only; rw [compact_lastTx hr hle]; exact hle
  · simp only; rw [compact_idem]
  · simp only; omega

theorem lastTx_commit_le {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult}
    (hc : commit H g d clock = .ok (g', r)) : g.lastTx ≤ g'.lastTx := by
  rcases commit_shape hc with rfl | ⟨C, N, rfl, -⟩
  · exact Int.le_refl _
  · rcases CL.lastTx_attained g with h0 | ⟨e, he, hf⟩
    · rw [h0]; exact CL.lastTx_nonneg _
    · have hm : closeAt C (txTime g clock) e ∈ g.map (closeAt C (txTime g clock)) ++ N :=
        List.mem_append_left _ (List.mem_map_of_mem he)
      have h1 := CL.le_lastTx hm
      have ht := txTime_gt g clock
      rw [CL.closeAt_start, CL.closeAt_stop] at h1
      split at h1
      · simp at h1; omega
      · omega

-- @tg: verifies:: [[openspec:store#Compaction keeps the graph well-formed]] {level: proof}
theorem inv_commit {H : Bytes → Bytes} {db : Db} {d : Delta} {clock : Timestamp} {g' : Graph} {r : CommitResult}
    (hi : db.Inv H) (hc : commit H db.graph d clock = .ok (g', r)) : Db.Inv H ⟨g', db.horizon⟩ := by
  obtain ⟨hwf, hhl, hfix, hr, hmin⟩ := hi
  refine ⟨?_, ?_, ?_, StoreReachable.commit hr hc, hmin⟩
  · -- Every graph a store reaches satisfies `KInv` (kept by commits, and by
    -- compactions through `KInv.sub`), so `commit_preserves_wf_of_inv` applies.
    have hK : ∀ g, StoreReachable H g → WF H g ∧ KInv H g := by
      intro g hg
      induction hg with
      | base => exact ⟨base_wf' H, kinv_base H⟩
      | commit _ hc' ih => exact commit_preserves_wf_of_inv ih.2 ih.1 hc'
      | @compact g h0 hg' hle ih =>
        refine ⟨compact_preserves_wf ih.1 hg' hle, ?_⟩
        have hR := hg'.rinv
        have hRc := rinv_compact h0 hR
        refine ih.2.sub (fun e he => (compact_removes_exactly.1 he).1) (compact_liveSet h0 g)
          ⟨hRc.uniqLive, hRc.refs, hRc.domType, hRc.acc⟩ (fun v hv => ?_)
        obtain ⟨hvg, hvr⟩ := compact_removes_exactly.1 hv
        exact CL.keyContent_filter hR (fun _ _ _ => rfl) (fun _ _ _ _ ha hab => retained_of_stopLe ha hab) hvg hvr
    exact (commit_preserves_wf_of_inv (hK _ hr).2 hwf hc).1
  · exact Int.le_trans hhl (lastTx_commit_le hc)
  · simp only
    rcases commit_shape hc with rfl | ⟨C, N, rfl, hN⟩
    · exact hfix
    · have hle : db.horizon ≤ txTime db.graph clock := by have := txTime_gt db.graph clock; omega
      unfold Metastrudel.compact
      rw [List.filter_append, ← Metastrudel.compact, ← map_closeAt_compact hle, ← hfix]
      congr 1
      symm; rw [List.filter_eq_self]
      intro e he; apply retained_of_live; simp [Element.live, Interval.isOpen, hN e he]

theorem foldl_min_le_init : ∀ (vs : List Timestamp) (h : Timestamp), vs.foldl min h ≤ h
  | [], _ => Int.le_refl _
  | v :: vs, h => by
    simp only [List.foldl_cons]
    have := foldl_min_le_init vs (min h v); omega

theorem foldl_min_le : ∀ (vs : List Timestamp) (h : Timestamp) {t : Timestamp}, t ∈ vs → vs.foldl min h ≤ t
  | [], _, _, ht => by simp at ht
  | v :: vs, h, t, ht => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · have := foldl_min_le_init vs (min h t); omega
    · exact foldl_min_le vs _ ht

-- @tg: verifies:: [[openspec:store#Compaction is clamped by open views]] {level: proof}
/-- The clamp: compacting with open views at `vs` never passes a view time at or
above the horizon, so those views read the same versions after it. -/
theorem clamp_keeps_views {H : Bytes → Bytes} {db db' : Db} {h t : Timestamp} {vs : List Timestamp} {n : Nat}
    (hi : db.Inv H) (hv : t ∈ vs) (ht : db.horizon ≤ t) (hc : db.compactClamped h vs = .ok (db', n)) :
    db'.horizon ≤ t ∧ ∀ a : AsOf, a.txTime = t → db'.view a = db.view a := by
  unfold Db.compactClamped at hc
  have hh : db'.horizon ≤ t := by
    rw [(compact_ok hc).2]; have := foldl_min_le vs h hv; exact Int.max_le.2 ⟨ht, this⟩
  exact ⟨hh, fun a ha => view_compact hi (ha ▸ hh) hc⟩

end Db

/-! ## Retention (design D11) -/

/-- A retention policy: keep `keepFor` µs of history before the last commit,
and/or the last `keepCommits` commits; skip a run when the clock is more than
`maxSkew` µs past the last commit. -/
structure Retention where
  keepFor : Option Int
  keepCommits : Option Nat
  maxSkew : Int
  deriving DecidableEq, Repr

/-- The default policy: keep everything. -/
def Retention.keepAll : Retention := ⟨none, none, 3600000000⟩

/-- Distinct transaction starts and ends at or after `h`, newest first: the
commit times the store still knows. -/
def commitTimes (h : Timestamp) (g : Graph) : List Timestamp :=
  dedupAdj (((g.flatMap fun e => e.tx.start :: e.tx.stop.toList).filter (fun t => decide (h ≤ t))).mergeSort
    (fun a b => decide (b ≤ a)))

/-- The policy's target horizon at clock reading `now`, never after the last commit. -/
def Retention.target (p : Retention) (now : Timestamp) (db : Db) : Timestamp :=
  let byTime := p.keepFor.map (fun d => max Timestamp.min (min now db.graph.lastTx - d))
  let byCount := p.keepCommits.map (fun n => ((commitTimes db.horizon db.graph)[n - 1]?).getD Timestamp.min)
  let t := match byTime, byCount with
    | none, none => Timestamp.min
    | some a, none => a
    | none, some b => b
    | some a, some b => min a b
  min t db.graph.lastTx

inductive RetainOutcome
  | compacted
  | clockAhead
  deriving DecidableEq, Repr

/-- One policy run: skipped when the clock is too far ahead, else a compaction to the target. -/
def Db.retain (db : Db) (p : Retention) (now : Timestamp) : Except CompactError (Db × Nat × RetainOutcome) :=
  if now - db.graph.lastTx > p.maxSkew then .ok (db, 0, .clockAhead)
  else (db.compact (p.target now db)).map (fun (db', n) => (db', n, .compacted))

/-- A version a policy run must keep: live, or ending inside the duration window,
or at or after the N-th newest commit time. -/
def InWindow (p : Retention) (now : Timestamp) (db : Db) (e : Element) : Prop :=
  e.live = true ∨
  (∃ d, p.keepFor = some d ∧ ∃ s, e.tx.stop = some s ∧ min now db.graph.lastTx - d ≤ s) ∨
  (∃ k, p.keepCommits = some k ∧ ∃ s, e.tx.stop = some s ∧
    ((commitTimes db.horizon db.graph)[k - 1]?).getD Timestamp.min ≤ s)

-- @tg: verifies:: [[openspec:persistence#Retention target]] {level: proof}
/-- The target never passes the last commit, so a run never reports `futureHorizon`. -/
theorem retention_target_le_last (p : Retention) (now : Timestamp) (db : Db) : p.target now db ≤ db.graph.lastTx := by
  unfold Retention.target; exact Int.min_le_right _ _

theorem target_le_byTime {p : Retention} {now : Timestamp} {db : Db} {d : Int} (hd : p.keepFor = some d) :
    p.target now db ≤ max Timestamp.min (min now db.graph.lastTx - d) := by
  unfold Retention.target
  simp only [hd, Option.map_some]
  cases p.keepCommits <;> simp only [Option.map_none, Option.map_some] <;> omega

theorem target_le_byCount {p : Retention} {now : Timestamp} {db : Db} {k : Nat} (hk : p.keepCommits = some k) :
    p.target now db ≤ ((commitTimes db.horizon db.graph)[k - 1]?).getD Timestamp.min := by
  unfold Retention.target
  simp only [hk, Option.map_some]
  cases p.keepFor <;> simp only [Option.map_none, Option.map_some] <;> omega

-- @tg: verifies:: [[openspec:persistence#Retention target]] {level: proof}
/-- With only the duration rule, a forward clock jump never moves the target past
the last commit minus the duration. -/
theorem retention_clock_bounded {p : Retention} {now : Timestamp} {db : Db} {d : Int} (_hc : p.keepCommits = none)
    (hd : p.keepFor = some d) : p.target now db ≤ max Timestamp.min (db.graph.lastTx - d) := by
  have := target_le_byTime (now := now) (db := db) hd; omega

-- @tg: verifies:: [[openspec:persistence#Clock far ahead skips the run]] {level: proof}
theorem retention_clock_ahead_skips {p : Retention} {now : Timestamp} {db : Db}
    (hs : now - db.graph.lastTx > p.maxSkew) : db.retain p now = .ok (db, 0, .clockAhead) := by
  unfold Db.retain; rw [CL.ite_pos' hs]

-- @tg: verifies:: [[openspec:persistence#Retention target]] {level: proof}
/-- A policy run keeps every version in its window. -/
theorem retention_keeps_window {H : Bytes → Bytes} {p : Retention} {now : Timestamp} {db db' : Db} {n : Nat}
    {o : RetainOutcome} {e : Element} (hi : db.Inv H) (he : e ∈ db.graph) (hw : InWindow p now db e)
    (hr : db.retain p now = .ok (db', n, o)) : e ∈ db'.graph := by
  unfold Db.retain at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]; exact he
  · cases hc : db.compact (p.target now db) with
    | error _ => rw [hc] at hr; cases hr
    | ok res =>
      obtain ⟨db1, n1⟩ := res
      rw [hc] at hr
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
      rw [← hr.1, (Db.compact_ok hc).2]
      refine compact_removes_exactly.2 ⟨he, ?_⟩
      have hret : retained db.horizon e = true := by
        have := hi.2.2.1 ▸ he
        exact (compact_removes_exactly.1 this).2
      rcases hw with hl | ⟨d, hd, s, hs, hle⟩ | ⟨k, hk, s, hs, hle⟩
      · exact retained_of_live hl
      · unfold retained at hret ⊢; rw [hs] at hret ⊢
        have := target_le_byTime (now := now) (db := db) hd
        have hmin := hi.2.2.2.2
        simp at hret ⊢; omega
      · unfold retained at hret ⊢; rw [hs] at hret ⊢
        have := target_le_byCount (now := now) (db := db) hk
        simp at hret ⊢; omega

-- @tg: verifies:: [[openspec:persistence#Retention policy]] {level: proof}
/-- The default policy removes nothing and keeps the horizon. -/
theorem retention_keep_all {H : Bytes → Bytes} {now : Timestamp} {db : Db} (hi : db.Inv H)
    (hs : now - db.graph.lastTx ≤ Retention.keepAll.maxSkew) : db.retain .keepAll now = .ok (db, 0, .compacted) := by
  obtain ⟨-, hhl, hfix, -, hmin⟩ := hi
  have h0 := CL.lastTx_nonneg db.graph
  have ht : Retention.keepAll.target now db = Timestamp.min := by
    simp only [Retention.target, Retention.keepAll, Option.map_none]
    simp only [Timestamp.min] at *; omega
  unfold Db.retain
  rw [CL.ite_neg' (by omega), ht]
  unfold Db.compact
  rw [CL.ite_neg' (by simp only [Timestamp.min] at *; omega)]
  have hm : max db.horizon Timestamp.min = db.horizon := by omega
  simp only [hm, ← hfix, Nat.sub_self, Except.map]

/-! ## Scenarios (task 2.2) -/

namespace CompactionScenarios

def node (n : Nat) (tx : Interval) : Element := ⟨⟨n⟩, P.Root, P.Node, none, Interval.always, tx⟩
/-- alice asserted at t1 and retracted at t3, bob asserted at t1 and live, carol asserted at t5. -/
def alice : Element := node 70001 ⟨1, some 3⟩
def bob : Element := node 70002 ⟨1, none⟩
def carol : Element := node 70003 ⟨5, none⟩
def db0 : Db := Db.empty (prelude ++ [alice, bob, carol])

def res (r : Except CompactError (Db × Nat)) : Option (Timestamp × Nat) :=
  match r with | .ok (d, n) => some (d.horizon, n) | .error _ => none
def errC (r : Except CompactError (Db × Nat)) : Option CompactError :=
  match r with | .ok _ => none | .error e => some e
def errV (r : Except ViewError (List Element)) : Option ViewError :=
  match r with | .ok _ => none | .error e => some e
def okV (r : Except ViewError (List Element)) : Option (List Element) :=
  match r with | .ok v => some v | .error _ => none
def after (r : Except CompactError (Db × Nat)) : Db := match r with | .ok (d, _) => d | .error _ => db0

#guard (Db.empty []).horizon = Timestamp.min
#guard db0.graph.lastTx = 5
-- Compaction horizon: Future horizon is refused
#guard errC (db0.compact 6) = some (.futureHorizon 6 5)
-- Compaction horizon: Horizon never decreases
#guard res ((after (db0.compact 4)).compact 2) = some (4, 0)
-- Compaction removes closed history: Retracted history below the horizon is removed
#guard res (db0.compact 4) = some (4, 1)
#guard (after (db0.compact 4)).graph.length + 1 = db0.graph.length
-- Versions closed after the horizon are kept
#guard res (db0.compact 3) = some (3, 0)
#guard ((okV ((after (db0.compact 3)).view (.tx 3))).map (·.contains alice)) = some false
-- Live versions are never removed
#guard ((okV ((after (db0.compact 5)).view (.tx 5))).map (·.contains bob)) = some true
-- Compaction keeps the last commit time: alice's retract at t5 keeps lastTx
def db5 : Db := Db.empty (prelude ++ [node 70001 ⟨1, some 5⟩])
#guard (after (db5.compact 5)).graph.lastTx = 5
#guard txTime (after (db5.compact 5)).graph 2 = 6
#guard (match commit blake3 (after (db5.compact 5)).graph [] 2 with | .ok (_, r) => some r.tx | .error _ => none) = some 5
-- Views are bounded by the compaction horizon
#guard errV ((after (db0.compact 3)).view (.tx 2)) = some (.compactedView 2 3)
#guard errV ((after (db0.compact 3)).view (.bitemporal 0 2)) = some (.compactedView 2 3)
#guard ((okV ((after (db0.compact 3)).view (.tx 3))).map (·.contains bob)) = some true

end CompactionScenarios

/-! ## Retention scenarios (task 2.7) -/

namespace RetentionScenarios
open CompactionScenarios

def sec (n : Int) : Timestamp := n * 1000000
def resR (r : Except CompactError (Db × Nat × RetainOutcome)) : Option (Timestamp × Nat × RetainOutcome) :=
  match r with | .ok (d, n, o) => some (d.horizon, n, o) | .error _ => none
def afterR (db : Db) (r : Except CompactError (Db × Nat × RetainOutcome)) : Db :=
  match r with | .ok (d, _, _) => d | .error _ => db

def keep30 : Retention := ⟨some (sec 30), none, 3600000000⟩

-- Duration rule: alice [10 s, 50 s), bob [50 s, 100 s), clock 105 s: horizon 70 s.
def alice : Element := node 70001 ⟨sec 10, some (sec 50)⟩
def bob : Element := node 70002 ⟨sec 50, some (sec 100)⟩
def dbD : Db := Db.empty (prelude ++ [alice, bob])
#guard dbD.graph.lastTx = sec 100
#guard resR (dbD.retain keep30 (sec 105)) = some (sec 70, 1, .compacted)
#guard !(afterR dbD (dbD.retain keep30 (sec 105))).graph.contains alice
#guard (afterR dbD (dbD.retain keep30 (sec 105))).graph.contains bob

-- Commit-count rule: keep the last 2 commits of t1..t5, alice retracted at t3: horizon t4.
def aliceC : Element := node 70001 ⟨1, some 3⟩
def dbC : Db := Db.empty (prelude ++ [aliceC, node 70002 ⟨2, none⟩, node 70003 ⟨4, none⟩, node 70004 ⟨5, none⟩])
def keep2 : Retention := ⟨none, some 2, 3600000000⟩
#guard (commitTimes dbC.horizon dbC.graph).take 5 = [5, 4, 3, 2, 1]
#guard resR (dbC.retain keep2 6) = some (4, 1, .compacted)
#guard !(afterR dbC (dbC.retain keep2 6)).graph.contains aliceC
#guard (okV ((afterR dbC (dbC.retain keep2 6)).view (.tx 4))).isSome

-- Both rules keep the longer history: commits at 10 s, 50 s and 100 s, clock 105 s: horizon 50 s.
def dbB : Db := Db.empty (prelude ++ [node 70001 ⟨sec 10, none⟩, node 70002 ⟨sec 50, none⟩, node 70003 ⟨sec 100, none⟩])
#guard resR (dbB.retain ⟨some (sec 30), some 2, 3600000000⟩ (sec 105)) = some (sec 50, 0, .compacted)

-- Target never passes the last commit: keep the last commit, last commit 100 s, clock 500 s.
#guard resR (dbB.retain ⟨none, some 1, 3600000000⟩ (sec 500)) = some (sec 100, 0, .compacted)

-- Clock jump does not move the duration target: alice retracted at 80 s, last commit 100 s.
def aliceJ : Element := node 70001 ⟨sec 10, some (sec 80)⟩
def dbJ : Db := Db.empty (prelude ++ [aliceJ, node 70002 ⟨sec 100, none⟩])
#guard resR (dbJ.retain keep30 (sec 105)) = some (sec 70, 0, .compacted)
#guard resR (dbJ.retain keep30 (sec 1000)) = some (sec 70, 0, .compacted)
#guard (afterR dbJ (dbJ.retain keep30 (sec 1000))).graph.contains aliceJ

-- Clock far ahead skips the run: last commit 100 s, clock 100 s plus 2 hours.
#guard resR (dbD.retain keep30 (sec 100 + sec 7200)) = some (dbD.horizon, 0, .clockAhead)
#guard afterR dbD (dbD.retain keep30 (sec 100 + sec 7200)) = dbD

end RetentionScenarios

/-! ## Why reachability is assumed

`WF` constrains live versions only. Two `WF` graphs no store reaches break the
laws stated for reachable graphs: a closed version whose transaction interval
is reversed (`[100, 5)`) breaks `compact_lastTx`, and a closed link whose
subject never existed breaks `compact_closed`. -/

namespace CompactionCex

/-- A closed version with transaction interval `[100, 5)`. -/
def reversed : Graph := prelude ++ [⟨⟨70001⟩, P.Root, P.Node, none, Interval.always, ⟨100, some 5⟩⟩]

theorem compact_lastTx_needs_reachability :
    WF blake3 reversed ∧ (compact 6 reversed).lastTx ≠ reversed.lastTx :=
  ⟨(WF.check_iff _ _).1 (by decide +kernel), by decide +kernel⟩

/-- A closed `sub_of` link whose subject `99999` never existed. -/
def orphan : Graph :=
  prelude ++ [⟨⟨70001⟩, P.Root, P.sub_of, some (⟨99999⟩, .ref P.Node), Interval.always, ⟨5, some 10⟩⟩]

theorem compact_closed_needs_reachability :
    WF blake3 orphan ∧ ∃ e ∈ compact 0 orphan, ∃ x ∈ e.refs, ∀ e' ∈ compact 0 orphan, e'.id ≠ x :=
  ⟨(WF.check_iff _ _).1 (by decide +kernel), by decide +kernel⟩

end CompactionCex

end Metastrudel
