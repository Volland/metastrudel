import Metastrudel.CommitInv

/-!
# The cascade, and commit preserves well-formedness

The cascade laws are proved (task 5.3): `cascadeF` with fuel `|live| + 1`
reaches its closure, because every productive round retracts at least one
live id it had not retracted before (`CascadeL.cascadeF_fix`), so the
cascade is a fixpoint of `cascadeStep`; `cascade_closed` and
`cascade_preserves_containment` follow.

`commit_preserves_wf` (task 5.5) is stated for graphs a store reaches
(`Reachable`): over every `WF` graph it is false (`CommitWfCex.lean`). It is the
corollary of `commit_preserves_wf_of_inv`, which carries the invariant `KInv`
(`CommitInv.lean`) next to `WF`. The prelude stays present, transaction
intervals stay disjoint, `sub_of` stays acyclic, every asserted element
satisfies every element rule (`CommitWf.lean`), every live version the commit
keeps satisfies every element rule (`CommitWfKeep.lean` with the fuel lemmas of
`Walk.lean`; its content id in `CommitInv.lean`), and `noCollisionB` follows
from `KInv`, which every commit keeps (`commit_rest`).
-/
namespace Metastrudel

namespace CascadeL

theorem mem_insertId (x y : Id) : ∀ l, y ∈ insertId x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertId]
  | z :: zs => by
    have ih := mem_insertId x y zs
    simp only [insertId]
    split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, ih]; exact or_left_comm

theorem mem_sortIds (y : Id) : ∀ l, y ∈ sortIds l ↔ y ∈ l
  | [] => by simp [sortIds]
  | z :: zs => by
    have ih := mem_sortIds y zs
    simp only [sortIds, List.foldr_cons] at *
    rw [mem_insertId, ih]; simp

/-- `cascadeF` with more fuel than ids it has not yet retracted reaches a fixpoint
of `cascadeStep`: every productive round retracts at least one new live id. -/
theorem cascadeF_fix (L : List Element) : ∀ n R,
    ((L.map (·.id)).filter (fun x => !R.contains x)).length < n → cascadeStep L (cascadeF L n R) = []
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, R, h => by
    simp only [cascadeF]
    split
    · rename_i hE
      rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem] at hE
      rw [List.eq_nil_iff_forall_not_mem]
      intro y hy; exact hE y ((mem_dedupIds _ _).2 hy)
    · rename_i hE
      apply cascadeF_fix L n
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (by simpa using hE)
      have hy' := (mem_dedupIds _ _).1 hy
      unfold cascadeStep at hy'
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy'
      have hlR : R.contains l.id = false := by
        have := (List.mem_filter.1 hl).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      have hsub : (L.map (·.id)).filter (fun x => !(R ++ dedupIds (cascadeStep L R)).contains x) =
          ((L.map (·.id)).filter (fun x => !R.contains x)).filter
            (fun x => !(R ++ dedupIds (cascadeStep L R)).contains x) := by
        rw [List.filter_filter]; apply List.filter_congr; intro x _
        cases h1 : R.contains x <;> simp_all
      have hlt : (((L.map (·.id)).filter (fun x => !R.contains x)).filter
            (fun x => !(R ++ dedupIds (cascadeStep L R)).contains x)).length <
          ((L.map (·.id)).filter (fun x => !R.contains x)).length := by
        rw [List.length_filter_lt_length_iff_exists]
        refine ⟨l.id, List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_filter.1 hl).1, by simpa using hlR⟩, ?_⟩
        simp only [List.contains_append, Bool.not_or, Bool.and_eq_true, not_and,
          Bool.not_eq_eq_eq_not, Bool.not_true]
        intro _
        simpa using hy
      unfold cascadeStep at hsub hlt ⊢
      rw [hsub]; omega

/-- The cascade is closed under `cascadeStep`. -/
theorem cascadeStep_cascade (g : Graph) (R : List Id) :
    cascadeStep g.liveSet (cascadeF g.liveSet (g.liveSet.length + 1) (dedupIds (R.filter g.isLive))) = [] :=
  cascadeF_fix g.liveSet (g.liveSet.length + 1) (dedupIds (R.filter g.isLive)) (by
    have := List.length_filter_le (fun x => !(dedupIds (R.filter g.isLive)).contains x)
      (g.liveSet.map (·.id))
    simp only [List.length_map] at this; omega)

end CascadeL

-- @tg: verifies:: [[openspec:kernel#Cascading retract]] {level: proof}
/-- After a cascaded retract, no live link that survives touches a retracted
element, except a `domain` or `range` link whose object it is (which
`type-in-use` then rejects). -/
theorem cascade_closed (g : Graph) (R : List Id) :
    ∀ l ∈ g.liveSet, l.id ∉ cascade g R → ∀ s o, l.link = some (s, o) →
      s ∉ cascade g R ∧ ∀ x, o = .ref x → x ∈ cascade g R → (l.type = P.domain ∨ l.type = P.range) := by
  intro l hl hid s o hlk
  unfold cascade at hid ⊢
  simp only [CascadeL.mem_sortIds] at hid ⊢
  have hfix := CascadeL.cascadeStep_cascade g R
  unfold cascadeStep at hfix
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hfix
  have := hfix l hl
  rw [hlk] at this
  refine ⟨fun hs => this (by simp [hid, hs]), fun x hx hxC => ?_⟩
  subst hx
  refine Classical.byContradiction fun hdr => this ?_
  simp only [not_or] at hdr
  simp [hid, hxC, hdr.1, hdr.2]

-- @tg: verifies:: [[openspec:kernel#Cascading retract]] {level: proof}
/-- Applying a cascaded retract keeps lifetime containment: a link that stays
live keeps a live subject. -/
theorem cascade_preserves_containment (g : Graph) (R : List Id) (t : Timestamp) :
    ∀ l ∈ Graph.liveSet (g.map (closeAt (cascade g R) t)), ∀ s o, l.link = some (s, o) →
      (∃ v ∈ g.liveSet, v.id = s) → ∃ v ∈ Graph.liveSet (g.map (closeAt (cascade g R) t)), v.id = s := by
  intro l hl s o hlk ⟨v, hv, hvs⟩
  simp only [Graph.liveSet, List.mem_filter, List.mem_map] at hl hv
  obtain ⟨⟨e, he, rfl⟩, hlive⟩ := hl
  have hC : e.id ∉ cascade g R ∧ e.live = true := by
    unfold closeAt at hlive; split at hlive
    · simp [Element.live, Interval.isOpen] at hlive
    · rename_i hc
      have hel : e.live = true := hlive
      refine ⟨fun hm => hc ?_, hel⟩
      simp [hel, hm]
  have hce : closeAt (cascade g R) t e = e := by unfold closeAt; simp [hC.1]
  rw [hce] at hlk
  have hs := (cascade_closed g R e (List.mem_filter.2 ⟨he, hC.2⟩) hC.1 s o hlk).1
  refine ⟨v, ?_, hvs⟩
  have hcv : closeAt (cascade g R) t v = v := by
    unfold closeAt; simp [hvs, hs]
  simp only [Graph.liveSet, List.mem_filter, List.mem_map]
  exact ⟨⟨v, hv.1, hcv⟩, hv.2⟩

/-- The graphs a store reaches from its initial graph `base` (the prelude and the
shipped vocabulary) through successful commits. `RunReachable` (FastCheck)
refines this with the Checker of each commit. -/
inductive Reachable (H : Bytes → Bytes) : Graph → Prop
  | base : Reachable H base
  | step {g g' : Graph} {d : Delta} {clock : Timestamp} {r : CommitResult} :
      Reachable H g → commit H g d clock = .ok (g', r) → Reachable H g'

/-! ## Commit preserves well-formedness -/

theorem base_ids_nodup : (base.map (·.id)).Nodup := by decide +kernel

theorem eq_of_nodup_map {α β} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l →
    f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, h, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (hab ▸ List.mem_map_of_mem hb) h.1
    · exact absurd (hab.symm ▸ List.mem_map_of_mem ha) h.1
    · exact eq_of_nodup_map f h.2 ha hb hab

theorem kinv_base (H : Bytes → Bytes) : KInv H base := by
  refine ⟨CI.base_ri, fun v hv w hw hid => ?_, fun v hv w hw hid _ => ?_⟩
  · rw [eq_of_nodup_map (·.id) base_ids_nodup hv hw hid]; exact ⟨rfl, rfl, rfl⟩
  · rw [eq_of_nodup_map (·.id) base_ids_nodup hv hw hid]

theorem pairwise_of_all {α} {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, R a b) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.pairwise_cons.2 ⟨fun b hb => h _ (by simp) b (by simp [hb]),
      pairwise_of_all fun a ha b hb => h a (by simp [ha]) b (by simp [hb])⟩

theorem caAny_of_ca {g : Graph} {v : Element} (h : PS.isContentAddressed g.liveSet v = true) : caAny g v = true := by
  unfold PS.isContentAddressed at h
  unfold caAny
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp [h]
  · unfold PS.isKeyLink at h
    cases hl : v.link with
    | none => rw [hl] at h; cases h
    | some p =>
      obtain ⟨s, o⟩ := p
      rw [hl] at h
      simp only at h
      unfold PS.typeOf at h
      cases hf : PS.find g.liveSet s with
      | none => rw [hf] at h; cases h
      | some se =>
        rw [hf] at h
        simp only [Option.map_some] at h
        have hse := List.mem_filter.1 (List.mem_of_find?_eq_some hf)
        have hid := Typing.PS.find_id hf
        simp only [hl, Bool.or_eq_true]
        exact .inr (List.any_eq_true.2 ⟨se, hse.1, by simp [hid, List.contains_iff_mem.1 h]⟩)

/-- The invariant gives `noCollisionB`. -/
theorem noCollision_of_kinv {H : Bytes → Bytes} {g : Graph} (hI : KInv H g) : noCollisionB g g.liveSet = true := by
  unfold noCollisionB
  rw [CommitWf.pairwiseB_iff]
  apply pairwise_of_all
  intro v hv w hw
  by_cases hid : v.id = w.id
  · cases hca : PS.isContentAddressed g.liveSet v
    · simp
    · simp [hI.key v hv w hw hid (caAny_of_ca hca)]
  · simp [hid]

theorem base_no_keys' : (Graph.liveSet base).all (fun e =>
    !(e.isAtom && !(PS.marks (Graph.liveSet base) e.type).isEmpty) &&
    !PS.isKeyLink (Graph.liveSet base) e) = true := by decide +kernel

/-- The initial graph is well-formed whatever the hash. -/
theorem base_wf' (H : Bytes → Bytes) : WF H base := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := base_wf
  refine ⟨h1, h2, fun e he => ?_, h4, h5⟩
  have := h3 e he
  have h := List.all_eq_true.1 base_no_keys' e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [wfEl, Rules.keyHashOk, h.1, h.2, Bool.false_eq_true, ite_false] at this ⊢
  exact this

/-- What a successful commit on a well-formed graph gives about its candidate. -/
theorem commit_K {H : Bytes → Bytes} {g : Graph} {d : Delta} {clock : Timestamp} (hw : WF H g)
    (hA : Rules.AllHold (mkCand H g d (txTime g clock))) : CommitWf.K (mkCand H g d (txTime g clock)) := by
  have hntx := mkCand_N_tx H g d (txTime g clock)
  refine ⟨CommitWf.mkCand_shp _ _ _ _, fun e he => ?_, fun e he => ?_, hA, hw, ?_, txTime_gt g clock, hntx⟩
  · simp [Element.live, Interval.isOpen, hntx e he]
  · rw [CommitWf.N_eq_N' hA.2.1 hA.2.2.1]; exact he
  · intro l hl hlC s o hlk
    exact cascade_closed g _ l hl hlC s o hlk

/-- A successful commit on a well-formed graph that satisfies `KInv` gives a
well-formed graph that satisfies `KInv`. -/
theorem commit_preserves_wf_of_inv {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hI : KInv H g) (hw : WF H g) (h : commit H g d clock = .ok (g', r)) :
    WF H g' ∧ KInv H g' := by
  rcases CommitWf.commit_ok_cases h with rfl | ⟨hA, rfl⟩
  · exact ⟨hw, hI⟩
  · have h1 := CommitWf.prelude_mem hw h
    have h2 := CommitWf.disjoint_tx hw h
    have h3 := CommitWf.subOf_acyclic hw h
    have h4 := CommitWf.wfEl_new hA
    have hk := commit_K hw hA
    have hold := commit_rest hk hI
    generalize hc : mkCand H g d (txTime g clock) = c at hA h1 h2 h3 h4 hk hold ⊢
    have hH : c.H = H := by rw [← hc]; rfl
    have hg : c.g = g := by rw [← hc]; rfl
    have hs : c.post = g.map (closeAt c.C c.t) ++ c.N := by rw [← hc]; exact mkCand_post _ _ _ _
    have hI' : KInv H c.post := hH ▸ hold.2
    refine ⟨⟨h1, h2, fun e he => ?_, h3, noCollision_of_kinv hI'⟩, hI'⟩
    have he' : e ∈ c.P := he
    rw [Cand.P, hs] at he'
    rcases CommitWf.mem_post_live he' with ⟨heG, hC⟩ | hN
    · have heG' : e ∈ c.G := by rw [Cand.G, hg]; exact heG
      rw [← hH]; exact hk.wfEl_keep heG' hC (hold.1 e heG' hC)
    · exact h4 e hN

/-- Graphs a store reaches are well-formed and satisfy `KInv`. -/
theorem reachable_inv {H : Bytes → Bytes} {g : Graph} (hr : Reachable H g) : WF H g ∧ KInv H g := by
  induction hr with
  | base => exact ⟨base_wf' H, kinv_base H⟩
  | step _ hc ih => exact commit_preserves_wf_of_inv ih.2 ih.1 hc

-- @tg: verifies:: [[openspec:kernel#Well-formed graphs]] {level: proof}
/-- A successful commit on a well-formed graph that a store reaches gives a
well-formed graph. Reachability is needed: `Sc.commit_preserves_wf_needs_reachability`
(CommitWfCex.lean) is a `WF` graph, not reachable, whose closed versions of one
key-link id disagree while the subject is not live; a commit that re-asserts the
subject makes them content-addressed and breaks `noCollisionB`. -/
theorem commit_preserves_wf {H : Bytes → Bytes} {g g' : Graph} {d : Delta} {clock : Timestamp}
    {r : CommitResult} (hr : Reachable H g) (hw : WF H g) (h : commit H g d clock = .ok (g', r)) : WF H g' :=
  (commit_preserves_wf_of_inv (reachable_inv hr).2 hw h).1

end Metastrudel
