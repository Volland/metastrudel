import Metastrudel.CodecCommit
import Metastrudel.Cascade

/-!
# Retracting a stored program commits (task 3.7)

The plan is in `openspec/changes/add-query-codec/design.md`. `unpinned` leaves a fixpoint: no live
Element outside the retracted set names a retracted node, or is homed in or typed by one. This file
proves that fixpoint, then what the commit rules and `decode` read from it.
-/

namespace Metastrudel.Query
open Metastrudel

/-- The nodes `unpinned` drops in one round. -/
def pinnedOf (g : List Element) (root : Id) (R : List Id) : List Id :=
  R.filter fun x => x != root && g.any fun l =>
    l.live && (((l.home == x || l.type == x) && !R.contains l.id) || (l.object? == some (.ref x) && match l.subject? with
      | some s => !R.contains s
      | none => false))

theorem unpinned_succ (g : List Element) (root : Id) (f : Nat) (R : List Id) :
    unpinned g root (f + 1) R = if (pinnedOf g root R).isEmpty then R else
      unpinned g root f (R.filter (!(pinnedOf g root R).contains ·)) := rfl

/-- `unpinned` only drops ids. -/
theorem unpinned_sub (g : List Element) (root : Id) : ∀ (f : Nat) (R : List Id), ∀ x ∈ unpinned g root f R, x ∈ R
  | 0, R, x, hx => hx
  | f + 1, R, x, hx => by
    rw [unpinned_succ] at hx
    split at hx
    · exact hx
    · exact (List.mem_filter.1 (unpinned_sub g root f _ x hx)).1

/-- `unpinned` keeps the root. -/
theorem unpinned_root (g : List Element) (root : Id) : ∀ (f : Nat) (R : List Id), root ∈ R → root ∈ unpinned g root f R
  | 0, R, h => h
  | f + 1, R, h => by
    rw [unpinned_succ]
    split
    · exact h
    · refine unpinned_root g root f _ (List.mem_filter.2 ⟨h, ?_⟩)
      have hn : root ∉ pinnedOf g root R := fun hm => by
        have := (List.mem_filter.1 hm).2
        simp at this
      simpa using hn

/-- With more fuel than ids, `unpinned` reaches a fixpoint: nothing is pinned. -/
theorem unpinned_fix (g : List Element) (root : Id) : ∀ (f : Nat) (R : List Id), R.length < f →
    pinnedOf g root (unpinned g root f R) = []
  | 0, R, h => absurd h (Nat.not_lt_zero _)
  | f + 1, R, h => by
    rw [unpinned_succ]
    split
    · rename_i he; exact List.isEmpty_iff.1 he
    · rename_i he
      apply unpinned_fix g root f
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using he)
      have hxR := (List.mem_filter.1 hx).1
      have : (R.filter (!(pinnedOf g root R).contains ·)).length < R.length := by
        rw [List.length_filter_lt_length_iff_exists]
        exact ⟨x, hxR, by simpa using hx⟩
      omega

/-! ### `keyReach` -/

theorem keyReach_seen (h : Id) (g : List Element) : ∀ (f : Nat) (seen : List Id), ∀ x ∈ seen, x ∈ keyReach h g f seen
  | 0, seen, x, hx => hx
  | f + 1, seen, x, hx => by
    simp only [keyReach]
    split
    · exact hx
    · exact keyReach_seen h g f _ x (List.mem_append_left _ hx)

theorem keyReach_nodup (h : Id) (g : List Element) : ∀ (f : Nat) (seen : List Id), seen.Nodup → (keyReach h g f seen).Nodup
  | 0, seen, hn => hn
  | f + 1, seen, hn => by
    simp only [keyReach]
    split
    · exact hn
    · refine keyReach_nodup h g f _ (List.nodup_append.2 ⟨hn, ?_, ?_⟩)
      · exact (nodup_eraseDups _).filter _
      · intro a ha b hb hab
        subst hab
        have := (List.mem_filter.1 hb).2
        have h2 : seen.contains a = false := by simpa using this
        have h3 := List.contains_iff_mem.2 ha
        rw [h2] at h3; exact Bool.false_ne_true h3

theorem keyChildren_sub (h : Id) (g : List Element) (x y : Id) (hy : y ∈ keyChildren h g x) :
    ∃ c, findEl g y = some c ∧ c.link.isNone = true := by
  unfold keyChildren at hy
  cases hx : findEl g x with
  | none => rw [hx] at hy; simp at hy
  | some e =>
    rw [hx] at hy
    obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 hy
    cases hlk : l.link with
    | none => rw [hlk] at hl; simp at hl
    | some p =>
      obtain ⟨s, o⟩ := p
      rw [hlk] at hl
      cases o with
      | val v => simp at hl
      | ref z =>
        simp only at hl
        cases hz : findEl g z with
        | none => rw [hz] at hl; simp at hl
        | some c =>
          rw [hz] at hl
          by_cases hc : (c.live && c.home == h && c.link.isNone) = true
          · simp only [hc, ite_true, Option.some.injEq] at hl
            subst hl
            exact ⟨c, hz, by simp only [Bool.and_eq_true] at hc; exact hc.2⟩
          · simp [hc] at hl

/-- Every node `keyReach` finds is an Element of `g`, an atom if the start was. -/
theorem keyReach_atoms (h : Id) (g : List Element) : ∀ (f : Nat) (seen : List Id),
    (∀ x ∈ seen, ∃ c, findEl g x = some c ∧ c.link.isNone = true) →
    ∀ x ∈ keyReach h g f seen, ∃ c, findEl g x = some c ∧ c.link.isNone = true
  | 0, seen, hs => hs
  | f + 1, seen, hs => by
    simp only [keyReach]
    split
    · exact hs
    · refine keyReach_atoms h g f _ (fun x hx => ?_)
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · obtain ⟨hx1, -⟩ := List.mem_filter.1 hx
        obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 hx1)
        exact keyChildren_sub h g y x hy

/-! ### The retracted set -/

def othersOf (h root : Id) (G : List Element) : List Id :=
  (G.filter fun p => p.live && p.type == Q.Program && p.home == h && p.link.isNone && p.id != root).map (·.id)

def sharedOf (h root : Id) (G : List Element) : List Id := keyReach h G (G.length + 1) (othersOf h root G)

def mineOf (h root : Id) (G : List Element) : List Id :=
  (keyReach h G (G.length + 1) [root]).filter fun x => x == root || !(sharedOf h root G).contains x

/-- The ids `retractProgram` retracts, the root included. -/
def retractSet (h root : Id) (G : List Element) : List Id := unpinned G root (G.length + 1) (mineOf h root G)

theorem retractProgram_ok {H : Bytes → Bytes} {h root : Id} {G : List Element} {d : Delta}
    (hr : retractProgram H h root G = .ok d) :
    (∃ e, findEl G root = some e ∧ e.live = true ∧ e.type = Q.Program ∧ e.home = h ∧ e.link = none) ∧
    d = .retract root :: (((retractSet h root G).filter (· != root)).mergeSort (fun a b => a.raw ≤ b.raw)).map .retract := by
  unfold retractProgram at hr
  cases hf : findEl G root with
  | none => rw [hf] at hr; simp at hr
  | some e =>
    rw [hf] at hr
    by_cases hc : (e.live && e.type == Q.Program && e.home == h && e.link.isNone) = true
    · simp only [hc, ite_true, Except.ok.injEq] at hr
      subst hr
      refine ⟨⟨e, rfl, ?_⟩, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, by simpa using hc.2⟩
    · simp [hc] at hr

section RetractSet
variable {H : Bytes → Bytes} {h root : Id} {G : List Element}

theorem root_mem_retractSet : root ∈ retractSet h root G := by
  unfold retractSet
  refine unpinned_root _ _ _ _ ?_
  unfold mineOf
  exact List.mem_filter.2 ⟨keyReach_seen h G _ _ root List.mem_cons_self, by simp⟩

theorem retractSet_atoms (hroot : ∃ e, findEl G root = some e ∧ e.link = none) :
    ∀ x ∈ retractSet h root G, ∃ c, findEl G x = some c ∧ c.link.isNone = true := by
  intro x hx
  unfold retractSet at hx
  have h1 := unpinned_sub G root _ _ x hx
  unfold mineOf at h1
  have h2 := (List.mem_filter.1 h1).1
  refine keyReach_atoms h G _ [root] (fun y hy => ?_) x h2
  simp only [List.mem_singleton] at hy; subst hy
  obtain ⟨e, he, hl⟩ := hroot
  exact ⟨e, he, by simp [hl]⟩

theorem other_not_retracted {r' : Id} (hne : r' ≠ root) (hr : r' ∈ othersOf h root G) :
    r' ∉ retractSet h root G := by
  intro hx
  unfold retractSet at hx
  have h1 := unpinned_sub G root _ _ r' hx
  unfold mineOf at h1
  have h2 := (List.mem_filter.1 h1).2
  have h3 : r' ∈ sharedOf h root G := keyReach_seen h G _ _ r' hr
  have hn : (r' == root) = false := by simpa using hne
  simp only [hn, Bool.false_or, Bool.not_eq_true'] at h2
  exact absurd h3 (by simpa using h2)

theorem mineOf_len (hroot : ∃ e, findEl G root = some e ∧ e.link = none) :
    (mineOf h root G).length < G.length + 1 := by
  obtain ⟨e0, he0, hl0⟩ := hroot
  have hnd : (keyReach h G (G.length + 1) [root]).Nodup := keyReach_nodup h G _ _ (by simp)
  have hsub : ∀ x ∈ keyReach h G (G.length + 1) [root], x ∈ G.map (·.id) := by
    intro x hx
    obtain ⟨c, hc, -⟩ := keyReach_atoms h G _ [root] (fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact ⟨e0, he0, by simp [hl0]⟩) x hx
    have hm := List.mem_of_find?_eq_some (by unfold findEl at hc; exact hc)
    have hid : c.id = x := by
      have := List.find?_some (by unfold findEl at hc; exact hc)
      simpa only [beq_iff_eq] using this
    exact List.mem_map.2 ⟨c, hm, hid⟩
  have := hnd.length_le_of_subset hsub
  simp only [List.length_map] at this
  have h2 : (mineOf h root G).length ≤ (keyReach h G (G.length + 1) [root]).length := List.length_filter_le _ _
  omega

end RetractSet
section RetractFix
variable {h root : Id} {G : List Element}

/-- Nothing outside the retracted set names a retracted node, or is homed in or typed by one. -/
theorem retractSet_unpinned (hroot : ∃ e, findEl G root = some e ∧ e.link = none) :
    ∀ x ∈ retractSet h root G, x ≠ root → ∀ l ∈ G, l.live = true →
      ¬ ((l.home = x ∨ l.type = x) ∧ l.id ∉ retractSet h root G) ∧
      ¬ (l.object? = some (.ref x) ∧ ∃ s, l.subject? = some s ∧ s ∉ retractSet h root G) := by
  intro x hx hxr l hl hlive
  have hfix := unpinned_fix G root (G.length + 1) (mineOf h root G) (mineOf_len hroot)
  unfold pinnedOf at hfix
  have hnot := (List.filter_eq_nil_iff.1 hfix) x hx
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hxr, not_false_eq_true, true_and, List.any_eq_true, not_exists,
    not_and] at hnot
  have := hnot l hl
  simp only [hlive, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  have this := this trivial
  unfold retractSet
  constructor
  · rintro ⟨h1, h2⟩
    apply this
    left
    refine ⟨h1, ?_⟩
    simpa using h2
  · rintro ⟨h1, s, hs, h2⟩
    apply this
    right
    refine ⟨h1, ?_⟩
    rw [hs]
    simpa using h2

theorem cascadeF_mono (L : List Element) : ∀ (n : Nat) (R : List Id), ∀ x ∈ R, x ∈ cascadeF L n R
  | 0, R, x, hx => hx
  | n + 1, R, x, hx => by
    simp only [cascadeF]
    split
    · exact hx
    · exact cascadeF_mono L n _ x (List.mem_append_left _ hx)

/-- A retracted id is a requested one, or a Link that hangs on a retracted id. -/
theorem cascadeF_cases (L : List Element) : ∀ (n : Nat) (R : List Id), ∀ y ∈ cascadeF L n R,
    y ∈ R ∨ ∃ l ∈ L, l.id = y ∧ ∃ s o, l.link = some (s, o) ∧
      (s ∈ cascadeF L n R ∨ ∃ x, o = .ref x ∧ x ∈ cascadeF L n R ∧ l.type ≠ P.domain ∧ l.type ≠ P.range)
  | 0, R, y, hy => Or.inl hy
  | n + 1, R, y, hy => by
    have hrec : cascadeF L (n + 1) R = if (dedupIds (cascadeStep L R)).isEmpty then R else
        cascadeF L n (R ++ dedupIds (cascadeStep L R)) := rfl
    by_cases hE : (dedupIds (cascadeStep L R)).isEmpty = true
    · rw [hrec, if_pos hE] at hy; exact Or.inl hy
    · rw [hrec, if_neg hE] at hy
      rcases cascadeF_cases L n _ y hy with hy' | ⟨l, hl, hid, s, o, hlk, hs⟩
      · rcases List.mem_append.1 hy' with hy'' | hy''
        · exact Or.inl hy''
        · right
          have h1 := (mem_dedupIds _ _).1 hy''
          unfold cascadeStep at h1
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h1
          obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
          cases hlk : l.link with
          | none => rw [hlk] at hl2; simp at hl2
          | some p =>
            obtain ⟨s, o⟩ := p
            rw [hlk] at hl2
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hl2
            refine ⟨l, hl1, rfl, s, o, hlk, ?_⟩
            have hRsub : ∀ z, z ∈ R → z ∈ cascadeF L (n + 1) R := cascadeF_mono L (n + 1) R
            rcases hl2.2 with hs | hs
            · exact Or.inl (hRsub s (List.contains_iff_mem.1 hs))
            · cases o with
              | val v => simp at hs
              | ref x =>
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
                refine Or.inr ⟨x, rfl, hRsub x (List.contains_iff_mem.1 hs.1), ?_, ?_⟩ <;>
                  simp_all
      · right
        refine ⟨l, hl, hid, s, o, hlk, ?_⟩
        rw [hrec, if_neg hE]
        exact hs

end RetractFix
/-! ### The candidate of a retract delta -/

section RetractCand
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h root : Id}

/-- The delta of retracting the set `RS` (with the root first). -/
abbrev retractDelta (root : Id) (Rs : List Id) : Delta := .retract root :: Rs.map .retract

theorem retract_N (root : Id) (Rs : List Id) : (mkCand H g (retractDelta root Rs) t).N = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  have he' := he
  simp only [mkCand] at he'
  rw [List.mem_eraseDups, List.mem_filter] at he'
  obtain ⟨hr, -⟩ := he'
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hr
  obtain ⟨op, hop, hn'⟩ := List.mem_filterMap.1 hn
  cases op with
  | retract i => simp at hn'
  | assert m =>
    have := mem_normalize.1 hop
    simp [retractDelta] at this

theorem retract_R (root : Id) (Rs : List Id) (x : Id) :
    x ∈ (mkCand H g (retractDelta root Rs) t).R ↔ x = root ∨ x ∈ Rs := by
  simp only [mkCand]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨op, hop, hx⟩
    have := mem_normalize.1 hop
    simp only [retractDelta, List.mem_cons, List.mem_map] at this
    rcases this with rfl | ⟨y, hy, rfl⟩
    · simp only [Option.some.injEq] at hx; exact Or.inl hx.symm
    · simp only [Option.some.injEq] at hx; subst hx; exact Or.inr hy
  · rintro (rfl | hx)
    · exact ⟨.retract x, mem_normalize.2 (by simp [retractDelta]), rfl⟩
    · exact ⟨.retract x, mem_normalize.2 (by simp [retractDelta, hx]), rfl⟩

theorem retract_C (root : Id) (Rs : List Id) :
    (mkCand H g (retractDelta root Rs) t).C = cascade g (mkCand H g (retractDelta root Rs) t).R := rfl

theorem retract_post (root : Id) (Rs : List Id) :
    (mkCand H g (retractDelta root Rs) t).post =
      g.map (closeAt (mkCand H g (retractDelta root Rs) t).C t) := by
  have := retract_N (H := H) (g := g) (t := t) root Rs
  have h2 : (mkCand H g (retractDelta root Rs) t).post =
      g.map (closeAt (mkCand H g (retractDelta root Rs) t).C t) ++ (mkCand H g (retractDelta root Rs) t).N := rfl
  rw [h2, this, List.append_nil]

end RetractCand
/-! ### What survives the cascade -/

section Survive
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h root : Id}

/-- The set the delta retracts: the root and the nodes `retractProgram` found. -/
abbrev RS (g : Graph) (h root : Id) : List Id := retractSet h root (homed g h)

/-- The cascade of the retract set, as the commit computes it. -/
abbrev CS (g : Graph) (h root : Id) : List Id := cascade g (RS g h root)

theorem mem_homed {x : Element} (hx : x ∈ homed g h) : x ∈ g ∧ x.live = true ∧ x.home = h := by
  unfold homed at hx
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem mem_homed_of {x : Element} (h1 : x ∈ g) (h2 : x.live = true) (h3 : x.home = h) : x ∈ homed g h := by
  unfold homed
  exact List.mem_filter.2 ⟨h1, by simp [h2, h3]⟩

theorem RS_live (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none) :
    ∀ x ∈ RS g h root, ∃ e ∈ g.liveSet, e.id = x ∧ e.link = none ∧ e.home = h := by
  intro x hx
  obtain ⟨c, hc, hl⟩ := retractSet_atoms hroot x hx
  have hm := List.mem_of_find?_eq_some (by unfold findEl at hc; exact hc)
  have hid : c.id = x := by
    have := List.find?_some (by unfold findEl at hc; exact hc)
    simpa only [beq_iff_eq] using this
  obtain ⟨h1, h2, h3⟩ := mem_homed hm
  exact ⟨c, List.mem_filter.2 ⟨h1, h2⟩, hid, by simpa using hl, h3⟩

theorem RS_sub_CS (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none) :
    ∀ x ∈ RS g h root, x ∈ CS g h root := by
  intro x hx
  obtain ⟨e, he, hid, -⟩ := RS_live hroot x hx
  unfold CS cascade
  rw [CascadeL.mem_sortIds]
  refine cascadeF_mono _ _ _ x ((mem_dedupIds _ _).2 (List.mem_filter.2 ⟨hx, ?_⟩))
  exact List.any_eq_true.2 ⟨e, (List.mem_filter.1 he).1, by simp [(List.mem_filter.1 he).2, hid]⟩

theorem CS_cases (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none) :
    ∀ y ∈ CS g h root, y ∈ RS g h root ∨ ∃ l ∈ g.liveSet, l.id = y ∧ ∃ s o, l.link = some (s, o) ∧
      (s ∈ CS g h root ∨ ∃ x, o = .ref x ∧ x ∈ CS g h root ∧ l.type ≠ P.domain ∧ l.type ≠ P.range) := by
  intro y hy
  unfold CS cascade at hy ⊢
  rw [CascadeL.mem_sortIds] at hy
  rcases cascadeF_cases _ _ _ y hy with h1 | ⟨l, hl, hid, s, o, hlk, hs⟩
  · left
    exact (List.mem_filter.1 ((mem_dedupIds _ _).1 h1)).1
  · right
    refine ⟨l, hl, hid, s, o, hlk, ?_⟩
    simp only [CascadeL.mem_sortIds]
    exact hs

/-- A live Link may not name a retracted node (`HomeClosed` for Elements of other homes,
`RootUnreferenced` for the root, `unpinned` for the other nodes). -/
theorem no_link_names_RS (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none)
    {l : Element} (hl : l ∈ g.liveSet) {y : Id} (hy : y ∈ RS g h root) (hobj : l.object? = some (.ref y))
    {s : Id} (hs : l.subject? = some s) (hsR : s ∉ RS g h root) : False := by
  obtain ⟨hlg, hll⟩ := List.mem_filter.1 hl
  obtain ⟨ey, hey, hyid, hylink, hyhome⟩ := RS_live hroot y hy
  have hyH : ey ∈ homed g h := mem_homed_of (List.mem_filter.1 hey).1 (List.mem_filter.1 hey).2 hyhome
  by_cases hlh : l.home = h
  · by_cases hyr : y = root
    · subst hyr
      have := hRU l hlg hll hlh (by rw [hobj])
      rw [hs] at this
      cases this
      exact hsR hy
    · have hlH : l ∈ homed g h := mem_homed_of hlg hll hlh
      exact (retractSet_unpinned hroot y hy hyr l hlH hll).2 ⟨hobj, s, hs, hsR⟩
  · have := (hHC l hlg hll hlh ey hyH).2.2.2
    rw [hyid] at this
    exact this hobj

/-- No Link of a survivor is cascaded. -/
theorem survive (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none)
    (hshallow : ∀ l ∈ g.liveSet, ∀ y, l.object? = some (.ref y) → y ∈ CS g h root → y ∈ RS g h root) :
    ∀ l ∈ g.liveSet, ∀ s, l.subject? = some s → s ∉ CS g h root → l.id ∉ CS g h root := by
  intro l hl s hs hsC hlC
  rcases CS_cases hroot l.id hlC with hS | ⟨l', hl', hid, s', o', hlk', hcase⟩
  · obtain ⟨e, he, hid, hlk, -⟩ := RS_live hroot l.id hS
    have := live_unique hw he hl hid
    rw [← this] at hs
    simp [Element.subject?, hlk] at hs
  · have hll := live_unique hw hl' hl hid
    subst hll
    have hs' : s' = s := by simpa [Element.subject?, hlk'] using hs
    subst hs'
    rcases hcase with h1 | ⟨y, ho, hyC, -, -⟩
    · exact hsC h1
    · have hobj : l'.object? = some (.ref y) := by simp [Element.object?, hlk', ho]
      have hyR := hshallow l' hl y hobj hyC
      exact no_link_names_RS hw hHC hRU hroot hl hyR hobj hs (fun hsR => hsC (RS_sub_CS hroot _ hsR))

end Survive

/-! ### The decoder reads the same data -/

section DecodeAgree
variable (N : Id → Prop)

/-- Two contexts that read alike at every id `N` holds of. -/
def ReadAgree (c1 c2 : Ctx) : Prop :=
  c1.H = c2.H ∧ c1.h = c2.h ∧ c1.root = c2.root ∧
    ∀ p x ts, N x → c1.read p x ts = c2.read p x ts

/-- Every Ref object of the entries satisfies `N`. -/
def EntN (es : List KeyEntry) : Prop := ∀ e ∈ es, ∀ z, e.object = .ref z → N z

variable {N}

theorem mapM_congr_ok {α β : Type} {f f' : α → Except CodecError β} :
    ∀ (l : List α), (∀ a ∈ l, f a = f' a) → l.mapM f = l.mapM f'
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons]
    rw [h a List.mem_cons_self, mapM_congr_ok l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem one_mem {x t : Id} {es : List KeyEntry} {o : Metastrudel.Term} (h : one x t es = .ok o) :
    ∃ e ∈ es, e.object = o := by
  unfold one at h
  cases hl : ofType t es with
  | nil => rw [hl] at h; cases h
  | cons e rest =>
    cases rest with
    | nil =>
      rw [hl] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨e, (List.mem_filter.1 (by unfold ofType at hl; rw [hl]; exact List.mem_cons_self)).1, h⟩
    | cons _ _ => rw [hl] at h; cases h

theorem opt_mem {x t : Id} {es : List KeyEntry} {o : Metastrudel.Term} (h : opt x t es = .ok (some o)) :
    ∃ e ∈ es, e.object = o := by
  unfold opt at h
  cases hl : ofType t es with
  | nil => rw [hl] at h; cases h
  | cons e rest =>
    cases rest with
    | nil =>
      rw [hl] at h
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      exact ⟨e, (List.mem_filter.1 (by unfold ofType at hl; rw [hl]; exact List.mem_cons_self)).1, h⟩
    | cons _ _ => rw [hl] at h; cases h

theorem seq_mem {x t : Id} {es : List KeyEntry} {os : List Metastrudel.Term} (h : seq x t es = .ok os) :
    ∀ o ∈ os, ∃ e ∈ es, e.object = o := by
  unfold seq at h
  obtain ⟨ps, hps, h⟩ := bind_eq_ok h
  intro o ho
  have hmem : ∃ n, (n, o) ∈ ps := by
    simp only at h
    split at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨⟨n, o'⟩, hp, rfl⟩ := List.mem_map.1 ho
      exact ⟨n, (List.mem_mergeSort.1 hp)⟩
    · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, Except.bind, bind])
  obtain ⟨n, hn⟩ := hmem
  obtain ⟨e, he, hfe⟩ := mapM_ok_mem hps _ hn
  have he' := (List.mem_filter.1 he).1
  cases hp : posOf e with
  | none => rw [hp] at hfe; simp at hfe
  | some m =>
    rw [hp] at hfe
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hfe
    exact ⟨e, he', hfe.2⟩

theorem readNode_objs {H : Bytes → Bytes} {h : Id} {G : List Element} {p x : Id} {ts : List Id} {t : Id}
    {es : List KeyEntry} (hr : readNode H h G p x ts = .ok (t, es)) :
    ∀ e ∈ es, ∃ l ∈ G, l.subject? = some x ∧ l.object? = some e.object := by
  unfold readNode at hr
  split at hr
  · rename_i e he
    by_cases c1 : ts.contains e.type = true
    · simp only [c1, ite_true] at hr
      by_cases c2 : (e.home == h && e.link.isNone) = true
      · simp only [c2, ite_true] at hr
        obtain ⟨es', hes', hr'⟩ := bind_eq_ok hr
        by_cases c3 : (x == contentId H h e.type es') = true
        · simp only [c3, ite_true] at hr'
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr'
          obtain ⟨-, rfl⟩ := hr'
          intro en hen
          obtain ⟨l, hl, hf⟩ := mapM_ok_mem hes' en hen
          have hl' := List.mem_filter.1 (mem_firstById hl)
          refine ⟨l, hl'.1, ?_, ?_⟩
          · have := hl'.2
            simp only [Bool.and_eq_true, beq_iff_eq] at this
            exact this.1
          · cases hlk : l.link with
            | none => rw [hlk] at hf; simp at hf
            | some pr =>
              obtain ⟨s', o⟩ := pr
              rw [hlk] at hf
              simp only at hf
              obtain ⟨sub, -, hf2⟩ := bind_eq_ok hf
              by_cases c4 : (l.home == h && l.id == keyLinkId H x ⟨l.type, o, sub⟩) = true
              · simp only [c4, ite_true] at hf2
                simp only [pure, Except.pure, Except.ok.injEq] at hf2
                subst hf2
                simp [Element.object?, hlk]
              · simp [c4, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hf2
        · simp [c3, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hr'
      · simp [c2, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hr
    · have c1' : e.type ∉ ts := by simpa using c1
      simp [c1', throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hr
  · simp [throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at hr

theorem findEl_filter {keep : Element → Bool} {x : Id} : ∀ (l : List Element),
    (∀ e ∈ l, e.id = x → keep e = true) → findEl (l.filter keep) x = findEl l x
  | [], _ => rfl
  | a :: l, h => by
    unfold findEl at *
    by_cases hk : keep a = true
    · simp only [List.filter_cons, hk, ite_true, List.find?_cons]
      by_cases ha : (a.id == x) = true
      · simp [ha]
      · simp only [ha, Bool.false_eq_true]
        exact findEl_filter l (fun e he => h e (List.mem_cons_of_mem _ he))
    · have hax : (a.id == x) = false := by
        cases hh : (a.id == x) with
        | false => rfl
        | true => exact absurd (h a List.mem_cons_self (by simpa using hh)) hk
      simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false, List.find?_cons, hax]
      exact findEl_filter l (fun e he => h e (List.mem_cons_of_mem _ he))

theorem filter_keep_eq {keep pred : Element → Bool} (l : List Element) (h : ∀ e ∈ l, pred e = true → keep e = true) :
    (l.filter keep).filter pred = l.filter pred := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  cases hp : pred e
  · simp
  · simp [h e he hp]

theorem readSubs_filter {H : Bytes → Bytes} {h x : Id} {G : List Element} {keep : Element → Bool} {l : Element}
    (hk : ∀ e ∈ G, e.subject? = some l.id → keep e = true) :
    readSubs H h x (G.filter keep) l = readSubs H h x G l := by
  unfold readSubs
  rw [filter_keep_eq (pred := fun s => s.subject? == some l.id && (qMarks l.type).contains s.type) G
    (fun e he hp => hk e he (by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1))]

theorem readNode_filter {H : Bytes → Bytes} {h : Id} {G : List Element} {keep : Element → Bool} {p x : Id}
    {ts : List Id} (hid : ∀ e ∈ G, e.id = x → keep e = true)
    (hsub : ∀ y, (y = x ∨ ∃ l ∈ G, l.subject? = some x ∧ l.id = y) → ∀ e ∈ G, e.subject? = some y → keep e = true) :
    readNode H h (G.filter keep) p x ts = readNode H h G p x ts := by
  unfold readNode
  rw [findEl_filter G hid]
  split
  · rename_i e he
    simp only []
    rw [filter_keep_eq (pred := fun l => l.subject? == some x && (qMarks e.type).contains l.type) G
      (fun e' he' hp => hsub x (Or.inl rfl) e' he' (by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1))]
    rw [mapM_congr_ok (f' := fun l => (match l.link with
        | some (_, o) => do
          let sub ← readSubs H h x G l
          unless (l.home == h && l.id == keyLinkId H x ⟨l.type, o, sub⟩) do throw (malformed x "bad key link")
          pure (⟨l.type, o, sub⟩ : KeyEntry)
        | none => throw (malformed x "bad key link") : Except CodecError KeyEntry))
      (firstById (List.filter (fun l => l.subject? == some x && (qMarks e.type).contains l.type) G)) ?key]
    · rfl
    · intro l hl
      have hlG := List.mem_filter.1 (mem_firstById hl)
      have hlx : l.subject? = some x := by
        have := hlG.2
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        exact this.1
      have hrs := readSubs_filter (H := H) (h := h) (x := x) (G := G) (keep := keep) (l := l)
        (fun e he hse => hsub l.id (Or.inr ⟨l, hlG.1, hlx, rfl⟩) e he hse)
      cases hlk : l.link with
      | none => simp
      | some pr =>
        obtain ⟨s', o⟩ := pr
        simp only [hrs]
  · rfl

section Dec
variable {N : Id → Prop} {c1 c2 : Ctx}

/-- What the decoders need of two contexts: they read alike at every id of `N`, and what a node
of `N` reads names only ids of `N`. -/
structure DecAgree (N : Id → Prop) (c1 c2 : Ctx) : Prop where
  same : c1.H = c2.H ∧ c1.h = c2.h ∧ c1.root = c2.root
  read : ∀ p x ts, N x → c1.read p x ts = c2.read p x ts
  objs : ∀ p x ts t es, N x → c2.read p x ts = .ok (t, es) → EntN N es

theorem objN_of_entN {es : List KeyEntry} (hes : EntN N es) {o : Metastrudel.Term}
    (h : ∃ e ∈ es, e.object = o) : ∀ y, o = .ref y → N y := by
  obtain ⟨e, he, rfl⟩ := h
  intro y hy
  exact hes e he y hy

set_option maxRecDepth 100000 in
theorem decVar_agree (hA : DecAgree N c1 c2) {parent x : Id} (hx : N x) :
    decVar c1 parent x = decVar c2 parent x := by
  unfold decVar
  rw [hA.read parent x [Q.Var] hx]

set_option maxRecDepth 100000 in
theorem decSlot_agree (hA : DecAgree N c1 c2) (parent : Id) (os : Bool) {o : Metastrudel.Term}
    (ho : ∀ y, o = .ref y → N y) : decSlot c1 parent os o = decSlot c2 parent os o := by
  cases o with
  | val v => simp only [decSlot]
  | ref y =>
    simp only [decSlot]
    rw [hA.read parent y [Q.Var, Q.Const] (ho y rfl)]

theorem decOptSlot_agree (hA : DecAgree N c1 c2) (x t : Id) (os : Bool) {es : List KeyEntry} (hes : EntN N es) :
    decOptSlot c1 x t os es = decOptSlot c2 x t os es := by
  unfold decOptSlot
  cases ho : opt x t es with
  | error e => simp only [bind, Except.bind]
  | ok v =>
    cases v with
    | none => simp only [bind, Except.bind, pure, Except.pure]
    | some o =>
      simp only [bind, Except.bind, Functor.map, Except.map]
      rw [decSlot_agree hA x os (objN_of_entN hes (opt_mem ho))]

theorem decMatch_agree (hA : DecAgree N c1 c2) (x : Id) {es : List KeyEntry} (hes : EntN N es) :
    decMatch c1 x es = decMatch c2 x es := by
  have e : ∀ x t os, decOptSlot c1 x t os es = decOptSlot c2 x t os es :=
    fun x t os => decOptSlot_agree hA x t os hes
  unfold decMatch
  simp only [e]

theorem refOf_eq {x y : Id} {o : Metastrudel.Term} (h : refOf x o = .ok y) : o = .ref y := by
  cases o with
  | ref z => simp only [refOf, pure, Except.pure, Except.ok.injEq] at h; rw [h]
  | val v => simp [refOf, throw, throwThe, MonadExceptOf.throw] at h

theorem one_N {es : List KeyEntry} (hes : EntN N es) {x t : Id} {o : Metastrudel.Term}
    (h : one x t es = .ok o) : ∀ y, o = .ref y → N y := objN_of_entN hes (one_mem h)

theorem seq_N {es : List KeyEntry} (hes : EntN N es) {x t : Id} {os : List Metastrudel.Term}
    (h : seq x t es = .ok os) : ∀ o ∈ os, ∀ y, o = .ref y → N y :=
  fun o ho => objN_of_entN hes (seq_mem h o ho)

theorem decTerm_agree_mapM (hA : DecAgree N c1 c2) (f d : Nat) (x : Id)
    (IH : ∀ (p : Id) (t : Metastrudel.Term), (∀ y, t = .ref y → N y) → decTerm c1 f d p t = decTerm c2 f d p t)
    {es : List KeyEntry} (hes : EntN N es) {t : Id} {os : List Metastrudel.Term} (h : seq x t es = .ok os) :
    os.mapM (decTerm c1 f d x) = os.mapM (decTerm c2 f d x) :=
  mapM_congr_ok os (fun o ho => IH x o (seq_N hes h o ho))

/-- A term decodes alike in two contexts that read alike. -/
theorem decTerm_agree (hA : DecAgree N c1 c2) : ∀ (f d : Nat) (p : Id) (t : Metastrudel.Term),
    (∀ y, t = .ref y → N y) → decTerm c1 f d p t = decTerm c2 f d p t
  | 0, d, p, t, ht => by simp only [decTerm, Ctx.outOfFuel, hA.same.2.2]
  | f + 1, 0, p, t, ht => by simp only [decTerm]
  | f + 1, d + 1, p, .val v, ht => by simp only [decTerm]
  | f + 1, d + 1, p, .ref x, ht => by
    have hx : N x := ht x rfl
    simp only [decTerm]
    rw [show c1.read p x [Q.Var, Q.Const, Q.App, Q.Lam] = c2.read p x [Q.Var, Q.Const, Q.App, Q.Lam] from
      hA.read p x _ hx]
    cases hr : c2.read p x [Q.Var, Q.Const, Q.App, Q.Lam] with
    | error e => simp only [bind, Except.bind]
    | ok r =>
      obtain ⟨t', es⟩ := r
      have hes := hA.objs p x _ t' es hx hr
      simp only [bind, Except.bind]
      have IH := decTerm_agree hA f d
      by_cases hv : (t' == Q.Var) = true
      · simp only [hv, ite_true]
      · by_cases hc : (t' == Q.Const) = true
        · simp only [hv, hc, Bool.false_eq_true, ite_false, ite_true]
        · by_cases ha : (t' == Q.App) = true
          · simp only [hv, hc, ha, Bool.false_eq_true, ite_false, ite_true]
            cases h1 : one x Q.fun_ es with
            | error e => rfl
            | ok o1 =>
              dsimp only
              cases h2 : refOf x o1 with
              | error e => rfl
              | ok y1 =>
                dsimp only
                cases h3 : seq x Q.arg es with
                | error e => rfl
                | ok os =>
                  dsimp only
                  rw [decTerm_agree_mapM hA f d x IH hes h3]
          · simp only [hv, hc, ha, Bool.false_eq_true, ite_false]
            cases h1 : one x Q.binder es with
            | error e => rfl
            | ok o1 =>
              dsimp only
              cases h2 : refOf x o1 with
              | error e => rfl
              | ok y1 =>
                dsimp only
                have hy1 : N y1 := one_N hes h1 y1 (refOf_eq h2)
                rw [decVar_agree hA hy1]
                cases h3 : decVar c2 x y1 with
                | error e => rfl
                | ok b =>
                  dsimp only
                  cases h4 : one x Q.term es with
                  | error e => rfl
                  | ok o2 =>
                    dsimp only
                    rw [IH x o2 (one_N hes h4)]

theorem mapM_ref_agree {β : Type} {F1 F2 : Id → Except CodecError β} (hF : ∀ y, N y → F1 y = F2 y)
    {es : List KeyEntry} (hes : EntN N es) {a t : Id} {os : List Metastrudel.Term} (h : seq a t es = .ok os) :
    os.mapM (fun o => Except.bind (refOf a o) F1) = os.mapM (fun o => Except.bind (refOf a o) F2) := by
  refine mapM_congr_ok os (fun o ho => ?_)
  cases hr : refOf a o with
  | error e => rfl
  | ok y => exact hF y (seq_N hes h o ho y (refOf_eq hr))

/-- `mapM` of a function that does not read the context. -/
theorem seq_ok_mem {es : List KeyEntry} {a t : Id} {os : List Metastrudel.Term} (h : seq a t es = .ok os) :
    ∀ o ∈ os, ∃ e ∈ es, e.object = o := seq_mem h

macro "stepE " h:ident " : " e:term : tactic =>
  `(tactic| (cases $h:ident : $e with
    | error e => rfl
    | ok _ => dsimp only))

mutual
theorem decGoal_agree (hA : DecAgree N c1 c2) : ∀ (f d : Nat) (p x : Id), N x →
    decGoal c1 f d p x = decGoal c2 f d p x
  | 0, d, p, x, hx => by simp only [decGoal, Ctx.outOfFuel, hA.same.2.2]
  | f + 1, 0, p, x, hx => by simp only [decGoal]
  | f + 1, d + 1, p, x, hx => by
    simp only [decGoal]
    rw [show c1.read p x goalTypes = c2.read p x goalTypes from hA.read p x _ hx]
    cases hr : c2.read p x goalTypes with
    | error e => simp only [bind, Except.bind]
    | ok r =>
      obtain ⟨t', es⟩ := r
      have hes := hA.objs p x _ t' es hx hr
      simp only [bind, Except.bind]
      have IHt := decTerm_agree hA f d
      have IHg : ∀ q y, N y → decGoal c1 f d q y = decGoal c2 f d q y := fun q y hy => decGoal_agree hA f d q y hy
      have IHc : ∀ q y tt, N y → decClauseNode c1 f d q y tt = decClauseNode c2 f d q y tt :=
        fun q y tt hy => decClauseNode_agree hA f d q y tt hy
      by_cases hm : (t' == Q.Match) = true
      · simp only [hm, ite_true]
        rw [decMatch_agree hA x hes]
      · by_cases hcall : (t' == Q.Call) = true
        · simp only [hm, hcall, Bool.false_eq_true, ite_false, ite_true]
          cases h1 : one x Q.pred es with
          | error e => rfl
          | ok o1 =>
            dsimp only
            cases h2 : refOf x o1 with
            | error e => rfl
            | ok pr =>
              dsimp only
              cases h3 : seq x Q.arg es with
              | error e => rfl
              | ok as =>
                dsimp only
                rw [decTerm_agree_mapM hA f d x IHt hes h3]
        · by_cases hor : (t' == Q.Or) = true
          · simp only [hm, hcall, hor, Bool.false_eq_true, ite_false, ite_true]
            cases h1 : one x Q.left es with
            | error e => rfl
            | ok o1 =>
              dsimp only
              cases h2 : refOf x o1 with
              | error e => rfl
              | ok l =>
                dsimp only
                cases h3 : one x Q.right es with
                | error e => rfl
                | ok o3 =>
                  dsimp only
                  cases h4 : refOf x o3 with
                  | error e => rfl
                  | ok r =>
                    dsimp only
                    have hl : N l := one_N hes h1 l (refOf_eq h2)
                    have hrr : N r := one_N hes h3 r (refOf_eq h4)
                    rw [show c1.read x l [Q.And] = c2.read x l [Q.And] from hA.read x l _ hl]
                    cases hrl : c2.read x l [Q.And] with
                    | error e => rfl
                    | ok rl =>
                      obtain ⟨tl, les⟩ := rl
                      have hlesN := hA.objs x l _ tl les hl hrl
                      dsimp only
                      rw [show c1.read x r [Q.And] = c2.read x r [Q.And] from hA.read x r _ hrr]
                      cases hrr' : c2.read x r [Q.And] with
                      | error e => rfl
                      | ok rr =>
                        obtain ⟨tr, res⟩ := rr
                        have hresN := hA.objs x r _ tr res hrr hrr'
                        dsimp only
                        cases h5 : seq l Q.body les with
                        | error e => rfl
                        | ok ls =>
                          dsimp only
                          have key := mapM_ref_agree (F1 := decGoal c1 f d l) (F2 := decGoal c2 f d l)
                            (fun y hy => IHg l y hy) hlesN h5
                          simp only [Except.bind] at key
                          rw [key]
                          cases h7 : seq r Q.body res with
                          | error e => rfl
                          | ok rs =>
                            have key2 := mapM_ref_agree (F1 := decGoal c1 f d r) (F2 := decGoal c2 f d r)
                              (fun y hy => IHg r y hy) hresN h7
                            simp only [Except.bind] at key2
                            dsimp only
                            rw [key2]
          · simp only [hm, hcall, hor, Bool.false_eq_true, ite_false]
            cases h1 : seq x Q.body es with
            | error e => rfl
            | ok bs =>
              dsimp only
              have key := mapM_ref_agree (F1 := decGoal c1 f d x) (F2 := decGoal c2 f d x)
                (fun y hy => IHg x y hy) hes h1
              simp only [Except.bind] at key
              rw [key]
              generalize hM : List.mapM (m := Except CodecError) _ bs = M
              cases M with
              | error e => rfl
              | ok body =>
                dsimp only
                by_cases hn : (t' == Q.Not) = true
                · simp only [hn, ite_true]
                · by_cases hp : (t' == Q.Pi) = true
                  · simp only [hn, hp, Bool.false_eq_true, ite_false, ite_true]
                    cases h3 : one x Q.binder es with
                    | error e => rfl
                    | ok o3 =>
                      dsimp only
                      cases h4 : refOf x o3 with
                      | error e => rfl
                      | ok b =>
                        dsimp only
                        rw [decVar_agree hA (one_N hes h3 b (refOf_eq h4))]
                  · by_cases hs : (t' == Q.Sigma) = true
                    · simp only [hn, hp, hs, Bool.false_eq_true, ite_false, ite_true]
                      cases h3 : one x Q.binder es with
                      | error e => rfl
                      | ok o3 =>
                        dsimp only
                        cases h4 : refOf x o3 with
                        | error e => rfl
                        | ok b =>
                        dsimp only
                        rw [decVar_agree hA (one_N hes h3 b (refOf_eq h4))]
                    · by_cases hh : (t' == Q.Hyp) = true
                      · simp only [hn, hp, hs, hh, Bool.false_eq_true, ite_false, ite_true]
                        cases h3 : seq x Q.assume es with
                        | error e => rfl
                        | ok as =>
                          dsimp only
                          have key3 := mapM_ref_agree (F1 := fun y => decClauseNode c1 f d x y Q.HypClause)
                            (F2 := fun y => decClauseNode c2 f d x y Q.HypClause)
                            (fun y hy => IHc x y Q.HypClause hy) hes h3
                          simp only [Except.bind] at key3
                          rw [key3]
                      · simp only [hn, hp, hs, hh, Bool.false_eq_true, ite_false]
                        cases h3 : one x Q.scope es with
                        | error e => rfl
                        | ok o3 =>
                          dsimp only
                          rw [decSlot_agree hA x false (one_N hes h3)]
theorem decClauseNode_agree (hA : DecAgree N c1 c2) : ∀ (f d : Nat) (p x t : Id), N x →
    decClauseNode c1 f d p x t = decClauseNode c2 f d p x t
  | 0, d, p, x, t, hx => by simp only [decClauseNode, Ctx.outOfFuel, hA.same.2.2]
  | f + 1, 0, p, x, t, hx => by simp only [decClauseNode]
  | f + 1, d + 1, p, x, t, hx => by
    simp only [decClauseNode]
    rw [show c1.read p x [t] = c2.read p x [t] from hA.read p x _ hx]
    cases hr : c2.read p x [t] with
    | error e => simp only [bind, Except.bind]
    | ok r =>
      obtain ⟨t', es⟩ := r
      have hes := hA.objs p x _ t' es hx hr
      simp only [bind, Except.bind]
      cases h1 : one x Q.head es with
      | error e => rfl
      | ok o1 =>
        dsimp only
        cases h2 : refOf x o1 with
        | error e => rfl
        | ok hd =>
          dsimp only
          have hhd : N hd := one_N hes h1 hd (refOf_eq h2)
          rw [show c1.read x hd [Q.Call] = c2.read x hd [Q.Call] from hA.read x hd _ hhd]
          cases hr2 : c2.read x hd [Q.Call] with
          | error e => rfl
          | ok r2 =>
            obtain ⟨t2, hes2⟩ := r2
            have hesN2 := hA.objs x hd _ t2 hes2 hhd hr2
            dsimp only
            cases h3 : one hd Q.pred hes2 with
            | error e => rfl
            | ok o3 =>
              dsimp only
              cases h4 : refOf hd o3 with
              | error e => rfl
              | ok pr =>
                dsimp only
                cases h5 : seq hd Q.arg hes2 with
                | error e => rfl
                | ok as =>
                  dsimp only
                  rw [decTerm_agree_mapM hA f d hd (decTerm_agree hA f d) hesN2 h5]
                  cases h6 : as.mapM (decTerm c2 f d hd) with
                  | error e => rfl
                  | ok args =>
                    dsimp only
                    cases h7 : seq x Q.body es with
                    | error e => rfl
                    | ok bs =>
                      dsimp only
                      have key := mapM_ref_agree (F1 := decGoal c1 f d x) (F2 := decGoal c2 f d x)
                        (fun y hy => decGoal_agree hA f d x y hy) hes h7
                      simp only [Except.bind] at key
                      rw [key]
end

end Dec
end DecodeAgree

/-! ### The commit rules over the cascade -/

section RetractRules
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h root : Id}

theorem cascadeF_congr (L : List Element) : ∀ (n : Nat) (R R' : List Id), (∀ x, x ∈ R ↔ x ∈ R') →
    ∀ y, y ∈ cascadeF L n R ↔ y ∈ cascadeF L n R'
  | 0, R, R', h, y => h y
  | n + 1, R, R', h, y => by
    have hs : cascadeStep L R = cascadeStep L R' := by
      unfold cascadeStep
      have : ∀ z, R.contains z = R'.contains z := fun z => by
        cases h1 : R.contains z <;> cases h2 : R'.contains z <;> simp_all [List.contains_iff_mem, h z]
      simp only [this]
    have hrec : ∀ (S : List Id), cascadeF L (n + 1) S = if (dedupIds (cascadeStep L S)).isEmpty then S else
        cascadeF L n (S ++ dedupIds (cascadeStep L S)) := fun S => rfl
    rw [hrec, hrec, hs]
    split
    · exact h y
    · exact cascadeF_congr L n _ _ (fun z => by simp only [List.mem_append, h z]) y

theorem cascade_congr (g : Graph) {R R' : List Id} (h : ∀ x, x ∈ R ↔ x ∈ R') (y : Id) :
    y ∈ cascade g R ↔ y ∈ cascade g R' := by
  unfold cascade
  simp only [CascadeL.mem_sortIds]
  refine cascadeF_congr _ _ _ _ (fun x => ?_) y
  simp only [mem_dedupIds, List.mem_filter, h x]

/-- The delta `retractProgram` returns retracts exactly `RS`. -/
theorem delta_R {d : Delta} (hr : retractProgram H h root (homed g h) = .ok d) :
    ∀ x, x ∈ (mkCand H g d t).R ↔ x ∈ RS g h root := by
  obtain ⟨-, hd⟩ := retractProgram_ok hr
  subst hd
  intro x
  rw [retract_R]
  simp only [List.mem_mergeSort, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro (rfl | ⟨hx, -⟩)
    · exact root_mem_retractSet
    · exact hx
  · intro hx
    by_cases hxr : x = root
    · exact Or.inl hxr
    · exact Or.inr ⟨hx, hxr⟩

/-- What a retraction may not touch beyond the nodes of a program: the facts about the Elements the
cascade removes that `WF g` does not give and that every graph reached by commits has. -/
structure RetractHyp (g : Graph) (h root : Id) : Prop where
  /-- No live Link has a cascaded Link as its object. -/
  shallow : ∀ l ∈ g.liveSet, ∀ y, l.object? = some (.ref y) → y ∈ CS g h root → y ∈ RS g h root
  /-- The retraction removes no reserved id. -/
  unreserved : ∀ x ∈ CS g h root, x.isReserved = false
  /-- The root, and every Link the cascade removes, is neither a Context nor a type. -/
  plain : ∀ x ∈ CS g h root, (x = root ∨ x ∉ RS g h root) →
    PS.isContext g.liveSet x = false ∧ PS.isType g.liveSet x = false
  /-- No Link the cascade removes is a `sub_of`, `key` or `card` Link. -/
  links : ∀ l ∈ g.liveSet, l.id ∈ CS g h root → l.type ≠ P.sub_of ∧ l.type ≠ P.key ∧ l.type ≠ P.card

section RetractRules2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h root : Id} {d : Delta}

theorem cand_C (hr : retractProgram H h root (homed g h) = .ok d) (x : Id) :
    x ∈ (mkCand H g d t).C ↔ x ∈ CS g h root := by
  have : (mkCand H g d t).C = cascade g (mkCand H g d t).R := rfl
  rw [this]
  exact cascade_congr g (delta_R hr) x

theorem cand_N (hr : retractProgram H h root (homed g h) = .ok d) : (mkCand H g d t).N = [] := by
  obtain ⟨-, hd⟩ := retractProgram_ok hr
  subst hd
  exact retract_N _ _

theorem cand_N' (hr : retractProgram H h root (homed g h) = .ok d) : Rules.N' (mkCand H g d t) = [] := by
  unfold Rules.N'
  rw [cand_N hr]; rfl

theorem cand_G : (mkCand H g d t).G = g.liveSet := rfl

variable (hr : retractProgram H h root (homed g h) = .ok d)
  (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none)

include hr hroot in
theorem rule_unknownId : Rules.UnknownId (mkCand H g d t) := by
  intro r hrR
  obtain ⟨e, he, hid, -⟩ := RS_live hroot r ((delta_R hr r).1 hrR)
  exact ⟨e, (List.mem_filter.1 he).1, (List.mem_filter.1 he).2, hid⟩

include hr in
theorem rule_prelude (HY : RetractHyp g h root) : Rules.Prelude_ (mkCand H g d t) := by
  refine ⟨fun x hx => HY.unreserved x ((cand_C hr x).1 hx), fun e he => ?_⟩
  rw [cand_N' hr] at he
  simp at he

theorem closeAt_closed {C : List Id} {t : Timestamp} {e : Element} (hl : e.live = true) (hc : C.contains e.id = true) :
    (closeAt C t e).live = false := by
  unfold closeAt
  have hb : (e.live && C.contains e.id) = true := by rw [hl, hc]; rfl
  rw [if_pos hb]
  simp [Element.live, Interval.isOpen]

theorem closeAt_keep {C : List Id} {t : Timestamp} {e : Element} (hc : ¬ (e.live = true ∧ C.contains e.id = true)) :
    closeAt C t e = e := by
  unfold closeAt
  rw [if_neg (by simpa using hc)]

theorem live_closeAt (C : List Id) (t : Timestamp) : ∀ (g : Graph),
    Graph.liveSet (g.map (closeAt C t)) = (Graph.liveSet g).filter (fun e => !C.contains e.id)
  | [] => rfl
  | e :: g => by
    have ih := live_closeAt C t g
    unfold Graph.liveSet at ih ⊢
    by_cases hc : e.live = true ∧ C.contains e.id = true
    · have hcl := closeAt_closed (t := t) hc.1 hc.2
      rw [List.map_cons, List.filter_cons, List.filter_cons, hcl, hc.1]
      simp only [Bool.false_eq_true, ite_false, ite_true, List.filter_cons, hc.2, Bool.not_true]
      exact ih
    · have hk := closeAt_keep (t := t) hc
      rw [List.map_cons, hk, List.filter_cons, List.filter_cons]
      by_cases hl : e.live = true
      · have hn : C.contains e.id = false := by
          cases h1 : C.contains e.id with
          | false => rfl
          | true => exact absurd ⟨hl, h1⟩ hc
        simp only [hl, ite_true, List.filter_cons, hn, Bool.not_false]
        rw [ih]
      · have hl' : e.live = false := by simpa using hl
        simp only [hl', Bool.false_eq_true, ite_false]
        exact ih

include hr hroot in
theorem rule_homeInUse (hHC : HomeClosed g h) (HY : RetractHyp g h root) : Rules.HomeInUse (mkCand H g d t) := by
  intro x hxC hctx y hy hyh hyne
  have hx := (cand_C hr x).1 hxC
  by_cases hxr : x ∈ RS g h root ∧ x ≠ root
  · obtain ⟨hxR, hne⟩ := hxr
    have hyl : y ∈ g.liveSet := hy
    obtain ⟨hyg, hylive⟩ := List.mem_filter.1 hyl
    obtain ⟨ex, hex, hexid, -, hexhome⟩ := RS_live hroot x hxR
    have hexH : ex ∈ homed g h := mem_homed_of (List.mem_filter.1 hex).1 (List.mem_filter.1 hex).2 hexhome
    by_cases hyh' : y.home = h
    · have hyH : y ∈ homed g h := mem_homed_of hyg hylive hyh'
      have := (retractSet_unpinned hroot x hxR hne y hyH hylive).1
      have hyR : y.id ∈ RS g h root := by
        apply Classical.byContradiction
        intro hn
        exact this ⟨Or.inl hyh, hn⟩
      exact (cand_C hr y.id).2 (RS_sub_CS hroot y.id hyR)
    · exact absurd (by rw [hyh, ← hexid]) ((hHC y hyg hylive hyh' ex hexH).1)
  · have hp := HY.plain x hx (by
      by_cases hxe : x = root
      · exact Or.inl hxe
      · exact Or.inr (fun hR => hxr ⟨hR, hxe⟩))
    rw [cand_G] at hctx
    rw [hp.1] at hctx
    cases hctx

include hr hroot in
theorem rule_typeInUse (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (HY : RetractHyp g h root) : Rules.TypeInUse (mkCand H g d t) := by
  intro x hxC htype y hy hcond
  have hx := (cand_C hr x).1 hxC
  by_cases hxr : x ∈ RS g h root ∧ x ≠ root
  · obtain ⟨hxR, hne⟩ := hxr
    have hyl : y ∈ g.liveSet := hy
    obtain ⟨hyg, hylive⟩ := List.mem_filter.1 hyl
    obtain ⟨ex, hex, hexid, -, hexhome⟩ := RS_live hroot x hxR
    have hexH : ex ∈ homed g h := mem_homed_of (List.mem_filter.1 hex).1 (List.mem_filter.1 hex).2 hexhome
    apply (cand_C hr y.id).2
    rcases hcond with hty | ⟨-, hobj⟩
    · by_cases hyh' : y.home = h
      · have hyH : y ∈ homed g h := mem_homed_of hyg hylive hyh'
        have := (retractSet_unpinned hroot x hxR hne y hyH hylive).1
        exact RS_sub_CS hroot y.id (Classical.byContradiction fun hn => this ⟨Or.inr hty, hn⟩)
      · exact absurd (by rw [hty, ← hexid]) ((hHC y hyg hylive hyh' ex hexH).2.1)
    · apply Classical.byContradiction
      intro hn
      cases hlk : y.link with
      | none => simp [Element.object?, hlk] at hobj
      | some pr =>
        obtain ⟨s', o⟩ := pr
        have hcl := cascade_closed g (RS g h root) y hyl hn s' o hlk
        exact no_link_names_RS hw hHC hRU hroot hyl hxR hobj (s := s') (by simp [Element.subject?, hlk])
          (fun hsR => hcl.1 (RS_sub_CS hroot s' hsR))
  · have hp := HY.plain x hx (by
      by_cases hxe : x = root
      · exact Or.inl hxe
      · exact Or.inr (fun hR => hxr ⟨hR, hxe⟩))
    rw [cand_G] at htype
    rw [hp.2] at htype
    cases htype

include hr in
theorem rule_keyMark (HY : RetractHyp g h root) : Rules.KeyMark (mkCand H g d t) := by
  refine ⟨fun e he => ?_, fun e he hc tt ht => ?_⟩
  · rw [cand_N' hr] at he; simp at he
  · have hl := HY.links e he ((cand_C hr e.id).1 hc)
    unfold Rules.markedType at ht
    have h1 : (e.type == P.key) = false := by simpa using hl.2.1
    have h2 : (e.type == P.card) = false := by simpa using hl.2.2
    simp [h1, h2] at ht

include hr hroot in
theorem rule_keyStable (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (HY : RetractHyp g h root) : Rules.KeyStable (mkCand H g d t) := by
  refine ⟨fun e he => ?_, fun e he hc _ s hs => ?_⟩
  · rw [cand_N' hr] at he; simp at he
  · apply (cand_C hr s).2
    apply Classical.byContradiction
    intro hn
    exact survive hw hHC hRU hroot HY.shallow e he s hs hn ((cand_C hr e.id).1 hc)

include hr in
theorem rule_changedSubOf (HY : RetractHyp g h root) : Rules.changedSubOf (mkCand H g d t) = [] := by
  unfold Rules.changedSubOf
  rw [List.append_eq_nil_iff]
  constructor
  · rw [cand_N' hr]; rfl
  · rw [List.filter_eq_nil_iff]
    intro e he
    have hl := HY.links e he
    by_cases hc : (mkCand H g d t).C.contains e.id = true
    · have := (hl ((cand_C hr e.id).1 (List.contains_iff_mem.1 hc))).1
      simp [this]
    · simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro _ hm
      exact hc hm

include hr in
theorem rule_memberType (HY : RetractHyp g h root) : Rules.MemberType (mkCand H g d t) := by
  intro s hs
  rw [rule_changedSubOf hr HY] at hs
  simp at hs

include hr in
theorem rule_contextType (HY : RetractHyp g h root) : Rules.ContextType (mkCand H g d t) := by
  intro s hs
  rw [rule_changedSubOf hr HY] at hs
  simp at hs

theorem filterMap_filter_keep {α β : Type} (keep : α → Bool) (f : α → Option β) :
    ∀ (l : List α), (∀ e ∈ l, keep e = false → f e = none) → (l.filter keep).filterMap f = l.filterMap f
  | [], _ => rfl
  | e :: l, h => by
    have ih := filterMap_filter_keep keep f l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases hk : keep e = true
    · simp only [List.filter_cons, hk, ite_true, List.filterMap_cons, ih]
    · have hk' : keep e = false := by simpa using hk
      simp only [List.filter_cons, hk', Bool.false_eq_true, ite_false, List.filterMap_cons, h e List.mem_cons_self hk', ih]

theorem cand_P (hr : retractProgram H h root (homed g h) = .ok d) :
    (mkCand H g d t).P = g.liveSet.filter (fun e => !(mkCand H g d t).C.contains e.id) := by
  have h1 : (mkCand H g d t).post = g.map (closeAt (mkCand H g d t).C t) ++ (mkCand H g d t).N := rfl
  unfold Cand.P
  rw [h1, cand_N hr, List.append_nil]
  exact live_closeAt _ _ g

include hr in
theorem rule_subCycle (hw : WF H g) (HY : RetractHyp g h root) : Rules.SubCycle (mkCand H g d t) := by
  have hP := cand_P (t := t) hr
  have hE : PS.subOfEdges (mkCand H g d t).P = PS.subOfEdges g.liveSet := by
    rw [hP]
    unfold PS.subOfEdges
    apply filterMap_filter_keep
    intro e he hk
    have hc : (mkCand H g d t).C.contains e.id = true := by simpa using hk
    have := (HY.links e he ((cand_C hr e.id).1 (List.contains_iff_mem.1 hc))).1
    simp [this]
  intro l hl
  have hl' : l ∈ Rules.subOfLinks g.liveSet := by
    unfold Rules.subOfLinks at hl ⊢
    rw [hP] at hl
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hl
    exact List.mem_filter.2 ⟨(List.mem_filter.1 h1).1, h2⟩
  unfold PS.descends
  rw [supers_eq hE]
  exact hw.2.2.2.1 l hl'

include hr hroot in
theorem rule_all (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (HY : RetractHyp g h root) : Rules.AllHold (mkCand H g d t) := by
  have hN := cand_N (t := t) hr
  have hN' := cand_N' (t := t) hr
  have v1 : ∀ {P : Element → Prop}, ∀ e ∈ (mkCand H g d t).N, P e := fun e he => by rw [hN] at he; simp at he
  have v2 : ∀ {P : Element → Prop}, ∀ e ∈ Rules.N' (mkCand H g d t), P e := fun e he => by rw [hN'] at he; simp at he
  refine ⟨rule_unknownId hr hroot, v1, v1, v2, v2, rule_prelude hr HY, v2, rule_subCycle hr hw HY, v2,
    rule_homeInUse hr hroot hHC HY, rule_memberType hr HY, rule_contextType hr HY, v2,
    rule_typeInUse hr hroot hw hHC hRU HY, rule_keyMark hr HY, v2, rule_keyStable hr hroot hw hHC hRU HY, v2, ?_, v2⟩
  intro x hx
  rw [hN'] at hx
  simp [dedupIds] at hx

include hr hroot in
/-- Committing the retraction of a program succeeds, and yields the closed graph. -/
theorem retract_commit_ok {clock : Timestamp} (hw : WF H g) (hHC : HomeClosed g h)
    (hRU : RootUnreferenced g h root) (HY : RetractHyp g h root) :
    ∃ r, commit H g d clock = .ok ((mkCand H g d (txTime g clock)).post, r) := by
  have hall : Rules.all (mkCand H g d (txTime g clock)) = [] :=
    (Rules.all_eq_nil_iff _).2 (rule_all hr hroot hw hHC hRU HY)
  unfold commit
  simp only [hall]
  have hCne : (mkCand H g d (txTime g clock)).C.isEmpty = false := by
    obtain ⟨-, rfl⟩ := retractProgram_ok hr
    have : root ∈ (mkCand H g (retractDelta root _) (txTime g clock)).C :=
      (cand_C hr root).2 (RS_sub_CS hroot root root_mem_retractSet)
    cases hc : (mkCand H g (retractDelta root _) (txTime g clock)).C with
    | nil => rw [hc] at this; simp at this
    | cons _ _ => rfl
  simp only [hCne, Bool.and_false, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl⟩

end RetractRules2

section RetractDecode
variable {H : Bytes → Bytes} {g : Graph} {h root : Id} {N : Id → Prop} {c1 c2 : Ctx}

/-- The home's elements that survive the cascade. -/
def keepCS (g : Graph) (h root : Id) (e : Element) : Bool := !(CS g h root).contains e.id

include H in
/-- A program of the home that the retraction does not touch is read alike from the home and from the
home without the cascaded Elements, at every fuel. -/
theorem decAgree_retract (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none)
    (HY : RetractHyp g h root) (r' : Id) :
    DecAgree (fun z => z ∉ CS g h root)
      ⟨H, h, (homed g h).filter (keepCS g h root), r'⟩ ⟨H, h, homed g h, r'⟩ := by
  have hsv := survive hw hHC hRU hroot HY.shallow
  refine ⟨⟨rfl, rfl, rfl⟩, fun p x ts hx => ?_, fun p x ts t es hx hr => ?_⟩
  · show readNode H h _ p x ts = readNode H h _ p x ts
    refine readNode_filter (keep := keepCS g h root) (fun e he hid => ?_) (fun y hy e he hes => ?_)
    · simpa [keepCS, hid] using hx
    · have hyN : y ∉ CS g h root := by
        rcases hy with rfl | ⟨l, hl, hls, rfl⟩
        · exact hx
        · exact hsv l (List.mem_filter.2 ⟨(mem_homed hl).1, (mem_homed hl).2.1⟩) x hls hx
      have := hsv e (List.mem_filter.2 ⟨(mem_homed he).1, (mem_homed he).2.1⟩) y hes hyN
      simpa [keepCS] using this
  · intro e' he' z hz
    obtain ⟨l, hl, hls, hlo⟩ := readNode_objs hr e' he'
    have hlg := mem_homed hl
    have hlL : l ∈ g.liveSet := List.mem_filter.2 ⟨hlg.1, hlg.2.1⟩
    have hobj : l.object? = some (.ref z) := by rw [hlo, hz]
    intro hzC
    have hzR := HY.shallow l hlL z hobj hzC
    exact no_link_names_RS hw hHC hRU hroot hlL hzR hobj hls
      (fun hxR => hx (RS_sub_CS hroot x hxR))

/-- `decodeWalk` at an explicit fuel. -/
def walkAt (H : Bytes → Bytes) (h root : Id) (g : List Element) (F : Nat) : Except CodecError (List Clause) := do
  let notProg : CodecError := ⟨.notAProgram, .id root, "not a q:Program of the home"⟩
  let some e := findEl g root | throw notProg
  unless e.type == Q.Program && e.home == h && e.link.isNone do throw notProg
  let c : Ctx := ⟨H, h, g, root⟩
  let (_, es) ← c.read root root [Q.Program]
  (← seq root Q.clause es).mapM fun o => do
    decClauseNode c F (maxDepth + 1) root (← refOf root o) Q.Clause

theorem decodeWalk_eq (H : Bytes → Bytes) (h root : Id) (g : List Element) :
    decodeWalk H h root g = walkAt H h root g (g.length + 1) := rfl

/-- The part of `walkAt` after the checks of the root. -/
def walkBody (c : Ctx) (F : Nat) : Except CodecError (List Clause) := do
  let (_, es) ← c.read c.root c.root [Q.Program]
  (← seq c.root Q.clause es).mapM fun o => do
    decClauseNode c F (maxDepth + 1) c.root (← refOf c.root o) Q.Clause

def notProgErr (root : Id) : CodecError := ⟨.notAProgram, .id root, "not a q:Program of the home"⟩

theorem walkAt_eq (H : Bytes → Bytes) (h root : Id) (g : List Element) (F : Nat) :
    walkAt H h root g F = (match findEl g root with
      | none => Except.error (notProgErr root)
      | some e => if (e.type == Q.Program && e.home == h && e.link.isNone) = true
          then walkBody ⟨H, h, g, root⟩ F else Except.error (notProgErr root)) := by
  unfold walkAt
  cases findEl g root with
  | none => rfl
  | some e =>
    by_cases hc : (e.type == Q.Program && e.home == h && e.link.isNone) = true
    · simp only [hc, ite_true]; rfl
    · simp only [hc, Bool.false_eq_true, ite_false]; rfl

theorem walkBody_agree (hA : DecAgree N c1 c2) (h1 : c1.root = c2.root) (hr : N c2.root) (F : Nat) :
    walkBody c1 F = walkBody c2 F := by
  unfold walkBody
  rw [h1, show c1.read c2.root c2.root [Q.Program] = c2.read c2.root c2.root [Q.Program] from hA.read _ _ _ hr]
  cases hrd : c2.read c2.root c2.root [Q.Program] with
  | error e => simp only [bind, Except.bind]
  | ok r =>
    obtain ⟨t', es⟩ := r
    have hes := hA.objs _ _ _ t' es hr hrd
    simp only [bind, Except.bind]
    cases h2 : seq c2.root Q.clause es with
    | error e => rfl
    | ok os =>
      try dsimp only
      have key := mapM_ref_agree (F1 := fun y => decClauseNode c1 F (maxDepth + 1) c2.root y Q.Clause)
        (F2 := fun y => decClauseNode c2 F (maxDepth + 1) c2.root y Q.Clause)
        (fun y hy => decClauseNode_agree hA F (maxDepth + 1) c2.root y Q.Clause hy) hes h2
      simp only [Except.bind] at key
      rw [key]

/-- The walk from a program outside the cascade reads the same from the home and from the home
without the cascaded Elements, at every fuel. -/
theorem walkAt_agree (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none)
    (HY : RetractHyp g h root) {r' : Id} (hr' : r' ∉ CS g h root) (F : Nat) :
    walkAt H h r' ((homed g h).filter (keepCS g h root)) F = walkAt H h r' (homed g h) F := by
  have hA := decAgree_retract (H := H) hw hHC hRU hroot HY r'
  have hfind : findEl ((homed g h).filter (keepCS g h root)) r' = findEl (homed g h) r' := by
    refine findEl_filter _ (fun e he hid => ?_)
    simpa [keepCS, hid] using hr'
  rw [walkAt_eq, walkAt_eq, hfind]
  cases findEl (homed g h) r' with
  | none => rfl
  | some e =>
    by_cases hc : (e.type == Q.Program && e.home == h && e.link.isNone) = true
    · simp only [hc, ite_true]
      exact walkBody_agree hA rfl hr' F
    · simp only [hc, Bool.false_eq_true, ite_false]

theorem filterMapM_congr_ok {α β : Type} {f f' : α → Except CodecError (Option β)} :
    ∀ (l : List α), (∀ a ∈ l, f a = f' a) → l.filterMapM f = l.filterMapM f'
  | [], _ => by simp only [List.filterMapM_nil]
  | a :: l, h => by
    simp only [List.filterMapM_cons]
    rw [h a List.mem_cons_self, filterMapM_congr_ok l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem readLocal_agree (H : Bytes → Bytes) (h : Id) (G G' : List Element) (x : Id)
    (hfind : findEl G' x = findEl G x) (hread : ∀ ts, readNode H h G' x x ts = readNode H h G x x ts) :
    readLocal H h G' x = readLocal H h G x := by
  unfold readLocal
  rw [hfind]
  cases findEl G x with
  | none => rfl
  | some e =>
    by_cases hc : (e.home == h && e.link.isNone && (e.type == Q.Pred || e.type == Q.Sym)) = true
    · simp only [hc, ite_true]
      rw [hread]
    · simp only [hc, Bool.false_eq_true, ite_false]

theorem checkDecoded_agree (H : Bytes → Bytes) (h r : Id) (G G' : List Element) (q : Program)
    (hfind : ∀ z ∈ q.refs, findEl G' z = findEl G z)
    (hread : ∀ z ∈ q.refs, ∀ ts, readNode H h G' z z ts = readNode H h G z z ts) :
    checkDecoded H h r G' q = checkDecoded H h r G q := by
  have hl : localsOf H h G' q = localsOf H h G q := by
    unfold localsOf
    refine filterMapM_congr_ok _ (fun z hz => ?_)
    exact readLocal_agree H h G G' z (hfind z ((List.mem_eraseDups.1 hz))) (hread z (List.mem_eraseDups.1 hz))
  unfold checkDecoded
  rw [hl]

/-- A program of the home that the retraction does not touch decodes alike from the home and from the
home without the cascaded Elements, given that its walk fits the shorter list and that every id its
decoded program refers to survives. -/
theorem decode_retract_agree (hw : WF H g) (hHC : HomeClosed g h) (hRU : RootUnreferenced g h root)
    (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none)
    (HY : RetractHyp g h root) {r' : Id} (hr' : r' ∉ CS g h root)
    (hfit : walkAt H h r' (homed g h) (((homed g h).filter (keepCS g h root)).length + 1) =
      walkAt H h r' (homed g h) ((homed g h).length + 1))
    (hrefs : ∀ cs, walkAt H h r' (homed g h) ((homed g h).length + 1) = .ok cs →
      ∀ z ∈ (Program.mk cs).refs, z ∉ CS g h root) :
    decode H h r' ((homed g h).filter (keepCS g h root)) = decode H h r' (homed g h) := by
  have hA := decAgree_retract (H := H) hw hHC hRU hroot HY r'
  have hfind : ∀ z, z ∉ CS g h root → findEl ((homed g h).filter (keepCS g h root)) z = findEl (homed g h) z := by
    intro z hz
    refine findEl_filter _ (fun e he hid => ?_)
    simpa [keepCS, hid] using hz
  unfold decode decodeAll
  rw [decodeWalk_eq, decodeWalk_eq, walkAt_agree hw hHC hRU hroot HY hr', hfit]
  cases hwk : walkAt H h r' (homed g h) ((homed g h).length + 1) with
  | error e => rfl
  | ok cs =>
    simp only [bind, Except.bind]
    rw [checkDecoded_agree H h r' (homed g h) _ ⟨cs⟩ (fun z hz => hfind z (hrefs cs hwk z hz))
      (fun z hz ts => hA.read z z ts (hrefs cs hwk z hz))]

theorem homed_eq_liveSet (g : Graph) (h : Id) : homed g h = g.liveSet.filter (fun e => e.home == h) := by
  unfold homed Graph.liveSet
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  exact Bool.and_comm _ _

include H in
theorem homed_post {d : Delta} {t : Timestamp} (hr : retractProgram H h root (homed g h) = .ok d) :
    homed (mkCand H g d t).post h = (homed g h).filter (keepCS g h root) := by
  have h1 : (mkCand H g d t).post = g.map (closeAt (mkCand H g d t).C t) ++ (mkCand H g d t).N := rfl
  rw [h1, cand_N hr, List.append_nil, homed_eq_liveSet, homed_eq_liveSet, live_closeAt, List.filter_filter,
    List.filter_filter]
  apply List.filter_congr
  intro e _
  have hc : (mkCand H g d t).C.contains e.id = (CS g h root).contains e.id := by
    apply Bool.eq_iff_iff.2
    simp only [List.contains_iff_mem]
    exact cand_C hr e.id
  simp only [keepCS, hc, Bool.and_comm]

theorem prog_not_CS (hw : WF H g) (hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none)
    {r' : Id} (hne : r' ≠ root) (hlive : isLiveProgram g h r')
    (hlinkless : ∀ e ∈ g.liveSet, e.type = Q.Program → e.link = none) : r' ∉ CS g h root := by
  obtain ⟨e, heg, hel, hid, hhome, hty⟩ := hlive
  have heL : e ∈ g.liveSet := List.mem_filter.2 ⟨heg, hel⟩
  have hl := hlinkless e heL hty
  have heH : e ∈ homed g h := mem_homed_of heg hel hhome
  have hot : r' ∈ othersOf h root (homed g h) := by
    unfold othersOf
    refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨heH, ?_⟩, hid⟩
    simp [hel, hty, hhome, hl, hid, hne]
  have hnR := other_not_retracted hne hot
  intro hC
  rcases CS_cases hroot r' hC with h1 | ⟨l, hlL, hlid, s', o', hlk, -⟩
  · exact hnR h1
  · have := live_unique hw hlL heL (by rw [hlid, hid])
    rw [← this] at hl
    rw [hl] at hlk
    cases hlk

-- @tg: implements:: [[openspec:query-codec#Retracting a stored query]]
-- @tg: verifies:: [[openspec:query-codec#Retracting a stored query]] {level: proof}
/-- `retractProgram_commits`: the retraction of a stored program commits, and every other live program of
its home decodes as before. Beyond the hypotheses of the statement it assumes `RetractHyp`, that a
`q:Program` Element is an Atom, that the walk of each other program fits the list that remains
(`hfit`: more fuel does not change it), and that the ids its decoded program refers to survive
(`hrefs`). -/
theorem retractProgram_commits {clock : Timestamp} {d : Delta} (hw : WF H g) (hHC : HomeClosed g h)
    (hRU : RootUnreferenced g h root) (hlive : isLiveProgram g h root)
    (hr : retractProgram H h root (homed g h) = .ok d) (HY : RetractHyp g h root)
    (hlinkless : ∀ e ∈ g.liveSet, e.type = Q.Program → e.link = none)
    (hfit : ∀ r', r' ≠ root → isLiveProgram g h r' →
      walkAt H h r' (homed g h) (((homed g h).filter (keepCS g h root)).length + 1) =
        walkAt H h r' (homed g h) ((homed g h).length + 1))
    (hrefs : ∀ r', r' ≠ root → isLiveProgram g h r' → ∀ cs,
      walkAt H h r' (homed g h) ((homed g h).length + 1) = .ok cs → ∀ z ∈ (Program.mk cs).refs, z ∉ CS g h root) :
    ∃ g' r, commit H g d clock = .ok (g', r) ∧
      ∀ r', r' ≠ root → isLiveProgram g h r' → decode H h r' (homed g' h) = decode H h r' (homed g h) := by
  obtain ⟨⟨e, he, -, -, -, hel⟩, -⟩ := retractProgram_ok hr
  have hroot : ∃ e, findEl (homed g h) root = some e ∧ e.link = none := ⟨e, he, hel⟩
  obtain ⟨r, hc⟩ := retract_commit_ok hr hroot (clock := clock) hw hHC hRU HY
  refine ⟨_, r, hc, fun r' hne hl => ?_⟩
  rw [homed_post (H := H) (t := txTime g clock) hr]
  exact decode_retract_agree hw hHC hRU hroot HY (prog_not_CS hw hroot hne hl hlinkless)
    (hfit r' hne hl) (hrefs r' hne hl)

end RetractDecode
end RetractRules
end Metastrudel.Query
