import Metastrudel.Eval
import Metastrudel.FastCheck
import Metastrudel.Blake3

/-!
# Views of reachable graphs are well-formed

Scope terms read `PS.isContext` and the Membership links of a view
(`memberB_nonctx` takes `ViewOk`). `WF` alone does not give `ViewOk`: a graph
whose client link makes `sub_of` a subtype of `Membership` turns the prelude
link `Signature sub_of Context` into a Membership link with a non-Context
subject, and `WF` accepts it (`view_wf_needs_reachability`). The commit rule
`Rules.prelude` refuses such a link, so `view_wf` is stated for the graphs a
store reaches through commits.
-/
namespace Metastrudel.Eval
open Metastrudel Metastrudel.Typing

/-- The graph `WF` accepts but `ViewOk` does not. -/
def notAView : Graph := prelude ++ [preludeSubOf 70000 P.sub_of P.Membership]

theorem view_wf_needs_reachability : WF blake3 notAView ∧ ¬ ViewOk notAView.liveSet := by
  refine ⟨(WF.check_iff _ _).1 (by decide +kernel), fun h => ?_⟩
  have hm : preludeSubOf 64 P.Signature P.Context ∈ notAView.liveSet := by decide +kernel
  have h1 : PS.isMembershipType notAView.liveSet (preludeSubOf 64 P.Signature P.Context).type = true := by
    decide +kernel
  have h2 := h.member _ hm h1 P.Signature (.ref P.Context) rfl
  have h3 : PS.isContext notAView.liveSet P.Signature = false := by decide +kernel
  rw [h3] at h2; cases h2

/-! ## The invariant a commit keeps

Four facts about a live set: every home is a Context, every Membership Link
starts at a Context, every live element's type is a type, and no `sub_of` link
starts at one of the prelude link types whose shape `shapeOk` checks before the
Membership case (`E15`). The last one keeps those types out of the Membership
family, so `Rules.metaShape` checks every new Membership Link's subject. -/

/-- The prelude link types `shapeOk` dispatches on before its Membership case. -/
def E15 : List Id := [P.sub_of, P.refines, P.key, P.conforms_to, P.extends_, P.domain, P.range, P.card,
  P.succeeds, P.min_value, P.max_value, P.one_of, P.length, P.pattern, P.external]

structure Inv (S : List Element) : Prop where
  home : ∀ e ∈ S, PS.isContext S e.home = true
  member : ∀ l ∈ S, PS.isMembershipType S l.type = true → ∀ x o, l.link = some (x, o) → PS.isContext S x = true
  typ : ∀ e ∈ S, PS.isType S e.type = true
  noE : ∀ e ∈ S, e.type = P.sub_of → ∀ s o, e.link = some (s, o) → s ∉ E15

def invB (S : List Element) : Bool := S.all fun e =>
  PS.isContext S e.home && PS.isType S e.type &&
  (match e.link with
   | some (x, _) => (!PS.isMembershipType S e.type || PS.isContext S x) && (e.type != P.sub_of || !E15.contains x)
   | none => true)

theorem inv_of_invB {S : List Element} (h : invB S = true) : Inv S := by
  unfold invB at h
  rw [List.all_eq_true] at h
  refine ⟨fun e he => ?_, fun l hl hm x o hlk => ?_, fun e he => ?_, fun e he ht s o hlk => ?_⟩
  · have := h e he; simp only [Bool.and_eq_true] at this; exact this.1.1
  · have := h l hl; rw [hlk] at this; simp only [Bool.and_eq_true, hm] at this
    simpa using this.2.1
  · have := h e he; simp only [Bool.and_eq_true] at this; exact this.1.2
  · have := h e he; rw [hlk] at this; simp only [Bool.and_eq_true, ht] at this
    simpa using this.2.2

theorem base_invB : invB (Graph.liveSet base) = true := by decide +kernel

theorem E15_reserved : ∀ s ∈ E15, s.isReserved = true := by decide

theorem membership_notin_E15 : P.Membership ∉ E15 := by decide

/-! ### Reachability along `sub_of` -/

theorem descends_iff (S : List Element) (x y : Id) :
    PS.descends S x y = true ↔ Reach (PS.subOfEdges S) x y := by
  unfold PS.descends PS.supers
  rw [List.contains_iff_mem]
  exact mem_reachFrom_iff _ _ _ _ (by unfold PS.subOfEdges; exact Nat.succ_le_succ (List.length_filterMap_le _ _))

theorem reach_first {es : List (Id × Id)} {s x : Id} (h : Reach es s x) : x = s ∨ ∃ b, (s, b) ∈ es := by
  induction h with
  | refl => exact .inl rfl
  | @step a b _ he ih =>
    rcases ih with rfl | h
    · exact .inr ⟨_, he⟩
    · exact .inr h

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

/-- With no `sub_of` link from an `E15` type, no `E15` type is a Membership type. -/
theorem E15_not_member {S : List Element} (hI : ∀ e ∈ S, e.type = P.sub_of → ∀ s o, e.link = some (s, o) → s ∉ E15)
    {t : Id} (ht : t ∈ E15) : PS.isMembershipType S t = false := by
  cases h : PS.isMembershipType S t
  · rfl
  · exfalso
    unfold PS.isMembershipType at h
    rcases reach_first ((descends_iff S t P.Membership).1 h) with h1 | ⟨b, hb⟩
    · exact membership_notin_E15 (h1 ▸ ht)
    · obtain ⟨e, he, het, hl⟩ := mem_subOfEdges.1 hb
      exact hI e he het t _ hl ht

/-! ### Finding an id that survives -/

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

theorem isType_mem {S : List Element} {x : Id} (h : PS.isType S x = true) : ∃ te ∈ S, te.id = x := by
  unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn PS.typeOf at h
  cases hf : PS.find S x with
  | none => simp [hf] at h
  | some te => exact ⟨te, List.mem_of_find?_eq_some hf, PS.find_id hf⟩

section Step
variable {c : Cand}

theorem mem_P (hs : c.Shaped) {e : Element} : e ∈ c.P ↔ (e ∈ c.G ∧ e.id ∉ c.C) ∨ (e ∈ c.N ∧ e.live = true) := by
  rw [shaped_P hs, List.mem_append, List.mem_filter, List.mem_filter]
  simp

theorem keep_find (hs : c.Shaped) {x : Id} (hx : x ∉ c.C) {e : Element} (h : PS.find c.G x = some e) :
    PS.find c.P x = some e := by
  rw [shaped_P hs]
  unfold PS.find at *
  rw [List.find?_append, find_filter_keep _ _ hx, h]
  rfl

theorem typeOf_keep (hs : c.Shaped) {x : Id} (hx : x ∉ c.C) (h : (PS.typeOf c.G x).isSome = true) :
    PS.typeOf c.P x = PS.typeOf c.G x := by
  unfold PS.typeOf at *
  cases hf : PS.find c.G x with
  | none => simp [hf] at h
  | some e => rw [keep_find hs hx hf]

/-- A `sub_of` edge present on one side of the delta only comes from a changed `sub_of` link. -/
theorem flip_changed (hs : c.Shaped) (hN : ∀ e ∈ c.N, e ∈ Rules.N' c) {T r : Id}
    (h : PS.descends c.G T r ≠ PS.descends c.P T r) :
    ∃ s ∈ Rules.changedSubOf c, PS.descends c.G T (Rules.linkEnds s).1 = true ∧
      PS.descends c.P T (Rules.linkEnds s).1 = true := by
  cases hG : PS.descends c.G T r <;> cases hP : PS.descends c.P T r <;> rw [hG, hP] at h <;>
    simp only [ne_eq, not_true_eq_false] at h
  · -- only after
    rcases reach_split (Y := PS.subOfEdges c.G) ((descends_iff _ _ _).1 hP) with hy | ⟨a, b, h1, h2, h3, h4⟩
    · rw [← descends_iff, hG] at hy; cases hy
    · obtain ⟨e, he, het, hl⟩ := mem_subOfEdges.1 h1
      rcases (mem_P hs).1 he with ⟨heG, -⟩ | ⟨heN, -⟩
      · exact absurd (mem_subOfEdges.2 ⟨e, heG, het, hl⟩) h2
      · refine ⟨e, ?_, ?_, ?_⟩
        · unfold Rules.changedSubOf
          exact List.mem_append_left _ (List.mem_filter.2 ⟨hN e heN, by simp [het]⟩)
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h4
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h3
  · -- only before
    rcases reach_split (Y := PS.subOfEdges c.P) ((descends_iff _ _ _).1 hG) with hy | ⟨a, b, h1, h2, h3, h4⟩
    · rw [← descends_iff, hP] at hy; cases hy
    · obtain ⟨e, he, het, hl⟩ := mem_subOfEdges.1 h1
      by_cases hc : e.id ∈ c.C
      · refine ⟨e, ?_, ?_, ?_⟩
        · unfold Rules.changedSubOf
          exact List.mem_append_right _ (List.mem_filter.2 ⟨he, by simp [het, hc]⟩)
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h3
        · simp only [Rules.linkEnds, hl]; exact (descends_iff _ _ _).2 h4
      · exact absurd (mem_subOfEdges.2 ⟨e, (mem_P hs).2 (.inl ⟨he, hc⟩), het, hl⟩) h2

/-- A frozen family: a live type with an instance keeps its descent from `root`. -/
theorem frozen_keep (hs : c.Shaped) (hN : ∀ e ∈ c.N, e ∈ Rules.N' c) {root T : Id} {inst : Id → Bool}
    (hF : ∀ s ∈ Rules.changedSubOf c, Rules.frozenBlockers c root inst s = [])
    (hT : T ∈ c.G.map (·.id)) (hi : inst T = true) :
    PS.descends c.G T root = PS.descends c.P T root := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨s, hs', h1, h2⟩ := flip_changed hs hN hne
  have h := hF s hs'
  unfold Rules.frozenBlockers at h
  rw [List.filter_eq_nil_iff] at h
  have := h T ((mem_dedupIds _ _).2 hT)
  simp [h1, h2, hne, hi] at this

theorem ctx_keep (hs : c.Shaped) (hN : ∀ e ∈ c.N, e ∈ Rules.N' c) (hCT : Rules.ContextType c)
    (htyp : ∀ e ∈ c.G, PS.isType c.G e.type = true)
    {x : Id} (hx : x ∉ c.C) (h : PS.isContext c.G x = true) : PS.isContext c.P x = true := by
  unfold PS.isContext PS.typeOf at *
  cases hf : PS.find c.G x with
  | none => simp [hf] at h
  | some e =>
    have heG : e ∈ c.G := List.mem_of_find?_eq_some hf
    have hfP := keep_find hs hx hf
    simp only [hf, Option.map_some] at h
    simp only [hfP, Option.map_some]
    obtain ⟨te, hte, hid⟩ := isType_mem (htyp e heG)
    have heP : e ∈ c.P := List.mem_of_find?_eq_some hfP
    rw [← frozen_keep (inst := fun T => c.P.any (·.type == T)) hs hN hCT
      (List.mem_map.2 ⟨te, hte, hid⟩) (List.any_eq_true.2 ⟨e, heP, by simp⟩)]
    exact h

end Step

/-! ### The cascade reaches its closure -/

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

theorem cascade_subject_closed (g : Graph) (R : List Id) :
    ∀ l ∈ g.liveSet, l.id ∉ cascade g R → ∀ s o, l.link = some (s, o) → s ∉ cascade g R := by
  intro l hl hid s o hlk hs
  unfold cascade at hid hs
  rw [mem_sortIds] at hid hs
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
  simp at this
  exact (this hid).1 hs

/-! ### One commit keeps the invariant -/

theorem inv_step {c : Cand} (hs : c.Shaped) (hk : Rules.all c = [])
    (hcas : ∀ l ∈ c.G, l.id ∉ c.C → ∀ s o, l.link = some (s, o) → s ∉ c.C)
    (hI : Inv c.G) : Inv c.P := by
  obtain ⟨-, hMal, hDang, -, hLay, hPre, hMS, -, hHome, hHIU, hMT, hCT, -, hTIU, -⟩ :=
    (Rules.all_eq_nil_iff c).1 hk
  have hN : ∀ e ∈ c.N, e ∈ Rules.N' c := by
    intro e he
    have hm := (Rules.malformed.check_iff c).2 hMal
    unfold Rules.malformed.check Rules.malformed at hm
    rw [violIf_isEmpty] at hm
    have hm' : Rules.malformedEl c.P e = false := by simpa using hm e he
    unfold Rules.N'
    refine List.mem_filter.2 ⟨he, ?_⟩
    simp [hm', hDang e he hm']
  have hnoE : ∀ e ∈ c.P, e.type = P.sub_of → ∀ s o, e.link = some (s, o) → s ∉ E15 := by
    intro e he ht s o hl hsE
    rcases (mem_P hs).1 he with ⟨heG, -⟩ | ⟨heN, -⟩
    · exact hI.noE e heG ht s o hl hsE
    · have := (hPre.2 e (hN e heN)).2 s o hl
      rw [E15_reserved s hsE] at this; cases this
  -- a type that is live before and not retracted
  have hTkeep : ∀ e ∈ c.G, e.id ∉ c.C → e.type ∉ c.C := by
    intro e heG hc hT
    exact hc (hTIU e.type hT (hI.typ e heG) e heG (.inl rfl))
  refine ⟨fun e he => ?_, fun l hl hm x o hlk => ?_, fun e he => ?_, hnoE⟩
  · rcases (mem_P hs).1 he with ⟨heG, hc⟩ | ⟨heN, -⟩
    · have h := hI.home e heG
      have hx : e.home ∉ c.C := by
        intro hx
        by_cases hid : e.id = e.home
        · exact hc (hid ▸ hx)
        · exact hc (hHIU e.home hx h e heG rfl hid)
      exact ctx_keep hs hN hCT hI.typ hx h
    · have := hHome e (hN e heN)
      unfold homeOk at this; simp only [Bool.and_eq_true] at this; exact this.1
  · rcases (mem_P hs).1 hl with ⟨hlG, hc⟩ | ⟨hlN, -⟩
    · obtain ⟨te, hte, hid⟩ := isType_mem (hI.typ l hlG)
      have hmG : PS.isMembershipType c.G l.type = true := by
        unfold PS.isMembershipType at hm ⊢
        rw [frozen_keep (inst := fun T => c.P.any fun l => l.isLink && l.type == T) hs hN hMT
          (List.mem_map.2 ⟨te, hte, hid⟩) (List.any_eq_true.2 ⟨l, hl, by simp [Element.isLink, hlk]⟩)]
        exact hm
      exact ctx_keep hs hN hCT hI.typ (hcas l hlG hc x o hlk) (hI.member l hlG hmG x o hlk)
    · have hsh := hMS l (hN l hlN) (by simp [needsShape, Element.isLink, hlk, hm])
      have hne : ∀ t ∈ E15, l.type ≠ t := by
        intro t ht heq; rw [heq, E15_not_member hnoE ht] at hm; cases hm
      have n1 := hne _ (by decide : P.sub_of ∈ E15)
      have n2 := hne _ (by decide : P.refines ∈ E15)
      have n3 := hne _ (by decide : P.key ∈ E15)
      have n4 := hne _ (by decide : P.conforms_to ∈ E15)
      have n5 := hne _ (by decide : P.extends_ ∈ E15)
      have n6 := hne _ (by decide : P.domain ∈ E15)
      have n7 := hne _ (by decide : P.range ∈ E15)
      have n8 := hne _ (by decide : P.card ∈ E15)
      have n9 := hne _ (by decide : P.succeeds ∈ E15)
      have n10 := hne _ (by decide : P.min_value ∈ E15)
      have n11 := hne _ (by decide : P.max_value ∈ E15)
      have n12 := hne _ (by decide : P.one_of ∈ E15)
      have n13 := hne _ (by decide : P.length ∈ E15)
      have n14 := hne _ (by decide : P.pattern ∈ E15)
      have n15 := hne _ (by decide : P.external ∈ E15)
      unfold shapeOk at hsh
      rw [hlk] at hsh
      simp [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, hm] at hsh
      exact hsh.1
  · rcases (mem_P hs).1 he with ⟨heG, hc⟩ | ⟨heN, -⟩
    · have h := hI.typ e heG
      have hT := hTkeep e heG hc
      have hsome : (PS.typeOf c.G e.type).isSome = true := by
        unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn at h
        cases hf : PS.typeOf c.G e.type <;> simp_all
      unfold PS.isType PS.isAtomType PS.isLinkType PS.typeIs PS.typeIn at h ⊢
      rw [typeOf_keep hs hT hsome]; exact h
    · have := (layer_check_iff _ _).1 (hLay e (hN e heN))
      obtain ⟨_, _, hk, _⟩ := this
      unfold PS.isType
      split at hk <;> simp [hk]

-- @tg: verifies:: [[openspec:query#Scope terms]] {level: proof}
theorem view_wf {H : Bytes → Bytes} {s : Graph × Option String} :
    RunReachable H s → ViewOk s.1.liveSet := by
  suffices ∀ s, RunReachable H s → Inv s.1.liveSet by
    intro h; have := this s h; exact ⟨this.home, this.member⟩
  intro s hs
  induction hs with
  | init => exact inv_of_invB base_invB
  | step _ hst ih =>
    have key : ∀ {g g' : Graph} {d : Delta} {clock : Timestamp},
        Rules.all (mkCand H g d (txTime g clock)) = [] →
        g'.liveSet = (mkCand H g d (txTime g clock)).P → Inv g.liveSet → Inv g'.liveSet := by
      intro g g' d clock hk hlive hI
      rw [hlive]
      exact inv_step (mkCand_shaped _ _ _ _) hk
        (fun l hl hid s o hlk => cascade_subject_closed g _ l hl hid s o hlk) hI
    cases hst with
    | fast hc =>
      obtain ⟨hk, -, -, hlive⟩ := commitChecked_ok hc
      exact key hk hlive ih
    | other hc _ =>
      obtain ⟨hk, -, -, hlive⟩ := commitChecked_ok hc
      exact key hk hlive ih

end Metastrudel.Eval
