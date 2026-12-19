import Metastrudel.Codec
import Metastrudel.Laws
import Metastrudel.CodecClosure

/-!
# Encoded programs commit (task 3.6), stage 1: the candidate

`commit H g (asserts ns) t` judges the candidate `mkCand`. A delta of asserts has no retract,
so the cascade is empty, nothing is closed, and the post-delta graph is `g` and the
asserted Elements `N`. See the plan in `openspec/changes/add-query-codec/design.md`.
-/

namespace Metastrudel.Query
open Metastrudel

theorem mem_dedupAdj' {α : Type} [DecidableEq α] : ∀ (l : List α) (x : α), x ∈ dedupAdj l ↔ x ∈ l
  | [], x => by simp [dedupAdj]
  | [a], x => by simp [dedupAdj]
  | a :: b :: rest, x => by
    unfold dedupAdj
    by_cases h : a = b
    · subst h
      simp only [ite_true, mem_dedupAdj' (a :: rest), List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with h | h | h <;> simp [h]
    · simp only [h, ite_false, List.mem_cons]
      rw [mem_dedupAdj' (b :: rest)]
      simp only [List.mem_cons]

theorem mem_normalize {d : Delta} {x : Op} : x ∈ d.normalize ↔ x ∈ d := by
  unfold Delta.normalize
  rw [mem_dedupAdj', List.mem_mergeSort]

theorem cascade_nil (g : Graph) : cascade g [] = [] := by
  have h : ∀ (L : List Element) (n : Nat), cascadeF L n [] = [] := by
    intro L n
    cases n with
    | zero => rfl
    | succ n =>
      have : dedupIds (cascadeStep L []) = [] := by
        have : cascadeStep L [] = [] := by
          simp only [cascadeStep, List.contains_nil, Bool.not_false, Bool.true_and]
          rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro a _
          cases a.link with
          | none => simp
          | some p => obtain ⟨s, o⟩ := p; cases o <;> simp
        rw [this]; rfl
      simp [cascadeF, this]
  simp only [cascade, List.filter_nil]
  show sortIds (cascadeF _ _ []) = []
  rw [h]; rfl

theorem closeAt_nil (t : Timestamp) (e : Element) : closeAt [] t e = e := by
  simp [closeAt]

theorem mkCand_asserts (H : Bytes → Bytes) (g : Graph) (ns : List NewElement) (t : Timestamp) :
    (mkCand H g (asserts ns) t).R = [] ∧ (mkCand H g (asserts ns) t).C = [] ∧
    (mkCand H g (asserts ns) t).post = g ++ (mkCand H g (asserts ns) t).N := by
  have hR : ((asserts ns).normalize.filterMap fun | .retract i => some i | .assert _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 (mem_normalize.1 hx)
    rfl
  have hR' : (mkCand H g (asserts ns) t).R = [] := by simp only [mkCand]; exact hR
  have hC : (mkCand H g (asserts ns) t).C = [] := by
    have : (mkCand H g (asserts ns) t).C = cascade g (mkCand H g (asserts ns) t).R := rfl
    rw [this, hR', cascade_nil]
  refine ⟨hR', hC, ?_⟩
  have : (mkCand H g (asserts ns) t).post = g.map (closeAt (mkCand H g (asserts ns) t).C t) ++
      (mkCand H g (asserts ns) t).N := rfl
  rw [this, hC]
  have hid : closeAt [] t = id := funext (closeAt_nil t)
  rw [hid, List.map_id]

/-! ## Stage 2: the types an encoding uses are shipped -/

/-- A property of the objects of the key links of shipped types that `base` satisfies is
satisfied by every key mark of a shipped type. -/
theorem marks_of_check (Q : Id → Bool)
    (hc : (base.all fun e =>
      !(e.type == P.key) ||
      !(match e.link with | some (s, _) => qVocabIds.contains s | none => false) ||
      (match e.link with | some (_, .ref l) => Q l | _ => true)) = true)
    {t m : Id} (ht : t ∈ qVocabIds) (hm : m ∈ PS.marks base t) : Q m = true := by
  unfold PS.marks at hm
  obtain ⟨e, he, hem⟩ := List.mem_filterMap.1 hm
  have hc := List.all_eq_true.1 hc e he
  by_cases hk : e.type == P.key
  · simp only [hk, Bool.not_true, Bool.false_or, ite_true] at hem
    cases hl : e.link with
    | none => rw [hl] at hem; simp at hem
    | some p =>
      obtain ⟨s, o⟩ := p
      rw [hl] at hem hc
      cases o with
      | val v => simp at hem
      | ref l =>
        simp only [Option.some.injEq] at hem
        split at hem
        · rename_i hs
          simp only [beq_iff_eq] at hs; subst hs
          cases hem
          simp only [hk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true',
            List.contains_iff_mem] at hc
          rcases hc with hc | hc
          · exact absurd ht (by simpa using hc)
          · exact hc
        · simp at hem
  · simp [hk] at hem

set_option maxRecDepth 100000 in
theorem marks_shipped_check : (base.all fun e =>
    !(e.type == P.key) ||
    !(match e.link with | some (s, _) => qVocabIds.contains s | none => false) ||
    (match e.link with | some (_, .ref l) => qVocabIds.contains l | _ => true)) = true := by
  decide +kernel

/-- A key mark of a shipped `q:` type is a shipped type. -/
theorem marks_shipped {t m : Id} (ht : t ∈ qVocabIds) (hm : m ∈ PS.marks base t) : m ∈ qVocabIds := by
  have := marks_of_check (fun l => qVocabIds.contains l) marks_shipped_check ht hm
  simpa using this

mutual
theorem keyLinkKs_shipped (H : Bytes → Bytes) (h s : Id) : ∀ (es : List KeyEntry),
    (∀ k ∈ es, KOk k ∧ k.type ∈ qVocabIds) → ∀ a ∈ keyLinkKs H h s es, a.1.type ∈ qVocabIds
  | [], _ => by simp [keyLinkKs]
  | e :: es, hk => by
    intro a ha
    simp only [keyLinkKs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact keyLinkK_shipped H h s e (hk e (List.mem_cons_self ..)).1 (hk e (List.mem_cons_self ..)).2 a ha
    · exact keyLinkKs_shipped H h s es (fun k h' => hk k (List.mem_cons_of_mem _ h')) a ha
theorem keyLinkK_shipped (H : Bytes → Bytes) (h s : Id) : ∀ (e : KeyEntry), KOk e → e.type ∈ qVocabIds →
    ∀ a ∈ keyLinkK H h s e, a.1.type ∈ qVocabIds
  | ⟨t, o, subs⟩, hk, ht => by
    intro a ha
    simp only [keyLinkK, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ht
    · exact keyLinkKs_shipped H h _ subs (fun j hj => ⟨(hk.subs j hj).1, marks_shipped ht (hk.subs j hj).2⟩) a ha
end

theorem nodeKs_shipped (H : Bytes → Bytes) (h : Id) {n : Node} (hn : NodeForm n) :
    ∀ a ∈ nodeKs H h n, a.1.type ∈ qVocabIds := by
  obtain ⟨t, es⟩ := n
  have hs := (NodeForm.shipped hn).1
  obtain ⟨-, -, -, -, hL, hent, -⟩ := NodeForm.props hn
  intro a ha
  simp only [nodeKs, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact hs
  · refine keyLinkKs_shipped H h _ es (fun k hk' => ?_) a ha
    obtain ⟨h1, h2⟩ := hent k hk'
    refine ⟨?_, marks_shipped hs h1⟩
    rcases h2 with ⟨h3, h4, h5⟩ | ⟨m, h3, h4, h5, h6⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inl ⟨h3, h4, h5⟩⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inr ⟨m, h3, h4, h5, h6⟩⟩

/-- Every Element an encoding emits has a shipped `q:` type. -/
theorem items_shipped {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local} :
    ∀ a ∈ encodeItems H h q ls, a.1.type ∈ qVocabIds := by
  intro a ha
  obtain ⟨n, hn, ha⟩ := List.mem_flatMap.1 ha
  exact nodeKs_shipped H h (nf_encode H h q ls n hn) a ha

/-- Every Element of `N` is an assert of the delta, up to the resolved interval. -/
theorem mem_N {H : Bytes → Bytes} {g : Graph} {ns : List NewElement} {t : Timestamp} {e : Element}
    (he : e ∈ (mkCand H g (asserts ns) t).N) :
    ∃ n ∈ ns, e.id = n.id ∧ e.home = n.home ∧ e.type = n.type ∧ e.link = n.link ∧ e.tx = ⟨t, none⟩ ∧
      ∀ v, n.valid = some v → e.valid = v := by
  have hN : (mkCand H g (asserts ns) t).N = _ := rfl
  simp only [mkCand] at he
  rw [List.mem_eraseDups, List.mem_filter] at he
  obtain ⟨hr, -⟩ := he
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hr
  obtain ⟨op, hop, hn'⟩ := List.mem_filterMap.1 hn
  cases op with
  | retract i => simp at hn'
  | assert m =>
    simp only [Option.some.injEq] at hn'
    subst hn'
    obtain ⟨x, hx, hxm⟩ := List.mem_map.1 (mem_normalize.1 hop)
    cases hxm
    exact ⟨m, hx, rfl, rfl, rfl, rfl, rfl, fun v hv => by simp [resolveValid, hv]⟩

set_option maxRecDepth 100000 in
theorem qVocab_shipped_raw : qVocabIds.all (fun x => decide (32768 ≤ x.raw)) = true := by decide +kernel

/-- A shipped id is none of the prelude's. -/
theorem shipped_ne {x : Id} (hx : x ∈ qVocabIds) (y : Id) (hy : y.raw < 32768) : x ≠ y := by
  intro e; subst e
  have := List.all_eq_true.1 qVocab_shipped_raw _ hx
  simp at this; omega

section Cand
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- The candidate of committing the encoding of `q`. -/
abbrev encCand (H : Bytes → Bytes) (g : Graph) (h : Id) (q : Program) (ls : List Local) (t : Timestamp) : Cand :=
  mkCand H g (asserts (encode H h q ls)) t

theorem encCand_N_type {e : Element} (he : e ∈ (encCand H g h q ls t).N) : e.type ∈ qVocabIds := by
  obtain ⟨n, hn, -, -, hty, -, -, -⟩ := mem_N he
  obtain ⟨a, ha, rfl⟩ := mem_encode.1 hn
  rw [hty]
  exact items_shipped a ha

theorem unknownId_nil : Rules.unknownId (encCand H g h q ls t) = [] := by
  have := (mkCand_asserts H g (encode H h q ls) t).1
  simp [Rules.unknownId, violIf, this]

theorem homeInUse_nil : Rules.homeInUse (encCand H g h q ls t) = [] := by
  have := (mkCand_asserts H g (encode H h q ls) t).2.1
  simp [Rules.homeInUse, this]

theorem typeInUse_nil : Rules.typeInUse (encCand H g h q ls t) = [] := by
  have := (mkCand_asserts H g (encode H h q ls) t).2.1
  simp [Rules.typeInUse, this]

theorem N'_type_ne {e : Element} (he : e ∈ Rules.N' (encCand H g h q ls t)) (y : Id) (hy : y.raw < 32768) :
    e.type ≠ y := by
  unfold Rules.N' at he
  exact shipped_ne (encCand_N_type (List.mem_filter.1 he).1) y hy

theorem changedSubOf_nil : Rules.changedSubOf (encCand H g h q ls t) = [] := by
  have hC := (mkCand_asserts H g (encode H h q ls) t).2.1
  unfold Rules.changedSubOf
  rw [List.append_eq_nil_iff]
  constructor
  · rw [List.filter_eq_nil_iff]
    intro e he
    have := N'_type_ne he P.sub_of (by decide)
    simpa using this
  · rw [List.filter_eq_nil_iff]
    intro e _
    simp [hC]

theorem memberType_nil : Rules.memberType (encCand H g h q ls t) = [] := by
  simp [Rules.memberType, changedSubOf_nil]

theorem contextType_nil : Rules.contextType (encCand H g h q ls t) = [] := by
  simp [Rules.contextType, changedSubOf_nil]

theorem keyMark_nil : Rules.keyMark (encCand H g h q ls t) = [] := by
  have hC := (mkCand_asserts H g (encode H h q ls) t).2.1
  unfold Rules.keyMark
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have h1 := N'_type_ne he P.key (by decide)
    have h2 := N'_type_ne he P.card (by decide)
    simp [Rules.markedType, h1, h2]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    simp [List.mem_filter, hC] at he

/-- An Element of `N` is an Element the encoding emits. -/
theorem N_item {e : Element} (he : e ∈ (encCand H g h q ls t).N) :
    ∃ a ∈ encodeItems H h q ls, e.id = a.1.id ∧ e.home = a.1.home ∧ e.type = a.1.type ∧ e.link = a.1.link := by
  obtain ⟨n, hn, h1, h2, h3, h4, -, -⟩ := mem_N he
  obtain ⟨a, ha, rfl⟩ := mem_encode.1 hn
  exact ⟨a, ha, h1, h2, h3, h4⟩

theorem items_subject_hashed {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) {s : Id}
    {o : Metastrudel.Term} (hl : a.1.link = some (s, o)) : s.isHashed = true := by
  rcases items_struct a ha with ⟨n, -, rfl⟩ | ⟨p, hp, k, -, rfl⟩
  · simp [atomOf] at hl
  · simp only [linkOf, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    exact (items_home p hp).2.2

theorem hashed_not_reserved {x : Id} (hx : x.isHashed = true) : x.isReserved = false := by
  simp only [Id.isHashed, Id.kindBit, beq_iff_eq] at hx
  by_cases hlt : x.raw < Id.reservedEnd
  · exfalso
    have : x.raw / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by simp only [Id.reservedEnd] at hlt; omega)
    omega
  · simp [Id.isReserved, hlt]

theorem prelude_nil : Rules.prelude (encCand H g h q ls t) = [] := by
  have hC := (mkCand_asserts H g (encode H h q ls) t).2.1
  unfold Rules.prelude
  rw [List.append_eq_nil_iff]
  constructor
  · simp [violIf, hC]
  · unfold violIf
    rw [List.filterMap_eq_nil_iff]
    intro e he
    obtain ⟨a, ha, h1, -, -, h4⟩ := N_item (List.mem_filter.1 he).1
    have hid := hashed_not_reserved (h1 ▸ (items_home a ha).2.2)
    have : (e.id.isReserved || match e.link with | some (s, _) => s.isReserved | none => false) = false := by
      rw [hid]
      cases hl : e.link with
      | none => rfl
      | some p =>
        obtain ⟨s, o⟩ := p
        rw [h4] at hl
        simpa using hashed_not_reserved (items_subject_hashed ha hl)
    exact if_neg (by show ¬ ((e.id.isReserved || match e.link with | some (s, _) => s.isReserved | none => false) = true); rw [this]; simp)

theorem N_live {e : Element} (he : e ∈ (encCand H g h q ls t).N) : e.live = true := by
  obtain ⟨n, -, -, -, -, -, htx, -⟩ := mem_N he
  simp [Element.live, htx, Interval.isOpen]

theorem encCand_P : (encCand H g h q ls t).P = g.liveSet ++ (encCand H g h q ls t).N := by
  have h1 := (mkCand_asserts H g (encode H h q ls) t).2.2
  unfold Cand.P
  rw [h1, Graph.liveSet, List.filter_append]
  congr 1
  exact List.filter_eq_self.2 fun e he => N_live he

end Cand

/-! ## Stage 2: sub-type cycles -/

theorem length_filter_le {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
    (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | a :: l, hpq => by
    have ih := length_filter_le (p := p) (q := q) (l := l) (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
    have ha := hpq a List.mem_cons_self
    simp only [List.filter_cons]
    by_cases hp : p a = true
    · simp [hp, ha]; omega
    · by_cases hq : q a = true <;> simp [hp, hq] <;> omega

theorem length_filter_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
    (∃ x ∈ l, q x = true ∧ p x = false) → (l.filter p).length < (l.filter q).length
  | [], _, ⟨x, hx, _⟩ => by simp at hx
  | a :: l, hpq, ⟨x, hx, hq, hp⟩ => by
    have hpq' : ∀ x ∈ l, p x = true → q x = true := fun x hx => hpq x (List.mem_cons_of_mem _ hx)
    have ha := hpq a List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · have := length_filter_le (l := l) hpq'
      simp only [List.filter_cons]
      simp [hq, hp]; omega
    · have ih := length_filter_lt (l := l) hpq' ⟨x, hx, hq, hp⟩
      simp only [List.filter_cons]
      by_cases hpa : p a = true
      · simp [hpa, ha]; omega
      · by_cases hqa : q a = true <;> simp [hpa, hqa] <;> omega

theorem unseen_lt (es : List (Id × Id)) (fr seen next : List Id)
    (hnx : next = dedupIds ((es.filter fun p => fr.contains p.1 && !seen.contains p.2).map (·.2)))
    (hne : next.isEmpty = false) :
    ((es.map (·.2)).filter (fun y => !(seen ++ next).contains y)).length <
      ((es.map (·.2)).filter (fun y => !seen.contains y)).length := by
  obtain ⟨y, hy⟩ : ∃ y, y ∈ next := by
    cases next with
    | nil => simp at hne
    | cons y ys => exact ⟨y, by simp⟩
  have hy' := hy
  rw [hnx, mem_dedupIds] at hy'
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy'
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp2
  apply length_filter_lt
  · intro x _ hx
    simp only [Bool.not_eq_true', List.contains_append, Bool.or_eq_false_iff] at hx ⊢
    exact hx.1
  · refine ⟨p.2, List.mem_map.2 ⟨p, hp1, rfl⟩, by simpa using hp2.2, ?_⟩
    simp [List.contains_append, hy]

/-- The fuel of `reachFrom` does not matter once it exceeds the unseen heads. -/
theorem reachFrom_fuel (es : List (Id × Id)) : ∀ (n m : Nat) (fr seen : List Id),
    ((es.map (·.2)).filter (fun y => !seen.contains y)).length < n →
    ((es.map (·.2)).filter (fun y => !seen.contains y)).length < m →
    PS.reachFrom es n fr seen = PS.reachFrom es m fr seen
  | 0, _, _, _, hn, _ => by omega
  | _, 0, _, _, _, hm => by omega
  | n + 1, m + 1, fr, seen, hn, hm => by
    simp only [PS.reachFrom]
    generalize hnx : dedupIds ((es.filter fun p => fr.contains p.1 && !seen.contains p.2).map (·.2)) = next
    by_cases he : next.isEmpty = true
    · simp [he]
    · have he' : next.isEmpty = false := by simpa using he
      have hlt := unseen_lt es fr seen next hnx.symm he'
      simp only [he', Bool.false_eq_true, ite_false]
      exact reachFrom_fuel es n m next (seen ++ next) (by omega) (by omega)

theorem subOfEdges_length_le (S : List Element) : (PS.subOfEdges S).length ≤ S.length := by
  unfold PS.subOfEdges
  exact List.length_filterMap_le _ _

theorem supers_eq {S S' : List Element} (h : PS.subOfEdges S = PS.subOfEdges S') (x : Id) :
    PS.supers S x = PS.supers S' x := by
  unfold PS.supers
  rw [← h]
  apply reachFrom_fuel
  · have h1 := List.length_filter_le (fun y => !([x] : List Id).contains y) ((PS.subOfEdges S).map (·.2))
    have := subOfEdges_length_le S
    simp only [List.length_map] at h1
    omega
  · have h1 := List.length_filter_le (fun y => !([x] : List Id).contains y) ((PS.subOfEdges S).map (·.2))
    have := subOfEdges_length_le S'
    simp only [List.length_map] at h1
    rw [h] at h1 ⊢
    omega

section Cand2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem N_type_ne_sub_of {e : Element} (he : e ∈ (encCand H g h q ls t).N) : e.type ≠ P.sub_of :=
  shipped_ne (encCand_N_type he) P.sub_of (by decide)

theorem subOfEdges_post : PS.subOfEdges (encCand H g h q ls t).P = PS.subOfEdges g.liveSet := by
  rw [encCand_P]
  unfold PS.subOfEdges
  have hnil : ∀ f : Element → Option (Id × Id), (∀ e ∈ (encCand H g h q ls t).N, f e = none) →
      (encCand H g h q ls t).N.filterMap f = [] := fun f hf => List.filterMap_eq_nil_iff.2 hf
  rw [List.filterMap_append, hnil _ ?_, List.append_nil]
  intro e he
  simp [N_type_ne_sub_of he]

theorem subCycle_holds (hw : WF H g) : Rules.SubCycle (encCand H g h q ls t) := by
  intro l hl
  have hE := subOfEdges_post (H := H) (g := g) (h := h) (q := q) (ls := ls) (t := t)
  have hP := encCand_P (H := H) (g := g) (h := h) (q := q) (ls := ls) (t := t)
  have hl' : l ∈ Rules.subOfLinks g.liveSet := by
    unfold Rules.subOfLinks at hl ⊢
    rw [hP, List.filter_append] at hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hl
    · exfalso
      obtain ⟨hlN, hc⟩ := List.mem_filter.1 hl
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact N_type_ne_sub_of hlN hc.1
  unfold PS.descends
  rw [supers_eq hE]
  exact hw.2.2.2.1 l hl'

end Cand2

section Reduce
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- A commit of the encoding succeeds as soon as every kernel rule holds for its candidate. -/
theorem commit_ok_of_hold (clock : Timestamp) (hh : Rules.AllHold (encCand H g h q ls (txTime g clock))) :
    ∃ g' r, commit H g (asserts (encode H h q ls)) clock = .ok (g', r) := by
  have hall : Rules.all (encCand H g h q ls (txTime g clock)) = [] := (Rules.all_eq_nil_iff _).2 hh
  unfold commit
  simp only [encCand] at hall
  simp only [hall]
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- The rules that hold because the delta retracts nothing and asserts no `sub_of`, `key` or `card`
(stage 2): what remains is the list of `AllHold` conjuncts over the encoding itself (stage 3). -/
theorem allHold_of_stage3 (hw : WF H g) (c : Timestamp)
    (h1 : Rules.Malformed (encCand H g h q ls c)) (h2 : Rules.DanglingRef (encCand H g h q ls c))
    (h3 : Rules.IdKind (encCand H g h q ls c)) (h4 : Rules.Layer_ (encCand H g h q ls c))
    (h5 : Rules.MetaShape (encCand H g h q ls c)) (h6 : Rules.Home (encCand H g h q ls c))
    (h7 : Rules.Containment (encCand H g h q ls c)) (h8 : Rules.KeyHash (encCand H g h q ls c))
    (h9 : Rules.KeyStable (encCand H g h q ls c)) (h10 : Rules.IdCollision (encCand H g h q ls c))
    (h11 : Rules.DuplicateId (encCand H g h q ls c)) (h12 : Rules.NoUpdate (encCand H g h q ls c)) :
    Rules.AllHold (encCand H g h q ls c) := by
  refine ⟨?_, h1, h2, h3, h4, ?_, h5, subCycle_holds hw, h6, ?_, ?_, ?_, h7, ?_, ?_, h8, h9, h10, h11, h12⟩
  · exact (Rules.unknownId.check_iff _).1 (by simp [Rules.unknownId.check, unknownId_nil])
  · exact (Rules.prelude.check_iff _).1 (by simp [Rules.prelude.check, prelude_nil])
  · exact (Rules.homeInUse.check_iff _).1 (by simp [Rules.homeInUse.check, homeInUse_nil])
  · exact (Rules.memberType.check_iff _).1 (by simp [Rules.memberType.check, memberType_nil])
  · exact (Rules.contextType.check_iff _).1 (by simp [Rules.contextType.check, contextType_nil])
  · exact (Rules.typeInUse.check_iff _).1 (by simp [Rules.typeInUse.check, typeInUse_nil])
  · exact (Rules.keyMark.check_iff _).1 (by simp [Rules.keyMark.check, keyMark_nil])

end Reduce

/-! ## Stage 3: lookups in the post-delta graph -/

theorem pairwiseB_live {l : List Element} (hp : pairwiseB disjointTx l = true) :
    ∀ a ∈ l, ∀ b ∈ l, a.live = true → b.live = true → a.id = b.id → a = b := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true] at hp
    intro a ha b hb hla hlb hid
    have key : ∀ y ∈ xs, y.live = true → y.id = x.id → x.live = true → False := by
      intro y hy hly hyid hlx
      have := hp.1 y hy
      simp only [disjointTx, Element.live, Interval.isOpen, Option.isNone_iff_eq_none] at this hly hlx
      simp [hyid, hly, hlx] at this
    rcases List.mem_cons.1 ha with h1 | h1
    · rcases List.mem_cons.1 hb with h2 | h2
      · rw [h1, h2]
      · subst h1
        exact (key b h2 hlb hid.symm hla).elim
    · rcases List.mem_cons.1 hb with h2 | h2
      · subst h2
        exact (key a h1 hla hid hlb).elim
      · exact ih hp.2 a h1 b h2 hla hlb hid

theorem live_unique {H : Bytes → Bytes} {g : Graph} (hw : WF H g) {a b : Element}
    (ha : a ∈ g.liveSet) (hb : b ∈ g.liveSet) (hid : a.id = b.id) : a = b := by
  unfold Graph.liveSet at ha hb
  obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
  obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
  exact pairwiseB_live hw.2.1 a ha1 b hb1 ha2 hb2 hid

set_option maxRecDepth 100000 in
theorem base_live_check : base.all (fun e => e.live) = true := by decide +kernel

theorem base_live {e : Element} (he : e ∈ base) : e.live = true := List.all_eq_true.1 base_live_check e he

/-- A present element of `g` is what a lookup in the post-delta graph finds. -/
theorem find_post {H : Bytes → Bytes} {g : Graph} {h : Id} {q : Program} {ls : List Local} {t : Timestamp}
    {x : Id} {e : Element} (he : PS.find g.liveSet x = some e) :
    PS.find (encCand H g h q ls t).P x = some e := by
  rw [encCand_P]
  unfold PS.find at he ⊢
  rw [List.find?_append, he]
  rfl

/-- A base element is found in the post-delta graph, whatever else `g` holds. -/
theorem find_base {H : Bytes → Bytes} {g : Graph} (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) {h : Id}
    {q : Program} {ls : List Local} {t : Timestamp} {b : Element} (hbm : b ∈ base) :
    PS.find (encCand H g h q ls t).P b.id = some b := by
  have hbl : b ∈ g.liveSet := List.mem_filter.2 ⟨hb b hbm, base_live hbm⟩
  apply find_post
  unfold PS.find
  obtain ⟨y, hy⟩ : ∃ y, g.liveSet.find? (·.id == b.id) = some y := by
    cases hf : g.liveSet.find? (·.id == b.id) with
    | none => exact absurd (List.find?_eq_none.1 hf b hbl) (by simp)
    | some y => exact ⟨y, rfl⟩
  have hy1 := List.mem_of_find?_eq_some hy
  have hy2 : y.id = b.id := by simpa using List.find?_some hy
  rw [hy, live_unique hw hy1 hbl hy2]

/-! ## Stage 3: every encoded id is present after the commit -/

section Present
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem mkCand_N_or_live (ns : List NewElement) {n : NewElement} (hn : n ∈ ns) :
    (∃ e ∈ (mkCand H g (asserts ns) t).N, e.id = n.id) ∨ (∃ e ∈ g.liveSet, e.id = n.id) := by
  simp only [mkCand]
  refine Classical.byContradiction fun hcon => ?_
  have hL : ∀ x ∈ g.liveSet, x.id ≠ n.id := fun x hx hid => hcon (Or.inr ⟨x, hx, hid⟩)
  refine hcon (Or.inl ⟨_, List.mem_eraseDups.2 (List.mem_filter.2 ⟨List.mem_map.2 ⟨n, ?_, rfl⟩, ?_⟩), ?_⟩)
  · refine List.mem_filterMap.2 ⟨.assert n, mem_normalize.2 (List.mem_map.2 ⟨n, hn, rfl⟩), rfl⟩
  · have hnone : List.find? (fun x => x.id == n.id) g.liveSet = none :=
      List.find?_eq_none.2 fun x hx => by simpa using hL x hx
    simp [hnone]
  · rfl

theorem encoded_present {n : NewElement} (hn : n ∈ encode H h q ls) :
    ∃ e ∈ (encCand H g h q ls t).P, e.id = n.id := by
  rcases mkCand_N_or_live (H := H) (g := g) (t := t) (encode H h q ls) hn with ⟨e, he, hid⟩ | ⟨e, he, hid⟩
  · exact ⟨e, by rw [encCand_P]; exact List.mem_append_right _ he, hid⟩
  · exact ⟨e, by rw [encCand_P]; exact List.mem_append_left _ he, hid⟩

theorem has_post_of_item {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    PS.has (encCand H g h q ls t).P a.1.id = true := by
  have hm : a.1 ∈ encode H h q ls := mem_encode.2 ⟨a, ha, rfl⟩
  obtain ⟨e, he, hid⟩ := encoded_present (g := g) (t := t) hm
  unfold PS.has
  exact List.any_eq_true.2 ⟨e, he, by simp [hid]⟩

end Present

/-! ## Stage 3: a lookup of an encoded id finds an Element with the encoded identity -/

section FindItem
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem find_item (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    ∃ se, PS.find (encCand H g h q ls t).P a.1.id = some se ∧ se.home = a.1.home ∧
      se.type = a.1.type ∧ se.link = a.1.link := by
  have hm : a.1 ∈ encode H h q ls := mem_encode.2 ⟨a, ha, rfl⟩
  obtain ⟨e, he, hid⟩ := encoded_present (g := g) (t := t) hm
  unfold PS.find
  obtain ⟨se, hse⟩ : ∃ se, (encCand H g h q ls t).P.find? (·.id == a.1.id) = some se := by
    cases hf : (encCand H g h q ls t).P.find? (·.id == a.1.id) with
    | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp [hid])
    | some se => exact ⟨se, rfl⟩
  refine ⟨se, hse, ?_⟩
  have hsm := List.mem_of_find?_eq_some hse
  have hsid : se.id = a.1.id := by simpa using List.find?_some hse
  rw [encCand_P] at hsm
  rcases List.mem_append.1 hsm with hg | hn
  · obtain ⟨hh, ht, hl, -⟩ := hcfi a ha se (List.mem_filter.1 hg).1 hsid
    exact ⟨hh, ht, hl⟩
  · obtain ⟨b, hb, h1, h2, h3, h4⟩ := N_item hn
    have := (hcf a ha b hb (by rw [← hsid, h1])).1
    rw [← this] at h2 h3 h4
    exact ⟨h2, h3, h4⟩

end FindItem

/-! ## Stage 3: chains of subjects end at an Atom -/

theorem chainAtom_succ : ∀ (S : List Element) (n : Nat) (x : Id), Rules.chainAtom S n x = true →
    Rules.chainAtom S (n + 1) x = true
  | S, 0, x, h => by simp [Rules.chainAtom] at h
  | S, n + 1, x, h => by
    rw [Rules.chainAtom.eq_2] at h ⊢
    cases hf : PS.find S x with
    | none => simp [hf] at h
    | some e =>
      simp only [hf] at h ⊢
      cases hl : e.link with
      | none => rfl
      | some p =>
        obtain ⟨s, o⟩ := p
        simp only [hl] at h ⊢
        exact chainAtom_succ S n s h

theorem chainAtom_mono (S : List Element) {n m : Nat} (hnm : n ≤ m) {x : Id}
    (h : Rules.chainAtom S n x = true) : Rules.chainAtom S m x = true := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact chainAtom_succ S _ x ih

section Chain
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- An item that links from `s`: its chain is one step longer than the subject's. -/
theorem chain_of_link (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) {s : Id} {o : Metastrudel.Term} {d : Nat}
    (hl : a.1.link = some (s, o)) (hs : Rules.chainAtom (encCand H g h q ls t).P d s = true) :
    Rules.chainAtom (encCand H g h q ls t).P (d + 1) a.1.id = true := by
  obtain ⟨se, hf, -, -, hsl⟩ := find_item (t := t) hcf hcfi ha
  rw [Rules.chainAtom.eq_2]
  simp only [hf]
  rw [hl] at hsl
  simp only [hsl]
  exact hs

theorem chain_atom (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) (hl : a.1.link = none) :
    Rules.chainAtom (encCand H g h q ls t).P 1 a.1.id = true := by
  obtain ⟨se, hf, -, -, hsl⟩ := find_item (t := t) hcf hcfi ha
  rw [Rules.chainAtom.eq_2]
  simp only [hf]
  rw [hl] at hsl
  simp only [hsl]

theorem keyLinkKs_chain (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls) (s : Id) (d : Nat)
    (hs : Rules.chainAtom (encCand H g h q ls t).P d s = true) : ∀ (es : List KeyEntry), (∀ k ∈ es, KOk k) →
    (∀ a ∈ keyLinkKs H h s es, a ∈ encodeItems H h q ls) →
    ∀ a ∈ keyLinkKs H h s es, Rules.chainAtom (encCand H g h q ls t).P (d + 2) a.1.id = true
  | [], _, _ => by simp [keyLinkKs]
  | e :: es, hk, hin => by
    intro a ha
    simp only [keyLinkKs, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨t', o, subs⟩ := e
      simp only [keyLinkK, List.mem_cons] at ha
      have hek : KOk ⟨t', o, subs⟩ := hk _ List.mem_cons_self
      have hl : Rules.chainAtom (encCand H g h q ls t).P (d + 1) (keyLinkId H s ⟨t', o, subs⟩) = true :=
        chain_of_link hcf hcfi (hin (⟨⟨keyLinkId H s ⟨t', o, subs⟩, h, t', some (s, o), some Interval.always⟩, subs⟩ :
          NewElement × List KeyEntry) (by simp [keyLinkKs, keyLinkK])) rfl hs
      rcases ha with rfl | ha
      · exact chainAtom_succ _ _ _ hl
      · obtain ⟨o', ho'⟩ := keyLinkKs_pos_link H h (keyLinkId H s ⟨t', o, subs⟩) subs
          (fun j hj => hek.sub_eq j hj) a ha
        exact chain_of_link hcf hcfi (hin a (by simp [keyLinkKs, keyLinkK, ha])) ho' hl
    · exact keyLinkKs_chain hcf hcfi s d hs es (fun k h' => hk k (List.mem_cons_of_mem _ h'))
        (fun a' ha' => hin a' (by simp [keyLinkKs, ha'])) a ha

end Chain

section Chain3
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- Every emitted Element has a subject chain of at most three steps ending at an Atom. -/
theorem item_chain (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    Rules.chainAtom (encCand H g h q ls t).P 3 a.1.id = true := by
  obtain ⟨n, hn, ha'⟩ := List.mem_flatMap.1 ha
  have hnf := nf_encode H h q ls n hn
  obtain ⟨tt, es⟩ := n
  obtain ⟨-, -, -, -, hL, hent, -⟩ := NodeForm.props hnf
  have hmem : ∀ b ∈ nodeKs H h (tt, es), b ∈ encodeItems H h q ls := fun b hb => List.mem_flatMap.2 ⟨_, hn, hb⟩
  have hatom : (⟨contentId H h tt es, h, tt, none, some Interval.always⟩, es) ∈ encodeItems H h q ls :=
    hmem _ (by simp [nodeKs])
  have h1 := chain_atom (t := t) hcf hcfi hatom rfl
  simp only [nodeKs, List.mem_cons] at ha'
  rcases ha' with rfl | ha'
  · exact chainAtom_mono _ (by omega) h1
  · refine keyLinkKs_chain hcf hcfi _ 1 h1 es (fun k hk => ?_) (fun b hb => hmem b (by simp [nodeKs, hb])) a ha'
    obtain ⟨h1, h2⟩ := hent k hk
    rcases h2 with ⟨h3, h4, h5⟩ | ⟨m, h3, h4, h5, h6⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inl ⟨h3, h4, h5⟩⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inr ⟨m, h3, h4, h5, h6⟩⟩

end Chain3

/-! ## Stage 3: `DanglingRef` -/

set_option maxRecDepth 100000 in
theorem qVocab_in_base : qVocabIds.all (fun x => base.any (·.id == x)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem shapeIds_in_base : shapeIds.all (fun x => base.any (·.id == x)) = true := by decide +kernel

section Dangling
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem has_of_mem_P {x : Id} {e : Element} (he : e ∈ (encCand H g h q ls t).P) (hid : e.id = x) :
    PS.has (encCand H g h q ls t).P x = true :=
  List.any_eq_true.2 ⟨e, he, by simp [hid]⟩

theorem has_of_live {x : Id} (hx : ∃ e ∈ g, e.live = true ∧ e.id = x) :
    PS.has (encCand H g h q ls t).P x = true := by
  obtain ⟨e, he, hl, hid⟩ := hx
  exact has_of_mem_P (by rw [encCand_P]; exact List.mem_append_left _ (List.mem_filter.2 ⟨he, hl⟩)) hid

theorem has_of_base (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) {x : Id}
    (hx : base.any (·.id == x) = true) : PS.has (encCand H g h q ls t).P x = true := by
  obtain ⟨b, hbm, hbid⟩ := List.any_eq_true.1 hx
  simp only [beq_iff_eq] at hbid
  have hf := find_base (t := t) (h := h) (q := q) (ls := ls) hw hb hbm
  unfold PS.find at hf
  exact has_of_mem_P (List.mem_of_find?_eq_some hf) hbid

theorem has_of_InI {x : Id} (hx : InI H h (encodeNodes H h q ls) x) :
    PS.has (encCand H g h q ls t).P x = true := by
  obtain ⟨n, hn, rfl⟩ := hx
  have hi : (atomOf H h n, n.2) ∈ encodeItems H h q ls :=
    List.mem_flatMap.2 ⟨n, hn, by simp [nodeKs, atomOf]⟩
  exact has_post_of_item hi

theorem InI_of_local {l : Local} (hl : l ∈ ls) : InI H h (encodeNodes H h q ls) (localId H h l) := by
  cases l with
  | pred a b =>
    exact ⟨(Q.Pred, [⟨Q.symbol, .val (strV a), []⟩, ⟨Q.arity, .val (.int b), []⟩]),
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hl, by simp [localNs]⟩)), rfl⟩
  | sym a =>
    exact ⟨(Q.Sym, [⟨Q.symbol, .val (strV a), []⟩]),
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hl, by simp [localNs]⟩)), rfl⟩

/-- The object of an emitted Link is present after the commit. -/
theorem has_object (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hrefs : refsLive g H h ls q)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) {s x : Id}
    (hl : a.1.link = some (s, .ref x)) : PS.has (encCand H g h q ls t).P x = true := by
  rcases items_closed ha hl with hx | hx | hx
  · exact has_of_InI hx
  · by_cases hloc : x ∈ ls.map (localId H h)
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hloc
      exact has_of_InI (InI_of_local hl')
    · exact has_of_live (hrefs x hx hloc)
  · exact has_of_base hw hb (List.all_eq_true.1 shapeIds_in_base x hx)

end Dangling

set_option maxRecDepth 100000 in
theorem base_nodup : base.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem base_length : 3 ≤ base.length := by decide +kernel

section Dangling2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem P_length (hb : ∀ e ∈ base, e ∈ g) : 3 ≤ (encCand H g h q ls t).P.length := by
  have hsub : base ⊆ (encCand H g h q ls t).P := by
    intro b hbm
    rw [encCand_P]
    exact List.mem_append_left _ (List.mem_filter.2 ⟨hb b hbm, base_live hbm⟩)
  exact Nat.le_trans base_length (base_nodup.length_le_of_subset hsub)

end Dangling2

section Dangling3
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem items_subject_item {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) {s : Id}
    {o : Metastrudel.Term} (hl : a.1.link = some (s, o)) : ∃ p ∈ encodeItems H h q ls, p.1.id = s := by
  rcases items_struct a ha with ⟨n, -, rfl⟩ | ⟨p, hp, k, -, rfl⟩
  · simp [atomOf] at hl
  · simp only [linkOf, Option.some.injEq, Prod.mk.injEq] at hl
    exact ⟨p, hp, hl.1⟩

/-- `DanglingRef` of the encoding's candidate. -/
theorem danglingRef_holds (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hrefs : refsLive g H h ls q)
    (hlib : liveLibrary g h) (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls) :
    Rules.DanglingRef (encCand H g h q ls t) := by
  intro e he _
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item he
  have hP3 := P_length (H := H) (g := g) (h := h) (q := q) (ls := ls) (t := t) hb
  unfold Rules.danglingOf
  rw [List.append_eq_nil_iff]
  constructor
  · rw [List.filter_eq_nil_iff]
    intro x hx
    suffices PS.has (encCand H g h q ls t).P x = true by simp [this]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · rw [hty]
      exact has_of_base hw hb (List.all_eq_true.1 qVocab_in_base _ (items_shipped a ha))
    · rw [hhome, (items_home a ha).1]
      exact has_of_live (by obtain ⟨b, hbg, hl, hbid, -⟩ := hlib; exact ⟨b, hbg, hl, hbid⟩)
    · cases hl : e.link with
      | none => rw [hl] at hx; simp at hx
      | some p =>
        obtain ⟨s, o⟩ := p
        rw [hl] at hx
        have hal : a.1.link = some (s, o) := by rw [← hlink, hl]
        obtain ⟨p', hp', rfl⟩ := items_subject_item ha hal
        cases o with
        | ref y =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact has_post_of_item hp'
          · exact has_object hw hb hrefs ha hal
        | val v =>
          simp only [List.mem_singleton] at hx
          subst hx
          exact has_post_of_item hp'
  · cases hl : e.link with
    | none => rfl
    | some p =>
      obtain ⟨s, o⟩ := p
      have hal : a.1.link = some (s, o) := by rw [← hlink, hl]
      obtain ⟨p', hp', rfl⟩ := items_subject_item ha hal
      have hch := chainAtom_mono (encCand H g h q ls t).P (m := (encCand H g h q ls t).P.length + 1)
        (by omega) (item_chain (t := t) hcf hcfi hp')
      simp only [has_post_of_item hp', hch]
      rfl

end Dangling3

/-! ## Stage 3: `Malformed` -/

theorem hashToId_inBounds (b : Bytes) : (hashToId b).inBounds = true := by
  unfold Id.inBounds
  rw [decide_eq_true_iff]
  simp only [hashToId, Id.bound, Id.kindBit]
  generalize (readNat 16 (b ++ List.replicate 16 0)).elim 0 (·.1) = n
  have := Nat.mod_lt n (show 0 < 2 ^ 127 by decide)
  omega

set_option maxRecDepth 100000 in
theorem qVocab_inBounds : qVocabIds.all (fun x => x.inBounds) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem shapeIds_inBounds : shapeIds.all (fun x => x.inBounds) = true := by decide +kernel

theorem always_ok : Interval.always.inBounds = true ∧ Interval.always.nonempty = true := by decide

/-- A live element of a well-formed graph is within bounds. -/
theorem wf_malformed {H : Bytes → Bytes} {g : Graph} (hw : WF H g) {e : Element} (he : e ∈ g.liveSet) :
    Rules.malformedEl g.liveSet e = false := by
  have := hw.2.2.1 e he
  simp only [wfEl, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1.1.1.1.1

theorem wf_inBounds {H : Bytes → Bytes} {g : Graph} (hw : WF H g) {e : Element} (he : e ∈ g.liveSet) :
    e.id.inBounds = true := by
  have h1 := wf_malformed hw he
  unfold Rules.malformedEl at h1
  simp only [Bool.not_eq_false', Bool.and_eq_true] at h1
  exact h1.1.1.1.1.1

section Malformed
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem items_inBounds {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    a.1.id.inBounds = true := by
  rcases items_struct a ha with ⟨n, -, rfl⟩ | ⟨p, -, k, -, rfl⟩
  · exact hashToId_inBounds _
  · exact hashToId_inBounds _

end Malformed

section M2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem descends_post (x y : Id) :
    PS.descends (encCand H g h q ls t).P x y = PS.descends g.liveSet x y := by
  unfold PS.descends
  rw [supers_eq (subOfEdges_post (H := H) (g := g) (h := h) (q := q) (ls := ls) (t := t))]

theorem refs_inBounds (hE : Encodable H h ls q) : ∀ x ∈ q.refs, x.inBounds = true := by
  unfold Encodable isEncodable at hE
  simp only [Bool.and_eq_true] at hE
  intro x hx
  have := List.all_eq_true.1 hE.1.2 x hx
  exact this

theorem InI_inBounds {x : Id} (hx : InI H h (encodeNodes H h q ls) x) : x.inBounds = true := by
  obtain ⟨n, -, rfl⟩ := hx
  exact hashToId_inBounds _

/-- `Malformed` of the encoding's candidate. -/
theorem malformed_holds (hw : WF H g) (hlib : liveLibrary g h) (hE : Encodable H h ls q)
    (hvc : VC (encodeNodes H h q ls))
    (hMem : ∀ x ∈ qVocabIds, PS.isMembershipType g.liveSet x = false) :
    Rules.Malformed (encCand H g h q ls t) := by
  intro e he
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item he
  obtain ⟨n, hn, -, -, -, -, -, hval⟩ := mem_N he
  obtain ⟨a', ha', rfl⟩ := mem_encode.1 hn
  have hv : e.valid = Interval.always := hval _ (items_home a' ha').2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hid]; exact items_inBounds ha
  · rw [hhome, (items_home a ha).1]
    obtain ⟨b, hbg, hl, hbid, -⟩ := hlib
    rw [← hbid]; exact wf_inBounds hw (List.mem_filter.2 ⟨hbg, hl⟩)
  · rw [hty]; exact List.all_eq_true.1 qVocab_inBounds _ (items_shipped a ha)
  · rw [hv]; exact always_ok.1
  · rw [hv]; exact always_ok.2
  · intro s o hl
    have hal : a.1.link = some (s, o) := by rw [← hlink, hl]
    obtain ⟨p', hp', rfl⟩ := items_subject_item ha hal
    refine ⟨items_inBounds hp', ?_⟩
    cases o with
    | ref x =>
      rcases items_closed ha hal with hx | hx | hx
      · exact InI_inBounds hx
      · exact refs_inBounds hE x hx
      · exact List.all_eq_true.1 shapeIds_inBounds x hx
    | val v =>
      refine ⟨items_vals hvc ha hal, ?_⟩
      unfold PS.isMembershipType
      rw [descends_post, hty]
      exact hMem _ (items_shipped a ha)

theorem marks_mono_post {t' m : Id} (hb : ∀ e ∈ base, e ∈ g) (hm : m ∈ PS.marks base t') :
    m ∈ PS.marks (encCand H g h q ls t).P t' := by
  unfold PS.marks at hm ⊢
  obtain ⟨b, hbm, hbf⟩ := List.mem_filterMap.1 hm
  refine List.mem_filterMap.2 ⟨b, ?_, hbf⟩
  rw [encCand_P]
  exact List.mem_append_left _ (List.mem_filter.2 ⟨hb b hbm, base_live hbm⟩)

theorem items_atom_marks {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls)
    (hl : a.1.link = none) : PS.marks base a.1.type ≠ [] := by
  rcases items_struct a ha with ⟨n, hn, rfl⟩ | ⟨p, hp, k, -, rfl⟩
  · exact (NodeForm.shipped (nf_encode H h q ls n hn)).2.1
  · simp [linkOf] at hl

/-- `IdKind` of the encoding's candidate. -/
theorem idKind_holds (hb : ∀ e ∈ base, e ∈ g) (hcf : CollisionFree H h q ls)
    (hcfi : CollisionFreeIn H g h q ls) : Rules.IdKind (encCand H g h q ls t) := by
  intro e he
  have heN := (List.mem_filter.1 he).1
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
  have hh : e.id.isHashed = true := by rw [hid]; exact (items_home a ha).2.2
  rw [hh]
  symm
  unfold PS.isContentAddressed
  rcases items_struct a ha with ⟨n, hn, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
  · have hl : e.link = none := by rw [hlink]; rfl
    have hm := items_atom_marks ha (a := (atomOf H h n, n.2)) (by rfl)
    have hmt : (PS.marks (encCand H g h q ls t).P e.type).isEmpty = false := by
      rw [hty]
      obtain ⟨m, hm'⟩ := List.exists_mem_of_ne_nil _ hm
      have := marks_mono_post (t := t) (H := H) (g := g) (h := h) (q := q) (ls := ls) hb hm'
      cases hh' : PS.marks (encCand H g h q ls t).P (atomOf H h n).type with
      | nil => rw [hh'] at this; simp at this
      | cons _ _ => rfl
    simp [Element.isAtom, hl, hmt]
  · -- a key Link of `p`
    have hsub : e.link = some (p.1.id, k.object) := by rw [hlink]; rfl
    obtain ⟨se, hf, -, hse, -⟩ := find_item (t := t) hcf hcfi hp
    have hk1 := ((items_ok p hp).2.2.2.2.1 k hk).1
    have hmem := marks_mono_post (t := t) (H := H) (g := g) (h := h) (q := q) (ls := ls) hb hk1
    simp only [PS.isKeyLink, hsub, PS.typeOf, hf, Option.map_some, hse]
    have : e.type = k.type := by rw [hty]; rfl
    rw [this]
    simp [hmem]

end M2


/-! ## Stage 3: layers -/

def LinkTy (t : Id) : Bool :=
  base.any (fun b => b.id == t && isMetaId b.id && [P.LinkType, P.Role, P.Attribute].contains b.type) &&
    !preludeLinkTypes.contains t

set_option maxRecDepth 100000 in
theorem marks_linkTy_check : (base.all fun e =>
    !(e.type == P.key) ||
    !(match e.link with | some (s, _) => qVocabIds.contains s | none => false) ||
    (match e.link with | some (_, .ref l) => LinkTy l | _ => true)) = true := by
  decide +kernel

/-- A key mark of a shipped `q:` type is a shipped Meta link type, not a prelude one. -/
theorem marks_linkTy {t m : Id} (ht : t ∈ qVocabIds) (hm : m ∈ PS.marks base t) : LinkTy m = true :=
  marks_of_check LinkTy marks_linkTy_check ht hm

theorem hashed_ge {x : Id} (hx : x.isHashed = true) : 2 ^ 127 ≤ x.raw := by
  simp only [Id.isHashed, Id.kindBit, beq_iff_eq] at hx
  by_cases hlt : x.raw < 2 ^ 127
  · exfalso
    have : x.raw / 2 ^ 127 = 0 := Nat.div_eq_of_lt hlt
    omega
  · omega

set_option maxRecDepth 100000 in
theorem meta_small : (preludeIds.all fun x => decide (x.raw < 2 ^ 127)) = true := by decide +kernel

theorem hashed_not_meta {x : Id} (hx : x.isHashed = true) : isMetaId x = false := by
  have h1 := hashed_ge hx
  have h2 : preludeIds.contains x = false := by
    cases hc : preludeIds.contains x with
    | false => rfl
    | true =>
      have := List.all_eq_true.1 meta_small x (List.contains_iff_mem.1 hc)
      simp only [decide_eq_true_eq] at this; omega
  have h4 : ¬ x.raw < 32825 := by omega
  have h5 : ¬ x.raw < 40977 := by omega
  have h2' : x ∉ preludeIds := by simpa [List.contains_iff_mem] using h2
  simp [isMetaId, isPreludeId, h2', isShippedLinkTypeId, h4, h5]

/-- The layer of an Atom of a shipped Atom type. -/
theorem layerF_atom {S : List Element} (hfb : ∀ b ∈ base, PS.find S b.id = some b) {t : Id}
    (hty : AtomTy t = true) {e : Element} (he : e.id.isHashed = true)
    (hl : e.link = none) (het : e.type = t) : ∀ f, 2 ≤ f → layerF S f e = some .data := by
  intro f hf2
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
  unfold AtomTy at hty
  simp only [Bool.and_eq_true] at hty
  obtain ⟨⟨hany, hs'⟩, hd'⟩ := hty
  have hs : schemaTypes.contains t = false := by simpa using hs'
  have hd : dataTypes.contains t = false := by simpa using hd'
  obtain ⟨b, hbm, hb⟩ := List.any_eq_true.1 hany
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨hbid, hbl⟩, hbt⟩, hbm'⟩ := hb
  have hfind := hfb b hbm
  rw [hbid] at hfind
  rw [layerF.eq_2]
  simp only [hashed_not_meta he, Bool.false_eq_true, ite_false, hl, het, hs, hd, hfind]
  rw [layerF.eq_2]
  have hbl' : b.link = none := by simpa using hbl
  simp only [hbm', Bool.false_eq_true, ite_false, hbl', hbt]
  simp [schemaTypes]

theorem layerF_link {S : List Element} {e : Element} (he : e.id.isHashed = true) {s : Id} {o : Metastrudel.Term}
    (hl : e.link = some (s, o)) (f : Nat) :
    layerF S (f + 1) e = match PS.find S s with | some se => layerF S f se | none => none := by
  rw [layerF.eq_2]
  simp only [hashed_not_meta he, Bool.false_eq_true, ite_false, hl]
  cases PS.find S s <;> rfl

section Layer
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- The Element found for `x` has the Data layer at fuel `f`. -/
def LayId (H : Bytes → Bytes) (g : Graph) (t : Timestamp) (h : Id) (q : Program) (ls : List Local)
    (f : Nat) (x : Id) : Prop :=
  ∃ se, PS.find (encCand H g h q ls t).P x = some se ∧ layerF (encCand H g h q ls t).P f se = some .data

theorem layId_link (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) {s : Id} {o : Metastrudel.Term}
    (hl : a.1.link = some (s, o)) {f : Nat} (hs : LayId H g t h q ls f s) : LayId H g t h q ls (f + 1) a.1.id := by
  obtain ⟨se, hf, hh, hty, hsl⟩ := find_item (t := t) hcf hcfi ha
  obtain ⟨sp, hsp, hlay⟩ := hs
  have hsid : se.id = a.1.id := by
    have := List.find?_some (by unfold PS.find at hf; exact hf)
    simpa using this
  refine ⟨se, hf, ?_⟩
  rw [layerF_link (by rw [hsid]; exact (items_home a ha).2.2) (by rw [hsl, hl]), hsp]
  exact hlay

theorem layId_atom (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hcf : CollisionFree H h q ls)
    (hcfi : CollisionFreeIn H g h q ls) {n : Node} (hn : n ∈ encodeNodes H h q ls)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) (hat : a = (atomOf H h n, n.2)) :
    ∀ f, 2 ≤ f → LayId H g t h q ls f a.1.id := by
  intro f hf
  obtain ⟨se, hfi, hh, hty, hsl⟩ := find_item (t := t) hcf hcfi ha
  refine ⟨se, hfi, ?_⟩
  have hsid : se.id = a.1.id := by
    have := List.find?_some (by unfold PS.find at hfi; exact hfi)
    simpa using this
  have hshp := (NodeForm.shipped (nf_encode H h q ls n hn)).2.2
  subst hat
  exact layerF_atom (fun b hbm => find_base (t := t) hw hb hbm) hshp (by rw [hsid]; exact (items_home _ ha).2.2)
    (by rw [hsl]; rfl) (by rw [hty]; rfl) f hf

end Layer

section Layer2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem keyLinkKs_layer (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls) (s : Id) (d : Nat)
    (hs : ∀ f, d ≤ f → LayId H g t h q ls f s) : ∀ (es : List KeyEntry), (∀ k ∈ es, KOk k) →
    (∀ a ∈ keyLinkKs H h s es, a ∈ encodeItems H h q ls) →
    ∀ a ∈ keyLinkKs H h s es, ∀ f, d + 2 ≤ f → LayId H g t h q ls f a.1.id
  | [], _, _ => by simp [keyLinkKs]
  | e :: es, hk, hin => by
    intro a ha f hf
    simp only [keyLinkKs, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨t', o, subs⟩ := e
      simp only [keyLinkK, List.mem_cons] at ha
      have hek : KOk ⟨t', o, subs⟩ := hk _ List.mem_cons_self
      have hhead := hin (⟨⟨keyLinkId H s ⟨t', o, subs⟩, h, t', some (s, o), some Interval.always⟩, subs⟩ :
          NewElement × List KeyEntry) (by simp [keyLinkKs, keyLinkK])
      have hl : ∀ f, d + 1 ≤ f → LayId H g t h q ls f (keyLinkId H s ⟨t', o, subs⟩) := by
        intro f hf
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        exact layId_link hcf hcfi hhead rfl (hs f' (by omega))
      rcases ha with rfl | ha
      · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        exact layId_link hcf hcfi hhead rfl (hs f' (by omega))
      · obtain ⟨o', ho'⟩ := keyLinkKs_pos_link H h (keyLinkId H s ⟨t', o, subs⟩) subs
          (fun j hj => hek.sub_eq j hj) a ha
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        exact layId_link hcf hcfi (hin a (by simp [keyLinkKs, keyLinkK, ha])) ho' (hl f' (by omega))
    · exact keyLinkKs_layer hcf hcfi s d hs es (fun k h' => hk k (List.mem_cons_of_mem _ h'))
        (fun a' ha' => hin a' (by simp [keyLinkKs, ha'])) a ha f hf

/-- Every emitted Element has the Data layer (at fuel at least four). -/
theorem item_layer (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hcf : CollisionFree H h q ls)
    (hcfi : CollisionFreeIn H g h q ls) {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    ∀ f, 4 ≤ f → LayId H g t h q ls f a.1.id := by
  obtain ⟨n, hn, ha'⟩ := List.mem_flatMap.1 ha
  have hnf := nf_encode H h q ls n hn
  obtain ⟨tt, es⟩ := n
  obtain ⟨-, -, -, -, hL, hent, -⟩ := NodeForm.props hnf
  have hmem : ∀ b ∈ nodeKs H h (tt, es), b ∈ encodeItems H h q ls := fun b hb => List.mem_flatMap.2 ⟨_, hn, hb⟩
  have hatom : (⟨contentId H h tt es, h, tt, none, some Interval.always⟩, es) ∈ encodeItems H h q ls :=
    hmem _ (by simp [nodeKs])
  have h1 := layId_atom (t := t) hw hb hcf hcfi hn hatom rfl
  simp only [nodeKs, List.mem_cons] at ha'
  rcases ha' with rfl | ha'
  · intro f hf; exact h1 f (by omega)
  · intro f hf
    refine keyLinkKs_layer hcf hcfi _ 2 h1 es (fun k hk => ?_) (fun b hb => hmem b (by simp [nodeKs, hb])) a ha' f hf
    obtain ⟨h1, h2⟩ := hent k hk
    rcases h2 with ⟨h3, h4, h5⟩ | ⟨m, h3, h4, h5, h6⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inl ⟨h3, h4, h5⟩⟩
    · exact ⟨(hL _ h1).1, (hL _ h1).2, .inr ⟨m, h3, h4, h5, h6⟩⟩

end Layer2

/-! ## Stage 3: `Layer_` -/

theorem layerF_congr {S : List Element} {e e' : Element} (hi : e.id = e'.id) (hl : e.link = e'.link)
    (ht : e.type = e'.type) (f : Nat) : layerF S f e = layerF S f e' := by
  cases f with
  | zero => rfl
  | succ n =>
    rw [layerF.eq_2, layerF.eq_2, hi, hl, ht]

theorem atomTy_spec {t : Id} (hty : AtomTy t = true) :
    ∃ b ∈ base, b.id = t ∧ b.link = none ∧ b.type = P.Type_ ∧ isMetaId b.id = false := by
  unfold AtomTy at hty
  simp only [Bool.and_eq_true] at hty
  obtain ⟨⟨hany, -⟩, -⟩ := hty
  obtain ⟨b, hbm, hb⟩ := List.any_eq_true.1 hany
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨hbid, hbl⟩, hbt⟩, hbm'⟩ := hb
  exact ⟨b, hbm, hbid, by simpa using hbl, hbt, hbm'⟩

theorem linkTy_spec {t : Id} (hty : LinkTy t = true) :
    ∃ b ∈ base, b.id = t ∧ isMetaId b.id = true ∧ [P.LinkType, P.Role, P.Attribute].contains b.type = true := by
  unfold LinkTy at hty
  simp only [Bool.and_eq_true] at hty
  obtain ⟨hany, -⟩ := hty
  obtain ⟨b, hbm, hb⟩ := List.any_eq_true.1 hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨b, hbm, hb.1.1, hb.1.2, hb.2⟩

section LayerHolds
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem layer_item_eq (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hcf : CollisionFree H h q ls)
    (hcfi : CollisionFreeIn H g h q ls) {e : Element} {a : NewElement × List KeyEntry}
    (ha : a ∈ encodeItems H h q ls) (hid : e.id = a.1.id) (hlink : e.link = a.1.link) (hty : e.type = a.1.type) :
    layer (encCand H g h q ls t).P e = some .data := by
  have hP3 := P_length (H := H) (g := g) (h := h) (q := q) (ls := ls) (t := t) hb
  obtain ⟨se, hf, hlay⟩ := item_layer (t := t) hw hb hcf hcfi ha ((encCand H g h q ls t).P.length + 1) (by omega)
  obtain ⟨se', hf', -, hty', hl'⟩ := find_item (t := t) hcf hcfi ha
  rw [hf] at hf'
  cases hf'
  have hsid : se.id = a.1.id := by
    have := List.find?_some (by unfold PS.find at hf; exact hf)
    simpa using this
  unfold layer
  rw [layerF_congr (e' := se) (by rw [hid, hsid]) (by rw [hlink, hl']) (by rw [hty, hty'])]
  exact hlay

end LayerHolds

section LayerHolds2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem layer_schema_atom {S : List Element} {b : Element} (hm : isMetaId b.id = false) (hl : b.link = none)
    (hty : b.type = P.Type_) : layer S b = some .schema := by
  unfold layer
  rw [layerF.eq_2]
  simp [hm, hl, hty, schemaTypes]

theorem layer_meta {S : List Element} {b : Element} (hm : isMetaId b.id = true) : layer S b = some .meta_ := by
  unfold layer
  rw [layerF.eq_2]
  simp [hm]

/-- `Layer_` of the encoding's candidate. -/
theorem layer_holds (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hcf : CollisionFree H h q ls)
    (hcfi : CollisionFreeIn H g h q ls) : Rules.Layer_ (encCand H g h q ls t) := by
  intro e he
  have heN := (List.mem_filter.1 he).1
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
  have hlay := layer_item_eq (t := t) hw hb hcf hcfi ha hid hlink hty
  unfold layerOk
  rw [hlay]
  rcases items_struct a ha with ⟨n, hn, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
  · have hl : e.link = none := by rw [hlink]; rfl
    have het : e.type = n.1 := by rw [hty]; rfl
    obtain ⟨b, hbm, hbid, hbl, hbt, hbmeta⟩ := atomTy_spec (NodeForm.shipped (nf_encode H h q ls n hn)).2.2
    have hfind : PS.find (encCand H g h q ls t).P e.type = some b := by
      rw [het, ← hbid]; exact find_base hw hb hbm
    have hsch := layer_schema_atom (S := (encCand H g h q ls t).P) hbmeta hbl hbt
    simp only [Element.isAtom, hl, Option.isNone_none, ite_true, PS.isAtomType, PS.typeIs, PS.typeOf, hfind,
      Option.map_some, hbt, beq_self_eq_true, hsch]
    decide
  · have hl : e.link = some (p.1.id, k.object) := by rw [hlink]; rfl
    have het : e.type = k.type := by rw [hty]; rfl
    have hk1 := ((items_ok p hp).2.2.2.2.1 k hk).1
    have hlt := marks_linkTy (items_shipped p hp) hk1
    obtain ⟨b, hbm, hbid, hbmeta, hbt⟩ := linkTy_spec hlt
    have hfind : PS.find (encCand H g h q ls t).P e.type = some b := by
      rw [het, ← hbid]; exact find_base hw hb hbm
    have hmt := layer_meta (S := (encCand H g h q ls t).P) hbmeta
    simp only [Element.isAtom, hl, Option.isNone_some, Bool.false_eq_true, ite_false, PS.isLinkType, PS.typeIn,
      PS.typeOf, hfind, Option.map_some, hmt]
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hbt ⊢
    have hr : (Layer.data == Layer.meta_ || decide (Layer.data.rank < Layer.meta_.rank)) = true := by decide
    rw [hr, Bool.and_true]
    rcases hbt with h1 | h1 | h1 <;> simp [h1]

end LayerHolds2

section MetaShapeHolds
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- `MetaShape` of the encoding's candidate: no emitted Element needs a shape. -/
theorem metaShape_holds (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g)
    (hMem : ∀ x ∈ qVocabIds, PS.isMembershipType g.liveSet x = false) :
    Rules.MetaShape (encCand H g h q ls t) := by
  intro e he hneed
  exfalso
  have heN := (List.mem_filter.1 he).1
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
  unfold needsShape at hneed
  simp only [Bool.and_eq_true] at hneed
  obtain ⟨hlk, hneed⟩ := hneed
  rcases items_struct a ha with ⟨n, hn, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
  · have hl : e.link = none := by rw [hlink]; rfl
    simp [Element.isLink, hl] at hlk
  · have het : e.type = k.type := by rw [hty]; rfl
    have hk1 := ((items_ok p hp).2.2.2.2.1 k hk).1
    have hlt := marks_linkTy (items_shipped p hp) hk1
    obtain ⟨b, hbm, hbid, hbmeta, hbt⟩ := linkTy_spec hlt
    have hfind : PS.find (encCand H g h q ls t).P e.type = some b := by
      rw [het, ← hbid]; exact find_base hw hb hbm
    have hpl : preludeLinkTypes.contains k.type = false := by
      unfold LinkTy at hlt
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlt
      exact hlt.2
    have hsh := items_shipped p hp
    have hksh : k.type ∈ qVocabIds := marks_shipped hsh hk1
    have hmem : PS.isMembershipType (encCand H g h q ls t).P e.type = false := by
      unfold PS.isMembershipType
      rw [descends_post, het]
      exact hMem _ hksh
    have hpar : PS.typeIs (encCand H g h q ls t).P e.type P.Parameter = false := by
      simp only [PS.typeIs, PS.typeOf, hfind, Option.map_some]
      simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hbt
      rcases hbt with h1 | h1 | h1 <;> simp [h1] <;> decide
    simp only [Bool.or_eq_true] at hneed
    rcases hneed with (h1 | h1) | h1
    · rw [het, hpl] at h1; cases h1
    · rw [hmem] at h1; cases h1
    · rw [hpar] at h1; cases h1

end MetaShapeHolds

/-! ## Stage 3: `Home` -/

theorem homeReach_post {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local} :
    ∀ (n : Nat) (x : Id), homeReach g.liveSet n x = true → ∀ m, n ≤ m →
      homeReach (encCand H g h q ls t).P m x = true
  | 0, x, hx, m, _ => by simp [homeReach] at hx
  | n + 1, x, hx, m, hm => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [homeReach.eq_2] at hx ⊢
    by_cases hr : (x == P.Root) = true
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ite_false] at hx ⊢
      cases hf : PS.find g.liveSet x with
      | none => simp [hf] at hx
      | some e =>
        simp only [hf] at hx
        rw [find_post hf]
        exact homeReach_post n e.home hx m' (by omega)

section HomeHolds
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem P_length_ge : g.liveSet.length ≤ (encCand H g h q ls t).P.length := by
  rw [encCand_P, List.length_append]; omega

/-- `Home` of the encoding's candidate, given that `h` is a Context whose home chain reaches Root. -/
theorem home_holds (hctx : PS.isContext g.liveSet h = true) (hreach : homeReach g.liveSet g.liveSet.length h = true) :
    Rules.Home (encCand H g h q ls t) := by
  intro e he
  have heN := (List.mem_filter.1 he).1
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
  have hh : e.home = h := by rw [hhome]; exact (items_home a ha).1
  unfold homeOk
  rw [hh]
  have hge := P_length_ge (H := H) (g := g) (h := h) (q := q) (ls := ls) (t := t)
  rw [Bool.and_eq_true]
  constructor
  · unfold PS.isContext at hctx ⊢
    cases hf : PS.find g.liveSet h with
    | none => simp [PS.typeOf, hf] at hctx
    | some eh =>
      simp only [PS.typeOf, hf, Option.map_some] at hctx
      simp only [PS.typeOf, find_post hf, Option.map_some]
      rw [descends_post]; exact hctx
  · exact homeReach_post _ _ hreach _ (by omega)

end HomeHolds

section NoUpdateHolds
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- `NoUpdate` of the encoding's candidate: no earlier version of an emitted id differs in home, type
or link (`CollisionFreeIn`). -/
theorem noUpdate_holds (hcfi : CollisionFreeIn H g h q ls) : Rules.NoUpdate (encCand H g h q ls t) := by
  intro e he v hv hvid
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item (List.mem_filter.1 he).1
  obtain ⟨h1, h2, h3, -⟩ := hcfi a ha v hv (by rw [hvid, hid])
  exact ⟨by rw [h1, hhome], by rw [h2, hty], by rw [h3, hlink]⟩

end NoUpdateHolds

/-! ## Stage 3: `Containment` -/

/-- A live content-addressed element of a well-formed graph is timeless. -/
theorem wf_valid_always {H : Bytes → Bytes} {g : Graph} (hw : WF H g) {v : Element} (hv : v ∈ g.liveSet)
    (hh : v.id.isHashed = true) : v.valid = Interval.always := by
  have h0 := hw.2.2.1 v hv
  simp only [wfEl, Bool.and_eq_true] at h0
  have hnp : isPreludeId v.id = false := by
    have := hashed_not_meta hh
    unfold isMetaId at this
    simpa using (Bool.or_eq_false_iff.1 this).1
  obtain ⟨-, h1⟩ := h0
  simp only [hnp, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨-, -⟩, hca⟩, hk⟩ := h1
  have hca' : PS.isContentAddressed g.liveSet v = true := by
    cases hc : PS.isContentAddressed g.liveSet v <;> simp_all
  unfold Rules.keyHashOk at hk
  simp only [Bool.and_eq_true] at hk
  obtain ⟨-, hid⟩ := hk
  unfold PS.isContentAddressed at hca'
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hca'
  split at hid
  · simp only [Bool.and_eq_true, beq_iff_eq] at hid; exact hid.1
  · rename_i hc1
    have hkl : PS.isKeyLink g.liveSet v = true := by
      rcases hca' with h | h
      · exact absurd h hc1
      · exact h
    rw [if_pos hkl] at hid
    simp only [Bool.and_eq_true, beq_iff_eq] at hid
    exact hid.1

theorem lastTx_ge {g : Graph} {e : Element} (he : e ∈ g) :
    e.tx.start ≤ g.lastTx ∧ ∀ y, e.tx.stop = some y → y ≤ g.lastTx := by
  unfold Graph.lastTx
  have key : ∀ (l : List Element) (m : Timestamp),
      m ≤ l.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) m ∧
      ∀ x ∈ l, max x.tx.start (x.tx.stop.getD x.tx.start) ≤
        l.foldl (fun m e => max m (max e.tx.start (e.tx.stop.getD e.tx.start))) m := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons y l ih =>
      intro m
      simp only [List.foldl_cons, List.mem_cons]
      obtain ⟨h1, h2⟩ := ih (max m (max y.tx.start (y.tx.stop.getD y.tx.start)))
      refine ⟨by omega, ?_⟩
      intro x hx
      rcases hx with rfl | hx
      · omega
      · exact h2 x hx
  have := (key g 0).2 e he
  constructor
  · omega
  · intro y hy
    rw [hy] at this
    simp only [Option.getD_some] at this
    omega

section ContainHolds
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- `x` has a live version after the commit. -/
def LiveId (H : Bytes → Bytes) (g : Graph) (t : Timestamp) (h : Id) (q : Program) (ls : List Local) (x : Id) : Prop :=
  ∃ e ∈ (encCand H g h q ls t).P, e.id = x ∧ e.live = true

theorem encCand_post : (encCand H g h q ls t).post = g ++ (encCand H g h q ls t).N :=
  (mkCand_asserts H g (encode H h q ls) t).2.2

theorem liveId_encoded {n : NewElement} (hn : n ∈ encode H h q ls) : LiveId H g t h q ls n.id := by
  rcases mkCand_N_or_live (H := H) (g := g) (t := t) (encode H h q ls) hn with ⟨e, he, hid⟩ | ⟨e, he, hid⟩
  · exact ⟨e, by rw [encCand_P]; exact List.mem_append_right _ he, hid, N_live he⟩
  · exact ⟨e, by rw [encCand_P]; exact List.mem_append_left _ he, hid, (List.mem_filter.1 he).2⟩

theorem liveId_item {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) :
    LiveId H g t h q ls a.1.id := liveId_encoded (mem_encode.2 ⟨a, ha, rfl⟩)

theorem liveId_of_live {x : Id} (hx : ∃ e ∈ g, e.live = true ∧ e.id = x) : LiveId H g t h q ls x := by
  obtain ⟨e, he, hl, hid⟩ := hx
  exact ⟨e, by rw [encCand_P]; exact List.mem_append_left _ (List.mem_filter.2 ⟨he, hl⟩), hid, hl⟩

theorem liveId_object (hb : ∀ e ∈ base, e ∈ g) (hrefs : refsLive g H h ls q)
    {a : NewElement × List KeyEntry} (ha : a ∈ encodeItems H h q ls) {s x : Id}
    (hl : a.1.link = some (s, .ref x)) : LiveId H g t h q ls x := by
  rcases items_closed ha hl with hx | hx | hx
  · obtain ⟨n, hn, rfl⟩ := hx
    exact liveId_item (a := (atomOf H h n, n.2)) (List.mem_flatMap.2 ⟨n, hn, by simp [nodeKs, atomOf]⟩)
  · by_cases hloc : x ∈ ls.map (localId H h)
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hloc
      obtain ⟨n, hn, hne⟩ := InI_of_local (H := H) (h := h) (q := q) hl'
      rw [← hne]
      exact liveId_item (a := (atomOf H h n, n.2)) (List.mem_flatMap.2 ⟨n, hn, by simp [nodeKs, atomOf]⟩)
    · exact liveId_of_live (by obtain ⟨e, he, hl2, hid⟩ := hrefs x hx hloc; exact ⟨e, he, hl2, hid⟩)
  · obtain ⟨b, hbm, hbid⟩ := List.any_eq_true.1 (List.all_eq_true.1 shapeIds_in_base x hx)
    simp only [beq_iff_eq] at hbid
    exact liveId_of_live ⟨b, hb b hbm, base_live hbm, hbid⟩

/-- A live id has a version at `t` after the commit, a live one. -/
theorem versionAt_live (hlast : g.lastTx < t) {x : Id} (hx : LiveId H g t h q ls x) :
    ∃ v, Rules.versionAt (encCand H g h q ls t).post x t = some v ∧ v.live = true ∧ v.id = x ∧
      (v ∈ g.liveSet ∨ v ∈ (encCand H g h q ls t).N) := by
  have hcont : ∀ v ∈ (encCand H g h q ls t).post, v.id = x → v.tx.contains t = true →
      v.live = true ∧ (v ∈ g.liveSet ∨ v ∈ (encCand H g h q ls t).N) := by
    intro v hv hid hc
    rw [encCand_post] at hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨h1, h2⟩ := lastTx_ge hv
      have hl : v.live = true := by
        cases hs : v.tx.stop with
        | none => simp [Element.live, Interval.isOpen, hs]
        | some y =>
          exfalso
          have := h2 y hs
          simp only [Interval.contains, hs, Bool.and_eq_true, decide_eq_true_eq] at hc
          omega
      exact ⟨hl, .inl (List.mem_filter.2 ⟨hv, hl⟩)⟩
    · exact ⟨N_live hv, .inr hv⟩
  obtain ⟨u, hu, huid, hul⟩ := hx
  have hucont : u.tx.contains t = true := by
    rw [encCand_P] at hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨hug, -⟩ := List.mem_filter.1 hu
      obtain ⟨h1, -⟩ := lastTx_ge hug
      simp only [Element.live, Interval.isOpen, Option.isNone_iff_eq_none] at hul
      simp only [Interval.contains, hul, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
      omega
    · obtain ⟨n, -, -, -, -, -, htx, -⟩ := mem_N hu
      simp [Interval.contains, htx]
  have hupost : u ∈ (encCand H g h q ls t).post := by
    rw [encCand_post]; rw [encCand_P] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact List.mem_append_left _ (List.mem_filter.1 hu).1
    · exact List.mem_append_right _ hu
  unfold Rules.versionAt
  obtain ⟨v, hv⟩ : ∃ v, (encCand H g h q ls t).post.find? (fun v => v.id == x && v.tx.contains t) = some v := by
    cases hf : (encCand H g h q ls t).post.find? (fun v => v.id == x && v.tx.contains t) with
    | none => exact absurd (List.find?_eq_none.1 hf u hupost) (by simp [huid, hucont])
    | some v => exact ⟨v, rfl⟩
  have hvm := List.mem_of_find?_eq_some hv
  have hvp := List.find?_some hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hvp
  obtain ⟨hl, hm⟩ := hcont v hvm hvp.1 hvp.2
  exact ⟨v, hv, hl, hvp.1, hm⟩

end ContainHolds

section ContainHolds2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- A Link an encoding emits is a key Link of its subject. -/
theorem item_isKeyLink (hb : ∀ e ∈ base, e ∈ g) (hcf : CollisionFree H h q ls)
    (hcfi : CollisionFreeIn H g h q ls) {e : Element} {a : NewElement × List KeyEntry}
    (ha : a ∈ encodeItems H h q ls) (hlink : e.link = a.1.link) (hty : e.type = a.1.type)
    (hl : a.1.link ≠ none) : PS.isKeyLink (encCand H g h q ls t).P e = true := by
  rcases items_struct a ha with ⟨n, hn, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
  · exact absurd rfl hl
  · have hsub : e.link = some (p.1.id, k.object) := by rw [hlink]; rfl
    obtain ⟨se, hf, -, hse, -⟩ := find_item (t := t) hcf hcfi hp
    have hk1 := ((items_ok p hp).2.2.2.2.1 k hk).1
    have hmem := marks_mono_post (t := t) (H := H) (g := g) (h := h) (q := q) (ls := ls) hb hk1
    simp only [PS.isKeyLink, hsub, PS.typeOf, hf, Option.map_some, hse]
    have : e.type = k.type := by rw [hty]; rfl
    rw [this]
    simp [hmem]

theorem N_valid {e : Element} (he : e ∈ (encCand H g h q ls t).N) : e.valid = Interval.always := by
  obtain ⟨n, hn, -, -, -, -, -, hval⟩ := mem_N he
  obtain ⟨a', ha', rfl⟩ := mem_encode.1 hn
  exact hval _ (items_home a' ha').2.1

theorem N_tx {e : Element} (he : e ∈ (encCand H g h q ls t).N) : e.tx = ⟨t, none⟩ := by
  obtain ⟨n, -, -, -, -, -, htx, -⟩ := mem_N he
  exact htx

/-- The version found for a live id contains the transaction time of a Link that starts at `t`. -/
theorem within_of_live (hw : WF H g) (hlast : g.lastTx < t) {x : Id} (hx : LiveId H g t h q ls x)
    (vt : Bool) (hvt : vt = true → x.isHashed = true) {ev : Interval} (hev : ev = Interval.always) :
    (match Rules.versionAt (encCand H g h q ls t).post x t with
      | some v => (!vt || ev.sub v.valid) && (⟨t, none⟩ : Interval).sub v.tx
      | none => false) = true := by
  obtain ⟨v, hv, hlive, hvid, hm⟩ := versionAt_live (H := H) (g := g) (h := h) (q := q) (ls := ls) hlast hx
  rw [hv]
  show ((!vt || ev.sub v.valid) && (⟨t, none⟩ : Interval).sub v.tx) = true
  have hcont := List.find?_some (by unfold Rules.versionAt at hv; exact hv)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcont
  have hstart : v.tx.start ≤ t := by
    have := hcont.2
    simp only [Interval.contains, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hopen : v.tx.stop = none := by
    simpa [Element.live, Interval.isOpen] using hlive
  have htx : (⟨t, none⟩ : Interval).sub v.tx = true := by
    simp [Interval.sub, hopen, hstart]
  rw [htx, Bool.and_true]
  cases vt with
  | false => simp
  | true =>
    have hh := hvt rfl
    have hva : v.valid = Interval.always := by
      rcases hm with hm | hm
      · exact wf_valid_always hw hm (by rw [hvid]; exact hh)
      · exact N_valid hm
    simp [hev, hva, Interval.sub, Interval.always]

end ContainHolds2

section ContainHolds3
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- `Containment` of the encoding's candidate. -/
theorem containment_holds (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hrefs : refsLive g H h ls q)
    (hlast : g.lastTx < t) (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls) :
    Rules.Containment (encCand H g h q ls t) := by
  intro e he
  have heN := (List.mem_filter.1 he).1
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
  have htx := N_tx heN
  have hv := N_valid heN
  unfold Rules.exceeded
  cases hl : e.link with
  | none => rfl
  | some p =>
    obtain ⟨s, o⟩ := p
    simp only
    have hal : a.1.link = some (s, o) := by rw [← hlink, hl]
    obtain ⟨p', hp', rfl⟩ := items_subject_item ha hal
    have hkey := item_isKeyLink (t := t) hb hcf hcfi ha hlink hty (by rw [hal]; simp)
    have hsub : (match Rules.versionAt (encCand H g h q ls t).post p'.1.id e.tx.start with
        | some v => (!true || e.valid.sub v.valid) && e.tx.sub v.tx
        | none => false) = true := by
      rw [htx, hv]
      exact within_of_live hw hlast (liveId_item hp') true (fun _ => (items_home p' hp').2.2) rfl
    refine List.append_eq_nil_iff.2 ⟨?_, ?_⟩
    · apply if_pos; exact hsub
    · cases o with
      | val w => rfl
      | ref x =>
        have hobj : (match Rules.versionAt (encCand H g h q ls t).post x e.tx.start with
            | some v => (!!PS.isKeyLink (encCand H g h q ls t).P e || e.valid.sub v.valid) && e.tx.sub v.tx
            | none => false) = true := by
          rw [htx, hv, hkey]
          exact within_of_live hw hlast (liveId_object hb hrefs ha hal) (!true) (by intro h'; simp at h') rfl
        apply if_pos; exact hobj

end ContainHolds3

/-! ## Stage 3: fresh encodings -/

/-- No id the encoding emits has a live version in `g`: the program is new. -/
def Fresh (H : Bytes → Bytes) (g : Graph) (h : Id) (q : Program) (ls : List Local) : Prop :=
  ∀ a ∈ encodeItems H h q ls, ∀ v ∈ g, v.live = true → v.id ≠ a.1.id

section FreshHolds
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem N_nodup : (encCand H g h q ls t).N.Nodup := by
  simp only [encCand, mkCand]
  exact nodup_eraseDups _

theorem mem_N_fresh (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) {e : Element} :
    e ∈ (encCand H g h q ls t).N ↔ ∃ a ∈ encodeItems H h q ls, e.id = a.1.id ∧ e.home = a.1.home ∧
      e.type = a.1.type ∧ e.link = a.1.link ∧ e.tx = ⟨t, none⟩ ∧ e.valid = Interval.always := by
  constructor
  · intro he
    obtain ⟨a, ha, h1, h2, h3, h4⟩ := N_item he
    exact ⟨a, ha, h1, h2, h3, h4, N_tx he, N_valid he⟩
  · rintro ⟨a, ha, h1, h2, h3, h4, h5, h6⟩
    have hm : a.1 ∈ encode H h q ls := mem_encode.2 ⟨a, ha, rfl⟩
    rcases mkCand_N_or_live (H := H) (g := g) (t := t) (encode H h q ls) hm with ⟨e', he', hid⟩ | ⟨e', he', hid⟩
    · obtain ⟨b, hb, k1, k2, k3, k4⟩ := N_item he'
      have hab : a.1 = b.1 := (hcf a ha b hb (by rw [← k1, hid])).1
      have e1 : e = e' := by
        obtain ⟨eid, ehome, etype, elink, evalid, etx⟩ := e
        obtain ⟨eid', ehome', etype', elink', evalid', etx'⟩ := e'
        have tx' := N_tx he'
        have va' := N_valid he'
        simp only at h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 tx' va'
        rw [hab] at h1 h2 h3 h4
        simp only [Element.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
      rw [e1]; exact he'
    · exact absurd hid (hfr a ha e' (List.mem_filter.1 he').1 (List.mem_filter.1 he').2)

end FreshHolds

section FreshHolds2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem N_ext (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) {e1 e2 : Element}
    (h1 : e1 ∈ (encCand H g h q ls t).N) (h2 : e2 ∈ (encCand H g h q ls t).N) (hid : e1.id = e2.id) : e1 = e2 := by
  obtain ⟨a1, ha1, i1, hm1, t1, l1, -⟩ := (mem_N_fresh (t := t) hcf hfr).1 h1
  obtain ⟨a2, ha2, i2, hm2, t2, l2, -⟩ := (mem_N_fresh (t := t) hcf hfr).1 h2
  have hab : a1.1 = a2.1 := (hcf a1 ha1 a2 ha2 (by rw [← i1, ← i2, hid])).1
  have v1 := N_valid h1
  have v2 := N_valid h2
  have x1 := N_tx h1
  have x2 := N_tx h2
  obtain ⟨eid, ehome, etype, elink, evalid, etx⟩ := e1
  obtain ⟨eid', ehome', etype', elink', evalid', etx'⟩ := e2
  simp only at i1 hm1 t1 l1 i2 hm2 t2 l2 v1 v2 x1 x2
  rw [hab] at i1 hm1 t1 l1
  simp only [Element.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- `DuplicateId` of a fresh encoding's candidate. -/
theorem duplicateId_holds (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) :
    Rules.DuplicateId (encCand H g h q ls t) := by
  have hC := (mkCand_asserts H g (encode H h q ls) t).2.1
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((mem_dedupIds _ _).1 hx)
  have heN := (List.mem_filter.1 he).1
  refine ⟨fun hl => ?_, ?_⟩
  · exfalso
    obtain ⟨a, ha, h1, -⟩ := N_item heN
    obtain ⟨v, hv, hvl⟩ := List.any_eq_true.1 hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hvl
    exact hfr a ha v hv hvl.1 (by rw [hvl.2, h1])
  · -- at most one element of `N` has this id
    have hnd : ((Rules.N' (encCand H g h q ls t)).filter (·.id == e.id)).Nodup :=
      (N_nodup.filter _).filter _
    have hall : ∀ y ∈ (Rules.N' (encCand H g h q ls t)).filter (·.id == e.id), y = e := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
      exact N_ext hcf hfr (List.mem_filter.1 hy1).1 heN (by simpa using hy2)
    generalize (Rules.N' (encCand H g h q ls t)).filter (·.id == e.id) = l at hnd hall
    cases l with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest' =>
        exfalso
        have h1 := hall a List.mem_cons_self
        have h2 := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [List.nodup_cons] at hnd
        exact hnd.1 (by rw [h1, ← h2]; exact List.mem_cons_self)

end FreshHolds2

section FreshHolds3
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- Every emitted id has its Element in `N`, when the program is fresh. -/
theorem item_in_N (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) {a : NewElement × List KeyEntry}
    (ha : a ∈ encodeItems H h q ls) : ∃ e ∈ (encCand H g h q ls t).N, e.id = a.1.id := by
  refine ⟨⟨a.1.id, a.1.home, a.1.type, a.1.link, Interval.always, ⟨t, none⟩⟩, ?_, rfl⟩
  exact (mem_N_fresh (t := t) hcf hfr).2 ⟨a, ha, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `KeyStable` of a fresh encoding's candidate. -/
theorem keyStable_holds (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) :
    Rules.KeyStable (encCand H g h q ls t) := by
  have hC := (mkCand_asserts H g (encode H h q ls) t).2.1
  refine ⟨fun e he _ s hs => ?_, fun e he hc => ?_⟩
  · have heN := (List.mem_filter.1 he).1
    obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
    rcases items_struct a ha with ⟨n, hn, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
    · simp [Element.subject?, hlink, atomOf] at hs
    · have hsub : e.subject? = some p.1.id := by simp [Element.subject?, hlink, linkOf]
      rw [hs] at hsub
      cases hsub
      obtain ⟨e', he', hid'⟩ := item_in_N (t := t) hcf hfr hp
      exact List.mem_map.2 ⟨e', he', hid'⟩
  · exfalso
    simp [hC] at hc

end FreshHolds3


/-! ## Stage 3: entries read from the post-delta graphs -/

def projE (l : Element) : Id × Id × Option (Id × Metastrudel.Term) := (l.id, l.type, l.link)

section EntriesGen
variable {H : Bytes → Bytes} {h : Id} {q : Program} {ls : List Local}

theorem pos_shipped : Q.pos ∈ qVocabIds := by decide +kernel

theorem entriesF_nil_gen {S : List Element} {sel : Element → Bool} {M : Id → List Id} {T : Id}
    (hT : M T = []) : ∀ n y, entriesF S M sel n y T = []
  | 0, _ => rfl
  | n + 1, y => by simp [entriesF, hT]

/-- The entries of an item, read from any list that holds the encoding's Links (up to their
identity fields) and nothing else on the encoding's ids. -/
theorem entriesF_item_gen (hcf : CollisionFree H h q ls) {S : List Element} {sel : Element → Bool}
    {M : Id → List Id} (hM : ∀ t' ∈ qVocabIds, M t' = PS.marks base t')
    (hS : ∀ p ∈ encodeItems H h q ls, ∀ c' : Id → Bool,
      ((S.filter fun l => sel l && l.subject? == some p.1.id && c' l.type).map projE).Perm
      (((((encode H h q ls).map toElement).filter fun l => l.subject? == some p.1.id && c' l.type)).map projE))
    {p : NewElement × List KeyEntry} (hp : p ∈ encodeItems H h q ls) (n : Nat) :
    (entriesF S M sel (n + 2) p.1.id p.1.type).Perm p.2 := by
  have lvl : ∀ (p : NewElement × List KeyEntry), p ∈ encodeItems H h q ls → ∀ m,
      (entriesF S M sel (m + 1) p.1.id p.1.type).Perm
      ((p.2.map fun k => toElement (linkOf H h p.1.id k)).map fun l =>
        (⟨l.type, l.object?.getD (.ref 0), entriesF S M sel m l.id l.type⟩ : KeyEntry)) := by
    intro p hp m
    have hmk := hM p.1.type (items_shipped p hp)
    let f : Element → KeyEntry := fun l => ⟨l.type, l.object?.getD (.ref 0), entriesF S M sel m l.id l.type⟩
    let gf : Id × Id × Option (Id × Metastrudel.Term) → KeyEntry := fun x =>
      ⟨x.2.1, (x.2.2.map Prod.snd).getD (.ref 0), entriesF S M sel m x.1 x.2.1⟩
    have e1 : ∀ L : List Element, L.map f = (L.map projE).map gf := by
      intro L; rw [List.map_map]; exact List.map_congr_left fun l _ => rfl
    have hlhs : entriesF S M sel (m + 1) p.1.id p.1.type =
        (S.filter fun l => sel l && l.subject? == some p.1.id && (PS.marks base p.1.type).contains l.type).map f := by
      simp only [entriesF, hmk]
      rfl
    have h1 := hS p hp (fun x => (PS.marks base p.1.type).contains x)
    have h2 := (filter_links hcf hp).map f
    rw [hlhs, e1]
    refine (h1.map gf).trans ?_
    rw [← e1]
    exact h2
  have hposM : M Q.pos = [] := by rw [hM _ pos_shipped]; exact pos_facts.1
  refine (lvl p hp (n + 1)).trans ?_
  rw [List.map_map]
  conv => rhs; rw [← List.map_id p.2]
  refine (List.Perm.refl _).trans (by
    rw [List.map_congr_left]
    intro k hk
    have ok := ((items_ok p hp).2.2.2.2.1 k hk).2
    have hksh : k.type ∈ qVocabIds := marks_shipped (items_shipped p hp) ((items_ok p hp).2.2.2.2.1 k hk).1
    simp only [Function.comp, toElement, linkOf, Element.object?, Option.map_some, Option.getD_some, id]
    obtain ⟨t, o, subs⟩ := k
    obtain ⟨-, -, ⟨h1, h2, -⟩ | ⟨m, h1, h2, -, -⟩⟩ := ok
    · simp only at h1 h2 hksh ⊢
      subst h1
      rw [entriesF_nil_gen (by rw [hM _ hksh]; exact h2)]
    · simp only at h1 h2 ⊢
      subst h1
      have hc := items_kids p hp ⟨t, o, [posE m]⟩ hk
      have := lvl _ hc n
      simp only [linkOf, List.map_cons, List.map_nil, List.perm_singleton] at this
      rw [this]
      simp [toElement, Element.object?, posE, entriesF_nil_gen hposM])

end EntriesGen

section EntriesInst
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem N_proj_perm (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) :
    ((encCand H g h q ls t).N.map projE).Perm (((encode H h q ls).map toElement).map projE) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
  · refine nodup_map_on (fun a ha b hb he => ?_) N_nodup
    exact N_ext hcf hfr ha hb (by simpa [projE] using congrArg Prod.fst he)
  · refine nodup_map_on (fun a ha b hb he => ?_) (nodup_g hcf)
    obtain ⟨a', ha', rfl⟩ := mem_g ha
    obtain ⟨b', hb', rfl⟩ := mem_g hb
    have := (cf_eq hcf ha' hb' (by simpa [projE, toElement] using congrArg Prod.fst he)).1
    rw [this]
  · simp only [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨a, ha, h1, h2, h3, h4, -⟩ := (mem_N_fresh (t := t) hcf hfr).1 he
      exact ⟨toElement a.1, ⟨a.1, mem_encode.2 ⟨a, ha, rfl⟩, rfl⟩, by simp [projE, toElement, h1, h3, h4]⟩
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := mem_encode.1 hn
      obtain ⟨e, he, hid⟩ := item_in_N (t := t) hcf hfr ha
      refine ⟨e, he, ?_⟩
      obtain ⟨a', ha', h1, h2, h3, h4, -⟩ := (mem_N_fresh (t := t) hcf hfr).1 he
      have hab : a'.1 = a.1 := (cf_eq hcf ha' ha (by rw [← h1, hid])).1
      simp [projE, toElement, h1, h3, h4, hab]

theorem filter_perm_proj {L1 L2 : List Element} (hp : (L1.map projE).Perm (L2.map projE))
    (pr : Id × Id × Option (Id × Metastrudel.Term) → Bool) :
    ((L1.filter (fun l => pr (projE l))).map projE).Perm ((L2.filter (fun l => pr (projE l))).map projE) := by
  have e1 : ∀ L : List Element, (L.filter fun l => pr (projE l)).map projE = (L.map projE).filter pr := by
    intro L; rw [List.filter_map]; rfl
  rw [e1, e1]
  exact hp.filter _

end EntriesInst

section EntriesInst2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

/-- A live Link of a well-formed graph has its subject live: nothing hangs on a fresh id. -/
theorem no_link_on_fresh (hw : WF H g) (hfr : Fresh H g h q ls) {p : NewElement × List KeyEntry}
    (hp : p ∈ encodeItems H h q ls) : ∀ l ∈ g.liveSet, l.subject? ≠ some p.1.id := by
  intro l hl hsub
  have h0 := hw.2.2.1 l hl
  simp only [wfEl, Bool.and_eq_true] at h0
  have hd := h0.1.1.1.1.2
  unfold Rules.danglingOf at hd
  simp only [List.isEmpty_iff, List.append_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true'] at hd
  obtain ⟨hmiss, -⟩ := hd
  cases hlk : l.link with
  | none => simp [Element.subject?, hlk] at hsub
  | some pr =>
    obtain ⟨s, o⟩ := pr
    have hs : s = p.1.id := by simpa [Element.subject?, hlk] using hsub
    have hmem : s ∈ [l.type, l.home] ++ (match l.link with | some (s, .ref o) => [s, o] | some (s, .val _) => [s] | none => []) := by
      rw [hlk]; cases o <;> simp
    have hhas : PS.has g.liveSet s = true := by simpa using hmiss s hmem
    obtain ⟨v, hv, hvid⟩ := List.any_eq_true.1 hhas
    simp only [beq_iff_eq] at hvid
    exact hfr p hp v (List.mem_filter.1 hv).1 (List.mem_filter.1 hv).2 (by rw [hvid, hs])

theorem hS_P (hw : WF H g) (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) :
    ∀ p ∈ encodeItems H h q ls, ∀ c' : Id → Bool,
      (((encCand H g h q ls t).P.filter fun l => (fun _ => true) l && l.subject? == some p.1.id && c' l.type).map projE).Perm
      ((((encode H h q ls).map toElement).filter fun l => l.subject? == some p.1.id && c' l.type).map projE) := by
  intro p hp c'
  rw [encCand_P, List.filter_append]
  have hG : (g.liveSet.filter fun l => (fun _ => true) l && l.subject? == some p.1.id && c' l.type) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    have := no_link_on_fresh hw hfr hp l hl
    simp [this]
  rw [hG, List.nil_append]
  have := filter_perm_proj (N_proj_perm (t := t) hcf hfr) (fun x => x.2.2.map (·.1) == some p.1.id && c' x.2.1)
  simpa [projE, Element.subject?] using this

end EntriesInst2

section EntriesInst3
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem hS_post (hlast : g.lastTx < t) (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls) :
    ∀ p ∈ encodeItems H h q ls, ∀ c' : Id → Bool,
      (((encCand H g h q ls t).post.filter fun l => (fun l : Element => l.tx.start == t) l && l.subject? == some p.1.id && c' l.type).map projE).Perm
      ((((encode H h q ls).map toElement).filter fun l => l.subject? == some p.1.id && c' l.type).map projE) := by
  intro p hp c'
  rw [encCand_post, List.filter_append]
  have hG : (g.filter fun l => (fun l : Element => l.tx.start == t) l && l.subject? == some p.1.id && c' l.type) = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    have := (lastTx_ge hl).1
    have hne : (l.tx.start == t) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    simp [hne]
  rw [hG, List.nil_append]
  have hN : ((encCand H g h q ls t).N.filter fun l => (fun l : Element => l.tx.start == t) l && l.subject? == some p.1.id && c' l.type) =
      ((encCand H g h q ls t).N.filter fun l => l.subject? == some p.1.id && c' l.type) := by
    apply List.filter_congr
    intro l hl
    have : l.tx.start = t := by rw [N_tx hl]
    simp [this]
  rw [hN]
  have := filter_perm_proj (N_proj_perm (t := t) hcf hfr) (fun x => x.2.2.map (·.1) == some p.1.id && c' x.2.1)
  simpa [projE, Element.subject?] using this

end EntriesInst3

/-! ## Stage 3: `IdCollision` -/

theorem encKEs_canon_perm {es es' : List KeyEntry} (hp : es.Perm es') :
    encKEs (canonEntries es) = encKEs (canonEntries es') := by
  have hm : ∀ l : List KeyEntry, (canonEntries l).map encKE = ((canonL l).map encKE).mergeSort bytesLe := by
    intro l
    simp only [canonEntries, sortKE]
    exact List.map_mergeSort (fun _ _ _ _ => rfl)
  have h2 : (canonEntries es).map encKE = (canonEntries es').map encKE := by
    rw [hm, hm]
    apply List.Perm.eq_of_pairwise (le := fun a b => bytesLe a b = true)
    · intro a b _ _ h1 h2
      simp only [bytesLe, decide_eq_true_eq] at h1 h2
      exact List.le_antisymm h1 h2
    · exact List.pairwise_mergeSort (fun a b c => bytesLe_trans a b c) (fun a b => bytesLe_total a b) _
    · exact List.pairwise_mergeSort (fun a b c => bytesLe_trans a b c) (fun a b => bytesLe_total a b) _
    · refine (List.mergeSort_perm _ _).trans (List.Perm.trans ?_ (List.mergeSort_perm _ _).symm)
      rw [canonL_eq_map, canonL_eq_map]
      exact (hp.map _).map _
  rw [encKEs_eq_flatten, encKEs_eq_flatten, h2]

section IdColl
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem N_type_ne_key {e : Element} (he : e ∈ (encCand H g h q ls t).N) : e.type ≠ P.key :=
  shipped_ne (encCand_N_type he) P.key (by decide)

theorem marks_post_eq (t' : Id) : PS.marks (encCand H g h q ls t).P t' = PS.marks g.liveSet t' := by
  unfold PS.marks
  rw [encCand_P, List.filterMap_append]
  have hnil : ∀ f : Element → Option Id, (∀ e ∈ (encCand H g h q ls t).N, f e = none) →
      (encCand H g h q ls t).N.filterMap f = [] := fun f hf => List.filterMap_eq_nil_iff.2 hf
  rw [hnil _ ?_, List.append_nil]
  intro e he
  have : (e.type == P.key) = false := by simpa using N_type_ne_key he
  simp [this]

end IdColl

section IdColl2
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem cand_marks_eq : (encCand H g h q ls t).marks = PS.marks g.liveSet := by
  funext t'; exact marks_post_eq t'

/-- `IdCollision` of a fresh encoding's candidate. -/
theorem idCollision_holds (hlast : g.lastTx < t) (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls)
    (hcfi : CollisionFreeIn H g h q ls) (hMarks : ∀ x ∈ qVocabIds, PS.marks g.liveSet x = PS.marks base x) :
    Rules.IdCollision (encCand H g h q ls t) := by
  intro e he _ v hv hvid
  have heN := (List.mem_filter.1 he).1
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
  obtain ⟨h1, h2, h3, hcan⟩ := hcfi a ha v hv (by rw [hvid, hid])
  have hM : ∀ t' ∈ qVocabIds, (encCand H g h q ls t).marks t' = PS.marks base t' := by
    intro t' ht'
    rw [cand_marks_eq]; exact hMarks t' ht'
  have hpost := entriesF_item_gen hcf hM (hS_post hlast hcf hfr) ha ((encCand H g h q ls t).post.length - 1)
  have hlen : (encCand H g h q ls t).post.length - 1 + 2 = (encCand H g h q ls t).post.length + 1 := by
    have : 1 ≤ (encCand H g h q ls t).post.length := by
      rw [encCand_post, List.length_append]
      have := List.length_pos_of_mem heN
      omega
    omega
  rw [hlen] at hpost
  unfold keyContent
  have hv' : v.id = a.1.id := by rw [hvid, hid]
  simp only [Prod.mk.injEq]
  refine ⟨by rw [h1, hhome], by rw [h2, hty], by rw [h3, hlink], ?_⟩
  have hc : encKEs (canonEntries (entriesF g (PS.marks g.liveSet) (fun l => l.tx.start == v.tx.start)
      (g.length + 1) v.id v.type)) = encKEs (canonEntries a.2) := by rw [hcan]
  rw [cand_marks_eq]
  show encKEs (canonEntries (entriesF g (PS.marks g.liveSet) (fun l => l.tx.start == v.tx.start)
      (g.length + 1) v.id v.type)) = encKEs (canonEntries (entriesF (encCand H g h q ls t).post (PS.marks g.liveSet)
      (fun l => l.tx.start == t) ((encCand H g h q ls t).post.length + 1) e.id e.type))
  rw [hc, hid, hty]
  have hpost' : (entriesF (encCand H g h q ls t).post (PS.marks g.liveSet) (fun l => l.tx.start == t)
      ((encCand H g h q ls t).post.length + 1) a.1.id a.1.type).Perm a.2 := by
    have := hpost
    rw [cand_marks_eq] at this
    exact this
  exact (encKEs_canon_perm hpost').symm

end IdColl2

/-! ## Stage 3: `KeyHash` -/

section KeyHashHolds
variable {H : Bytes → Bytes} {g : Graph} {t : Timestamp} {h : Id} {q : Program} {ls : List Local}

theorem N_type_ne_card {e : Element} (he : e ∈ (encCand H g h q ls t).N) : e.type ≠ P.card :=
  shipped_ne (encCand_N_type he) P.card (by decide)

theorem markCard_P_eq (t' L : Id) :
    markCard (encCand H g h q ls t).P t' L = markCard g.liveSet t' L := by
  have hnil : ∀ pr : Element → Bool, (∀ e ∈ (encCand H g h q ls t).N, pr e = false) →
      (encCand H g h q ls t).P.find? pr = g.liveSet.find? pr := by
    intro pr hpr
    rw [encCand_P, List.find?_append]
    have : (encCand H g h q ls t).N.find? pr = none := List.find?_eq_none.2 fun e he hp => by
      rw [hpr e he] at hp; exact Bool.false_ne_true hp
    rw [this, Option.or_none]
  have h1 := hnil (fun e => e.type == P.key && e.link == some (t', .ref L)) (fun e he => by
    have : (e.type == P.key) = false := by simpa using N_type_ne_key he
    simp [this])
  have h2 : ∀ x, (encCand H g h q ls t).P.find? (fun e => e.type == P.card && e.subject? == some x) =
      g.liveSet.find? (fun e => e.type == P.card && e.subject? == some x) := fun x => hnil _ (fun e he => by
    have : (e.type == P.card) = false := by simpa using N_type_ne_card he
    simp [this])
  unfold markCard
  simp only [h1, h2]

theorem count_P (hw : WF H g) (hcf : CollisionFree H h q ls) (hfr : Fresh H g h q ls)
    {p : NewElement × List KeyEntry} (hp : p ∈ encodeItems H h q ls) {L : Id} (hL : L ∈ PS.marks base p.1.type) :
    ((encCand H g h q ls t).P.filter fun l => l.subject? == some p.1.id && l.type == L).length =
      (p.2.filter (·.type == L)).length := by
  have h1 := (hS_P (t := t) hw hcf hfr p hp (fun ty => ty == L)).length_eq
  simp only [List.length_map, Bool.true_and] at h1
  rw [h1, ← count_S hcf hp hL, filter_S (items_home p hp).2.2 (fun l => l.type == L)]

/-- `KeyHash` of a fresh encoding's candidate. -/
theorem keyHash_holds (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hcf : CollisionFree H h q ls)
    (hfr : Fresh H g h q ls) (hcfi : CollisionFreeIn H g h q ls)
    (hMarks : ∀ x ∈ qVocabIds, PS.marks g.liveSet x = PS.marks base x)
    (hCard : ∀ x ∈ qVocabIds, ∀ L, markCard g.liveSet x L = markCard base x L) :
    Rules.KeyHash (encCand H g h q ls t) := by
  intro e he
  have heN := (List.mem_filter.1 he).1
  obtain ⟨a, ha, hid, hhome, hty, hlink⟩ := N_item heN
  have hv := N_valid heN
  have ok := items_ok a ha
  have hP3 := P_length (H := H) (g := g) (h := h) (q := q) (ls := ls) (t := t) hb
  have hn : (encCand H g h q ls t).P.length + 1 = ((encCand H g h q ls t).P.length - 1) + 2 := by omega
  have hMP : ∀ x ∈ qVocabIds, PS.marks (encCand H g h q ls t).P x = PS.marks base x := fun x hx => by
    rw [marks_post_eq]; exact hMarks x hx
  have hCP : ∀ L, markCard (encCand H g h q ls t).P a.1.type L = markCard base a.1.type L := fun L => by
    rw [markCard_P_eq]; exact hCard _ (items_shipped a ha) L
  have hsh := items_shipped a ha
  have hMall : ∀ x ∈ qVocabIds, PS.marks (encCand H g h q ls t).P x = PS.marks base x := hMP
  have hgen := fun {p : NewElement × List KeyEntry} (hp : p ∈ encodeItems H h q ls) (n : Nat) =>
    entriesF_item_gen hcf (S := (encCand H g h q ls t).P) (sel := fun _ => true)
      (M := PS.marks (encCand H g h q ls t).P) hMall (hS_P (t := t) hw hcf hfr) hp n
  obtain ⟨eid, ehome, etype, elink, evalid, etx⟩ := e
  simp only at hid hhome hty hlink hv
  subst hid hhome hty hlink hv
  have hcnt : ((PS.marks (encCand H g h q ls t).P a.1.type).all fun L =>
      let n := ((encCand H g h q ls t).P.filter fun l => l.subject? == some a.1.id && l.type == L).length
      let (lo, hi) := markCard (encCand H g h q ls t).P a.1.type L
      decide (lo ≤ n) && match hi with | some h => decide (n ≤ h) | none => true) = true := by
    rw [List.all_eq_true]
    intro L hL
    rw [hMP _ hsh] at hL
    have e1 := count_P (t := t) hw hcf hfr ha hL
    simp only [hCP, e1]
    obtain ⟨c1, c2⟩ := ok.2.2.2.2.2 L hL
    revert c1 c2
    rcases markCard base a.1.type L with ⟨lo, _ | hi⟩ <;> simp <;> exact fun a b => ⟨a, b⟩
  unfold Rules.keyHashOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, hcnt⟩, ?_⟩
  · cases hl : a.1.link with
    | none => simp only [hl]
    | some pr =>
      have hk := item_isKeyLink (t := t) (e := ⟨a.1.id, a.1.home, a.1.type, some pr, Interval.always, etx⟩) hb hcf hcfi ha
        (by simp [hl]) rfl (by rw [hl]; simp)
      simp [hl, hk]
  · rcases items_struct a ha with ⟨nd, hnd, rfl⟩ | ⟨p, hp, k, hk, rfl⟩
    · have hE := hgen ha ((encCand H g h q ls t).P.length - 1)
      rw [← hn] at hE
      have hne : PS.marks (encCand H g h q ls t).P (atomOf H h nd).type ≠ [] := by
        rw [hMP _ hsh]; exact items_atom_marks ha (a := (atomOf H h nd, nd.2)) rfl
      dsimp only
      have hat : (atomOf H h nd).link.isNone = true := by simp [atomOf]
      have hne' : (!(PS.marks (encCand H g h q ls t).P (atomOf H h nd).type).isEmpty) = true := by
        cases hm : PS.marks (encCand H g h q ls t).P (atomOf H h nd).type with
        | nil => exact absurd hm hne
        | cons _ _ => rfl
      rw [if_pos ⟨hat, hne'⟩]
      simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq]
      exact contentId_perm_any H h nd.1 hE.symm
    · have hc := items_kids p hp k hk
      have hE := hgen hc ((encCand H g h q ls t).P.length - 1)
      rw [← hn] at hE
      have hkok := ((items_ok p hp).2.2.2.2.1 k hk).2
      have hkey := item_isKeyLink (t := t) (e := ⟨(linkOf H h p.1.id k).id, (linkOf H h p.1.id k).home,
        (linkOf H h p.1.id k).type, (linkOf H h p.1.id k).link, Interval.always, etx⟩) hb hcf hcfi hc rfl rfl
        (by simp [linkOf])
      obtain ⟨se, hf, hh, -, -⟩ := find_item (t := t) hcf hcfi hp
      dsimp only
      simp only [linkOf] at hkey hE ⊢
      simp only [Element.isAtom, Option.isNone_some, Bool.false_eq_true, false_and, ite_false, hkey, ite_true,
        hf, hh, (items_home p hp).1, beq_self_eq_true, Bool.true_and, Element.object?, Option.map_some,
        Option.getD_some]
      have hsub : entriesF (encCand H g h q ls t).P (PS.marks (encCand H g h q ls t).P) (fun _ => true)
          ((encCand H g h q ls t).P.length + 1) (keyLinkId H p.1.id k) k.type = k.subs := by
        obtain ⟨-, -, ⟨h1, -⟩ | ⟨m, h1, -⟩⟩ := hkok
        · rw [h1] at hE ⊢; exact (List.Perm.nil_eq hE.symm).symm
        · rw [h1] at hE ⊢; exact List.perm_singleton.1 hE
      unfold keyEntryOf
      simp only [Element.object?, Option.map_some, Option.getD_some, hsub]
      obtain ⟨kt, ko, ks⟩ := k
      exact beq_self_eq_true _

end KeyHashHolds


/-! ## `encode_commits` -/

section EncodeCommits
variable {H : Bytes → Bytes} {g : Graph} {h : Id} {q : Program} {ls : List Local}

-- @tg: implements:: [[openspec:query-codec#Encoded programs commit]]
-- @tg: verifies:: [[openspec:query-codec#Encoded programs commit]] {level: proof}
/-- Committing the encoding of a new program (no id of it is live) to a well-formed graph that
holds the vocabulary, a live library that is a Context, and every non-local Element the program
names, succeeds. The hypotheses beyond `Good`, `CollisionFree(In)`, `WF`, `liveLibrary` and
`refsLive` are the facts about `g` that every graph reached by commits has and `WF g` alone does
not give: `hMem` and `hMarks`, `hCard` (the shipped `q:` types are not Membership types and carry
only their shipped key marks and cardinalities), `hctx` and `hreach` (the library is a Context
whose home chain reaches Root), `hloc` (the locals' Values are in bounds), `hlen` (a clause's
arguments and body have fewer than `2^32` elements) and `Fresh` (no id of the program is live). -/
theorem encode_commits {clock : Timestamp}
    (hgood : Good H h ls q) (hcf : CollisionFree H h q ls) (hcfi : CollisionFreeIn H g h q ls)
    (hw : WF H g) (hb : ∀ e ∈ base, e ∈ g) (hlib : liveLibrary g h) (hrefs : refsLive g H h ls q)
    (hfr : Fresh H g h q ls)
    (hMem : ∀ x ∈ qVocabIds, PS.isMembershipType g.liveSet x = false)
    (hMarks : ∀ x ∈ qVocabIds, PS.marks g.liveSet x = PS.marks base x)
    (hCard : ∀ x ∈ qVocabIds, ∀ L, markCard g.liveSet x L = markCard base x L)
    (hctx : PS.isContext g.liveSet h = true) (hreach : homeReach g.liveSet g.liveSet.length h = true)
    (hloc : ∀ l ∈ ls, VC (localNs l))
    (hlen : ∀ c ∈ q.clauses, u32Ok (c.args.length + 1) = true ∧ u32Ok (c.body.length + 1) = true) :
    ∃ g' r, commit H g (asserts (encode H h q ls)) clock = .ok (g', r) := by
  have hE : Encodable H h ls q := hgood.2.1
  have hlast : g.lastTx < txTime g clock := by unfold txTime; omega
  have hn : u32Ok q.clauses.length = true := by
    have := hE
    unfold Encodable isEncodable at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  have hvc : VC (encodeNodes H h q ls) := encodeNodes_vc q ls hn (encodable_vc hE hlen) hloc
  refine commit_ok_of_hold clock (allHold_of_stage3 hw (txTime g clock) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact malformed_holds hw hlib hE hvc hMem
  · exact danglingRef_holds hw hb hrefs hlib hcf hcfi
  · exact idKind_holds hb hcf hcfi
  · exact layer_holds hw hb hcf hcfi
  · exact metaShape_holds hw hb hMem
  · exact home_holds hctx hreach
  · exact containment_holds hw hb hrefs hlast hcf hcfi
  · exact keyHash_holds hw hb hcf hfr hcfi hMarks hCard
  · exact keyStable_holds hcf hfr
  · exact idCollision_holds hlast hcf hfr hcfi hMarks
  · exact duplicateId_holds hcf hfr
  · exact noUpdate_holds hcfi

end EncodeCommits
