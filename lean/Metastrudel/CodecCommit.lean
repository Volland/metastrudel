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

set_option maxRecDepth 100000 in
theorem marks_shipped_check : (base.all fun e =>
    !(e.type == P.key) ||
    !(match e.link with | some (s, _) => qVocabIds.contains s | none => false) ||
    (match e.link with | some (_, .ref l) => qVocabIds.contains l | _ => true)) = true := by
  decide +kernel

/-- A key mark of a shipped `q:` type is a shipped type. -/
theorem marks_shipped {t m : Id} (ht : t ∈ qVocabIds) (hm : m ∈ PS.marks base t) : m ∈ qVocabIds := by
  unfold PS.marks at hm
  obtain ⟨e, he, hem⟩ := List.mem_filterMap.1 hm
  have hc := List.all_eq_true.1 marks_shipped_check e he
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
  have hs := NodeForm.shipped hn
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
    ∃ n ∈ ns, e.id = n.id ∧ e.home = n.home ∧ e.type = n.type ∧ e.link = n.link ∧ e.tx = ⟨t, none⟩ := by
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
    exact ⟨m, hx, rfl, rfl, rfl, rfl, rfl⟩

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
  obtain ⟨n, hn, -, -, hty, -, -⟩ := mem_N he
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
  obtain ⟨n, hn, h1, h2, h3, h4, -⟩ := mem_N he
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
  obtain ⟨n, -, -, -, -, -, htx⟩ := mem_N he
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
