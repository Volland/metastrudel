import Metastrudel.Check.LedgerTyping

/-!
# A commit that keeps a Frame keeps the obligations of an unaffected Context

Task 3.2 of `prove-checker-invariants`. A Frame holds the whole Schema Layer, so a commit that
leaves the Frame of an obligation as it was touches no `sub_of`, `refines`, predicate or mode Link
(`RelSame`). A Context that is not affected keeps its Members, rule table and Bindings. Typing and
the obligations are read from these alone.
-/
namespace Metastrudel
namespace Check
namespace OK

open Typing Typing.Aff

/-! ## The Links typing reads are in the Schema Layer -/

/-- The link types that typing and the predicates read. -/
def relTypes : List Id :=
  [P.sub_of, P.refines, P.min_value, P.max_value, P.one_of, P.length, P.pattern, extLinkType]

/-- `e` is in the Meta or the Schema Layer. -/
def sch (S : List Element) (e : Element) : Bool :=
  match layer S e with | some .meta_ => true | some .schema => true | _ => false

/-- The Links of `relTypes` and the Links on them are in the Schema Layer (or in Meta). -/
structure RelLayer (S : List Element) : Prop where
  u : Uniq S
  rel : ∀ e ∈ S, e.link.isSome = true → e.type ∈ relTypes → sch S e = true
  on : ∀ e ∈ S, ∀ l ∈ S, ∀ o, e.link = some (l.id, o) → sch S l = true → sch S e = true

theorem layer_of_meta {S : List Element} {b : Element} (hm : isMetaId b.id = true) : layer S b = some .meta_ := by
  unfold layer
  rw [layerF.eq_2]
  simp [hm]

theorem layer_link {S : List Element} (hu : Uniq S) {e se : Element} (he : e ∈ S) (hs : se ∈ S) {o : Term}
    (hl : e.link = some (se.id, o)) (hm : isMetaId e.id = false) {y : Layer} (h : layer S se = some y) :
    layer S e = some y := by
  have hf : PS.find S se.id = some se := (find_iff hu).2 ⟨hs, rfl⟩
  have : layerF S (S.length + 1 + 1) e = some y := by
    rw [layerF.eq_2]
    simp only [hm, Bool.false_eq_true, ite_false, hl, hf]
    exact h
  exact Walk.layerF_fuel he this

theorem sch_link {S : List Element} (hu : Uniq S) {e se : Element} (he : e ∈ S) (hs : se ∈ S) {o : Term}
    (hl : e.link = some (se.id, o)) (h : sch S se = true) : sch S e = true := by
  cases hm : isMetaId e.id with
  | true => unfold sch; rw [layer_of_meta hm]
  | false =>
    unfold sch at h ⊢
    cases hy : layer S se with
    | none => rw [hy] at h; cases h
    | some y => rw [layer_link hu he hs hl hm hy]; rw [hy] at h; exact h

theorem relLayer_of_wf {H : Bytes → Bytes} {g : Graph} (hw : WF H g) : RelLayer g.liveSet := by
  have hu : Uniq g.liveSet := uniq_liveSet hw
  refine ⟨hu, fun e he hls hty => ?_, fun e he l hl o hlk h => sch_link hu he hl hlk h⟩
  obtain ⟨⟨s, o⟩, hl⟩ := Option.isSome_iff_exists.1 hls
  cases hm : isMetaId e.id with
  | true => unfold sch; rw [layer_of_meta hm]
  | false =>
    have h := hw.2.2.1 e he
    simp only [wfEl, Bool.and_eq_true] at h
    have hnp : isPreludeId e.id = false := by
      unfold isMetaId at hm
      simp only [Bool.or_eq_false_iff] at hm
      first | exact hm.1 | exact hm.2 | exact hm.1.1
    have h' := h.2
    rw [hnp, Bool.false_or] at h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    have hsh := h'.1.1.2
    have hns : needsShape g.liveSet e = true := by
      unfold needsShape
      have : preludeLinkTypes.contains e.type = true := by
        revert hty; generalize e.type = t; intro hty
        simp only [relTypes, List.mem_cons, List.not_mem_nil, or_false] at hty
        rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [this, Bool.true_or, Bool.true_or, Bool.and_true]; simp [Element.isLink, hl]
    have hsk := hsh hns
    have hT : PS.isType g.liveSet s = true := by
      unfold shapeOk at hsk
      rw [hl] at hsk
      simp only [relTypes, List.mem_cons, List.not_mem_nil, or_false] at hty
      rcases hty with h | h | h | h | h | h | h | h <;> rw [h] at hsk <;>
        simp (config := {decide := true}) at hsk <;>
        first
          | exact hsk.1
          | (unfold PS.isType; rw [hsk.1]; rfl)
    obtain ⟨se, hse, rfl⟩ := Proper.isType_mem hT
    have hf : PS.find g.liveSet se.id = some se := (find_iff hu).2 ⟨hse, rfl⟩
    have hst : se.type ∈ [P.Type_, P.LinkType, P.Role, P.Attribute, P.Parameter] := by
      simp only [PS.isType, PS.isAtomType, PS.isLinkType, PS.typeIs, PS.typeIn, PS.typeOf, hf, Option.map_some,
        Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, Option.some.injEq] at hT
      rcases hT with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    refine sch_link hu he hse hl ?_
    cases hms : isMetaId se.id with
    | true => unfold sch; rw [layer_of_meta hms]
    | false =>
      have hat : se.link = none := by
        cases hsl : se.link with
        | none => rfl
        | some q =>
          exfalso
          have h1 := hw.2.2.1 se hse
          simp only [wfEl, Bool.and_eq_true] at h1
          have h2 := h1.1.1.1.2
          unfold layerOk at h2
          split at h2
          · cases h2
          · simp only [Bool.and_eq_true, Element.isAtom, hsl, Option.isNone_some, Bool.false_eq_true, ite_false] at h2
            have hty := h2.1
            have pre : ∀ p ∈ prelude, PS.find g.liveSet p.id = some p := fun p hp =>
              (find_iff hu).2 ⟨List.mem_filter.2 ⟨hw.1 p hp, prelude_live p hp⟩, rfl⟩
            have : ∀ t ∈ [P.Type_, P.LinkType, P.Role, P.Attribute, P.Parameter],
                ∃ p ∈ prelude, p.id = t ∧ p.type = P.Type_ := by decide
            obtain ⟨p, hp, hpi, hpt⟩ := this _ hst
            simp only [PS.isLinkType, PS.typeIn, PS.typeOf, ← hpi, pre p hp, Option.map_some, hpt] at hty
            exact absurd hty (by decide)
      unfold sch layer
      rw [layerF.eq_2]
      have : schemaTypes.contains se.type = true := by
        revert hst; generalize se.type = t; revert t; decide
      simp only [hms, Bool.false_eq_true, ite_false, hat, this, ite_true]

/-! ## Equal Frames -/

theorem twin_of_frame {g g' : Graph} {o : Obligation} (h : frame g o = frame g' o) {e : Element}
    (he : e ∈ g.liveSet) (hs : sch g.liveSet e = true) :
    ∃ e' ∈ g'.liveSet, FrameEl.ofElement e' = FrameEl.ofElement e := by
  have h1 : FrameEl.ofElement e ∈ frame g o := by
    rw [LF.frame_def]
    refine (List.mergeSort_perm _ _).mem_iff.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨he, ?_⟩))
    change (sch g.liveSet e || _ || _ || _) = true
    rw [hs]; rfl
  rw [h, LF.frame_def] at h1
  obtain ⟨e', he', hq⟩ := List.mem_map.1 ((List.mergeSort_perm _ _).mem_iff.1 h1)
  exact ⟨e', (List.mem_filter.1 he').1, hq⟩

/-- Every Schema or Meta Element of `A` is in `B`, up to its transaction interval. -/
def Twin (A B : List Element) : Prop :=
  ∀ e ∈ A, sch A e = true → ∃ e' ∈ B, FrameEl.ofElement e' = FrameEl.ofElement e

theorem of_eq {e e' : Element} (h : FrameEl.ofElement e' = FrameEl.ofElement e) :
    e'.id = e.id ∧ e'.type = e.type ∧ e'.link = e.link := by
  simp only [FrameEl.ofElement, FrameEl.mk.injEq] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

section Same
variable {A B : List Element}

theorem Twin.rel (T : Twin A B) (LA : RelLayer A) {e : Element} (he : e ∈ A) (hl : e.link.isSome = true)
    (ht : e.type ∈ relTypes) : ∃ e' ∈ B, e'.id = e.id ∧ e'.type = e.type ∧ e'.link = e.link := by
  obtain ⟨e', he', h⟩ := T e he (LA.rel e he hl ht)
  exact ⟨e', he', of_eq h⟩

theorem Twin.sub (T : Twin A B) (LA : RelLayer A) {p : Id × Id} (h : p ∈ PS.subOfEdges A) : p ∈ PS.subOfEdges B := by
  obtain ⟨a, b⟩ := p
  obtain ⟨e, he, hty, hl⟩ := Proper.mem_subOfEdges.1 h
  obtain ⟨e', he', -, h2, h3⟩ := T.rel LA he (by simp [hl]) (by rw [hty]; decide)
  exact Proper.mem_subOfEdges.2 ⟨e', he', h2.trans hty, h3.trans hl⟩

theorem Twin.ref (T : Twin A B) (LA : RelLayer A) {p : Id × Id} (h : p ∈ refinesEdges A) : p ∈ refinesEdges B := by
  rw [refinesEdges_eq] at h ⊢
  obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 h
  have hty : e.type = P.refines := by
    refine Classical.byContradiction fun hn => ?_
    simp [refinesFn, hn] at hf
  obtain ⟨-, hl⟩ := ordFn_some (.inr hf)
  obtain ⟨e', he', -, h2, h3⟩ := T.rel LA he (by simp [hl]) (by rw [hty]; decide)
  refine List.mem_filterMap.2 ⟨e', he', ?_⟩
  unfold refinesFn at hf ⊢
  rw [h2, h3]; exact hf

/-- The mode, read off the Frame Elements. -/
def modeF : List FrameEl → ExtMode
  | [f] => (modeAt (f.link.map (·.2))).getD (.commit 0)
  | _ => .commit 0

theorem modeOf_eq (S : List Element) (x : Id) : Typing.modeOf S x =
    modeF ((S.filter fun e => e.type == modeLinkType && e.subject? == some x).map FrameEl.ofElement) := by
  unfold Typing.modeOf
  generalize S.filter _ = l
  cases l with
  | nil => rfl
  | cons a l => cases l with
    | nil => rfl
    | cons b l => rfl

theorem modeF_perm {l l' : List FrameEl} (h : l.Perm l') : modeF l = modeF l' := by
  have hn := h.length_eq
  match l, l', hn, h with
  | [], [], _, _ => rfl
  | [a], [b], _, h => rw [List.singleton_perm_singleton.1 h]
  | _ :: _ :: _, _ :: _ :: _, _, _ => rfl

theorem modeOf_same (T : Twin A B) (T' : Twin B A) (LA : RelLayer A) (LB : RelLayer B) {l l' : Element}
    (hl : l ∈ A) (hl' : l' ∈ B) (hid : l'.id = l.id) (hs : sch A l = true) (hs' : sch B l' = true) :
    Typing.modeOf A l.id = Typing.modeOf B l.id := by
  rw [modeOf_eq, modeOf_eq]
  have nd : ∀ {S : List Element} (q : Element → Bool), Uniq S → ((S.filter q).map FrameEl.ofElement).Nodup := by
    intro S q hu
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.Pairwise.filter q hu).imp fun h heq => h (congrArg FrameEl.id heq)
  have sub : ∀ {S S' : List Element} {k : Element}, Twin S S' → RelLayer S → k ∈ S → k.id = l.id → sch S k = true →
      ∀ f, f ∈ (S.filter fun e => e.type == modeLinkType && e.subject? == some l.id).map FrameEl.ofElement →
        f ∈ (S'.filter fun e => e.type == modeLinkType && e.subject? == some l.id).map FrameEl.ofElement := by
    intro S S' k T L hk hkid hks f hf
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hm, hq⟩ := List.mem_filter.1 hm
    have hq' := hq
    simp only [Bool.and_eq_true, beq_iff_eq, Element.subject?, Option.map_eq_some_iff] at hq'
    obtain ⟨-, ⟨s, o⟩, hlk, hs⟩ := hq'
    simp only at hs
    obtain ⟨m', hm', he⟩ := T m hm (L.on m hm k hk o (by rw [hlk, hs, hkid]) hks)
    obtain ⟨-, h2, h3⟩ := of_eq he
    refine List.mem_map.2 ⟨m', List.mem_filter.2 ⟨hm', ?_⟩, he⟩
    rw [h2, Element.subject?, h3]; exact hq
  exact modeF_perm ((List.perm_ext_iff_of_nodup (nd _ LA.u) (nd _ LB.u)).2 fun f =>
    ⟨sub T LA hl rfl hs f, sub T' LB hl' hid hs' f⟩)

theorem Twin.preds (T : Twin A B) (T' : Twin B A) (LA : RelLayer A) (LB : RelLayer B) {r : Id} {q : Pred}
    (h : q ∈ preds A r) : q ∈ preds B r := by
  rw [mem_preds] at h ⊢
  obtain ⟨e, he, hf⟩ := h
  have hty : e.type ∈ relTypes := by
    have := (AffProof.predOf_link hf).1
    revert this; generalize e.type = t; intro ht
    simp only [isPredLinkType, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at ht
    rcases ht with ht | rfl
    · revert t; decide
    · decide
  have hls : e.link.isSome = true := by
    cases hl : e.link with
    | none => simp [predOf, hl] at hf
    | some _ => rfl
  obtain ⟨e', he', h1, h2, h3⟩ := T.rel LA he hls hty
  refine ⟨e', he', ?_⟩
  have hm := modeOf_same T T' LA LB he he' h1 (LA.rel e he hls hty)
    (LB.rel e' he' (by rw [h3]; exact hls) (by rw [h2]; exact hty))
  unfold predOf at hf ⊢
  rw [h1, h2, h3, ← hm]; exact hf

/-- What typing in `M` reads is the same in `A` and `B`. -/
structure Read (A B : List Element) (M : Id) : Prop where
  sub : ∀ p, p ∈ PS.subOfEdges A ↔ p ∈ PS.subOfEdges B
  ref : ∀ p, p ∈ refinesEdges A ↔ p ∈ refinesEdges B
  bind : ∀ p, p ∈ bindEdges A M ↔ p ∈ bindEdges B M
  preds : ∀ r q, q ∈ preds A r ↔ q ∈ preds B r

variable {M : Id} (R : Read A B M)
include R

theorem Read.bases (r b : Id) : b ∈ bases A r ↔ b ∈ bases B r := by rw [mem_bases, mem_bases]; exact R.ref _

theorem Read.bases_nil (r : Id) : Typing.bases A r = [] ↔ Typing.bases B r = [] := by
  simp only [List.eq_nil_iff_forall_not_mem]; exact forall_congr' fun b => not_congr (R.bases r b)

theorem Read.atom (r : Id) : refinedAtomB A r = refinedAtomB B r := refinedAtomB_congr fun z _ => R.bases z

theorem Read.reach {a b : Id} (h : reachesRefines A a b) : reachesRefines B a b :=
  Reach.mono (fun p => (R.ref p).1) h

theorem Read.edges {a b : Id} (h : Reach (typeEdges A M) a b) : Reach (typeEdges B M) a b := by
  refine Reach.mono (fun p hp => ?_) h
  rcases List.mem_append.1 hp with hp | hp
  · exact List.mem_append_left _ ((R.sub p).1 hp)
  · exact List.mem_append_right _ ((R.bind p).1 hp)

theorem Read.typed {k : Id} {t : Term} {T : Id} (hx : ∀ x, t = .ref x → PS.find A x = PS.find B x)
    (h : Typed holdsAll A M k t T) : Typed holdsAll B M k t T := by
  induction h with
  | declared hf hr => exact .declared (hx _ rfl ▸ hf) (R.atom _ ▸ hr)
  | baseEl hf hr hrb hb => exact .baseEl (hx _ rfl ▸ hf) (R.atom _ ▸ hr) (R.reach hrb) ((R.bases_nil _).1 hb)
  | refinedEl hf hr ha _ _ ih =>
    exact .refinedEl (hx _ rfl ▸ hf) (R.reach hr) (R.atom _ ▸ ha) (fun b hb => ih b ((R.bases _ b).2 hb) hx)
      (fun _ _ => rfl)
  | sub _ he ih => exact .sub (ih hx) ((R.sub _).1 he)
  | bound _ hb ih => exact .bound (ih hx) (mem_bindEdges.1 ((R.bind _).1 (mem_bindEdges.2 hb)))
  | prim => exact .prim
  | @refined v r hb hna _ hp ih =>
    refine .refined (fun h => hb ((R.bases_nil _).2 h)) (R.atom _ ▸ hna) (fun b hb => ih b ((R.bases _ b).2 hb) hx) ?_
    have ho : ∀ w, w ∈ oneOfs A r ↔ w ∈ oneOfs B r := fun w => by rw [mem_oneOfs, mem_oneOfs]; exact R.preds r _
    refine ⟨fun p hpm => hp.1 p ((R.preds r p).2 hpm), ?_⟩
    rcases hp.2 with h0 | h0
    · left; rw [List.eq_nil_iff_forall_not_mem]; intro w hw
      rw [← ho, h0] at hw; cases hw
    · right; exact (ho _).1 h0

theorem Read.elObl {x r : Id} {o : Obligation} (h : o ∈ elementObligations A M x r) : o ∈ elementObligations B M x r := by
  simp only [elementObligations, List.mem_filterMap] at h ⊢
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, (R.preds r p).1 hp, h⟩

theorem Read.termObl {k T : Id} {t : Term} (hx : ∀ x, t = .ref x → PS.find A x = PS.find B x) {o : Obligation}
    (h : o ∈ termObligations A M k t T) : o ∈ termObligations B M k t T := by
  cases t with
  | val v =>
    have ht : ∀ {y}, y ∈ valTypes holdsAll A M k v → y ∈ valTypes holdsAll B M k v := fun {y} hy =>
      (typed_complete (R.typed hx (valTypesF_sound _ _ hy))).2 v rfl
    simp only [termObligations, List.mem_flatMap, List.mem_filter, List.mem_filterMap, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true, List.contains_iff_mem, mem_reachRefines,
      mem_typeReach] at h ⊢
    obtain ⟨r, ⟨h1, h2, s, ⟨h3, h4⟩, h5⟩, p, hp, h6⟩ := h
    exact ⟨r, ⟨ht h1, fun h => h2 ((R.bases_nil _).2 h), s, ⟨ht h3, R.edges h4⟩, R.reach h5⟩, p, (R.preds r p).1 hp, h6⟩
  | ref x =>
    simp only [termObligations] at h ⊢
    rw [← hx x rfl]
    cases hf : PS.find A x with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      have ht : ∀ {y}, y ∈ elemTypes holdsAll A M x e.type → y ∈ elemTypes holdsAll B M x e.type := by
        intro y hy
        obtain ⟨e', hf', hm⟩ := (typed_complete (R.typed (k := k) hx (elemTypesF_sound hf _ _ hy))).1 x rfl
        rw [← hx x rfl, hf] at hf'; cases hf'; exact hm
      simp only [List.mem_flatMap, List.mem_filter, Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem,
        mem_reachRefines, mem_typeReach] at h ⊢
      obtain ⟨r, ⟨h1, h2, s, ⟨h3, h4⟩, h5⟩, h6⟩ := h
      exact ⟨r, ⟨ht h1, R.atom r ▸ h2, s, ⟨ht h3, R.edges h4⟩, R.reach h5⟩, R.elObl h6⟩

end Same

/-! ## An unaffected Context -/

theorem kept {c : Cand} (K : Proper c) {m : Id} (hm : m ∉ affected c) (LG : RelLayer c.G) (LP : RelLayer c.P)
    {o : Obligation} (hfr : frame c.g o = frame c.post o) (ho : o ∈ contextObligations c.P m) :
    o ∈ contextObligations c.G m := by
  have T : Twin c.P c.G := fun e he hs => twin_of_frame hfr.symm he hs
  have T' : Twin c.G c.P := fun e he hs => twin_of_frame hfr he hs
  have H := K.tabHyp hm
  have R : Read c.P c.G m := ⟨fun _ => ⟨T.sub LP, T'.sub LG⟩, fun _ => ⟨T.ref LP, T'.ref LG⟩,
    fun _ => H.bindEdges_iff.symm, fun _ _ => ⟨T.preds T' LP LG, T'.preds T LG LP⟩⟩
  -- a Member after is an untouched Element of the graph before
  have mem : ∀ e ∈ c.P, memberB c.P m e.id = true → e ∈ c.G ∧ memberB c.G m e.id = true := by
    intro e he hme
    refine ⟨(K.frame.pg e he).resolve_right fun ht => ?_, by rw [K.hMem' hm]; exact hme⟩
    rw [(K.hMemT' hm e ht).2] at hme; cases hme
  simp only [contextObligations, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at ho ⊢
  refine ho.imp ?_ ?_
  · rintro ⟨⟨l, r⟩, hp, ho⟩
    simp only [linkRulePairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨l0, hl, r0, hr, rfl, rfl⟩ := hp
    obtain ⟨hlP, hll, hlm⟩ := mem_memberLinks.1 hl
    obtain ⟨hlG, hlm'⟩ := mem l0 hlP hlm
    refine ⟨(l0, r0), ?_, ?_⟩
    · simp only [linkRulePairs, List.mem_flatMap, List.mem_map]
      exact ⟨l0, mem_memberLinks.2 ⟨hlG, hll, hlm'⟩, r0, H.table_rules.2 hr, rfl⟩
    · cases hlk : l0.link with
      | none => simp only [hlk] at ho; cases ho
      | some q =>
        obtain ⟨s, ob⟩ := q
        have hsv := (K.survOk l0 hlG hlP).2.2 s ob hlk
        have hds : PS.descends c.G l0.type r0.lt = PS.descends c.P l0.type r0.lt := by
          apply Bool.eq_iff_iff.2
          rw [descends_iff, descends_iff]
          exact ⟨Reach.mono fun p => (R.sub p).2, Reach.mono fun p => (R.sub p).1⟩
        simp only [hlk, hds] at ho ⊢
        split at ho
        · rename_i hd
          rw [ite_eq_left hd]
          rw [List.mem_append] at ho ⊢
          refine ho.imp ?_ ?_
          · intro ho
            split at ho
            · exact R.termObl (fun x hx => by cases hx; exact (K.frame.find_eq hsv.1).symm) ho
            · cases ho
          · intro ho
            split at ho
            · exact R.termObl (fun x hx => (K.frame.find_eq (hsv.2 x hx)).symm) ho
            · cases ho
        · cases ho
  · intro ho
    simp only [memberObligations, List.mem_flatMap] at ho ⊢
    obtain ⟨x, hx, ho⟩ := ho
    obtain ⟨e, he, hme, rfl⟩ := mem_members.1 hx
    obtain ⟨heG, hme'⟩ := mem e he hme
    refine ⟨e.id, mem_members.2 ⟨e, heG, hme', rfl⟩, ?_⟩
    rw [K.find_P he] at ho
    rw [K.find_G heG]
    simp only at ho ⊢
    split at ho
    · rename_i ha
      rw [ite_eq_left (R.atom _ ▸ ha)]
      simp only [List.mem_flatMap, List.mem_filter, mem_reachRefines] at ho ⊢
      obtain ⟨r, ⟨h1, h2⟩, h3⟩ := ho
      exact ⟨r, ⟨R.reach h1, R.atom r ▸ h2⟩, R.elObl h3⟩
    · cases ho

end OK
end Check
end Metastrudel
