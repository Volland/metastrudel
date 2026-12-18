import Metastrudel.Datalog.NoCall

/-!
# `answers_noCall_eq_eval`: slots and Matches

Task 2.4 of `add-reasoning-proofs`: binding one slot, and one Match, agree between the Datalog
evaluator (`DTerm.bindTo`, `matchEl`) and the query semantics (`Slot.agrees`, `matchesEl`).
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

/-- `σ'` gives every variable `σ` gives, the same Term. -/
def Sle (σ τ : Subst) : Prop := ∀ v t, σ v = some t → τ v = some t

theorem Sle.refl (σ : Subst) : Sle σ σ := fun _ _ h => h
theorem Sle.trans {σ τ ρ : Subst} (h1 : Sle σ τ) (h2 : Sle τ ρ) : Sle σ ρ := fun v t h => h2 v t (h1 v t h)

/-- `σ'` binds, beyond `σ`, only variables of `A`. -/
def Dom (σ σ' : Subst) (A : List Nat) : Prop := ∀ v, (σ' v).isSome = true → (σ v).isSome = true ∨ v ∈ A

theorem Dom.refl (σ : Subst) (A : List Nat) : Dom σ σ A := fun _ hv => Or.inl hv
theorem Dom.trans {σ σ1 σ2 : Subst} {A B : List Nat} (h1 : Dom σ σ1 A) (h2 : Dom σ1 σ2 B) :
    Dom σ σ2 (A ++ B) := by
  intro v hv
  rcases h2 v hv with h | h
  · rcases h1 v h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (List.mem_append.2 (Or.inl h'))
  · exact Or.inr (List.mem_append.2 (Or.inr h))
theorem Dom.mono {σ σ' : Subst} {A B : List Nat} (h : Dom σ σ' A) (hs : ∀ v ∈ A, v ∈ B) : Dom σ σ' B :=
  fun v hv => (h v hv).imp_right (hs v)

/-- A lowered slot and the slot `ofSlot` gives for it: `here` is the run's scope. -/
inductive SlotMatch (sD : Scope) : DTerm → Eval.Slot → Prop
  | var (i : Nat) : SlotMatch sD (.var i) (.var i)
  | ref (c : Id) : SlotMatch sD (.ref c) (.term (.ref c))
  | val (v : Value) : SlotMatch sD (.val v) (.term (.val v))
  | here (m : Id) : sD = .ctx m → SlotMatch sD .here (.term (.ref m))

theorem SlotMatch.get {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) (σ : Subst) :
    x.get sD σ = y.get σ := by
  cases h with
  | var i => rfl
  | ref c => rfl
  | val v => rfl
  | here m hs => subst hs; rfl

/-- Binding a slot gives an extension of `σ` that agrees. -/
theorem bind_sound {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) {σ σ1 : Subst} {t : Term}
    (hb : x.bindTo sD σ t = some σ1) :
    Sle σ σ1 ∧ y.agrees σ1 t = true ∧ Dom σ σ1 x.vars := by
  cases h with
  | var i =>
    simp only [DTerm.bindTo] at hb
    cases hσ : σ i with
    | none =>
      simp only [hσ, Option.some.injEq] at hb
      subst hb
      refine ⟨fun v u hv => ?_, ?_, fun v hv => ?_⟩
      · have : v ≠ i := fun e => by subst e; simp [hσ] at hv
        simp [Subst.set, this, hv]
      · simp [Eval.Slot.agrees, Subst.set]
      · by_cases hvi : v = i
        · right; simp [DTerm.vars, hvi]
        · left; simpa [Subst.set, hvi] using hv
    | some u =>
      simp only [hσ] at hb
      split at hb
      · rename_i heq
        simp only [Option.some.injEq] at hb
        subst hb
        exact ⟨Sle.refl _, by simp [Eval.Slot.agrees, hσ, heq], fun v hv => Or.inl hv⟩
      · cases hb
  | ref c =>
    simp only [DTerm.bindTo, DTerm.get] at hb
    by_cases heq : some (Term.ref c) = some t
    · simp only [heq, ite_true, Option.some.injEq] at hb
      subst hb
      simp only [Option.some.injEq] at heq
      exact ⟨Sle.refl _, by simp [Eval.Slot.agrees, heq], fun v hv => Or.inl hv⟩
    · simp [heq] at hb
  | val v =>
    simp only [DTerm.bindTo, DTerm.get] at hb
    by_cases heq : some (Term.val v) = some t
    · simp only [heq, ite_true, Option.some.injEq] at hb
      subst hb
      simp only [Option.some.injEq] at heq
      exact ⟨Sle.refl _, by simp [Eval.Slot.agrees, heq], fun v hv => Or.inl hv⟩
    · simp [heq] at hb
  | here m hs =>
    subst hs
    simp only [DTerm.bindTo, DTerm.get] at hb
    by_cases heq : some (Term.ref m) = some t
    · simp only [heq, ite_true, Option.some.injEq] at hb
      subst hb
      simp only [Option.some.injEq] at heq
      exact ⟨Sle.refl _, by simp [Eval.Slot.agrees, heq], fun v hv => Or.inl hv⟩
    · simp [heq] at hb

/-- Any extension that agrees is reached by binding the slot. -/
theorem bind_complete {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) {σ τ : Subst} {t : Term}
    (hle : Sle σ τ) (ha : y.agrees τ t = true) : ∃ σ1, x.bindTo sD σ t = some σ1 ∧ Sle σ σ1 ∧ Sle σ1 τ := by
  cases h with
  | var i =>
    simp only [Eval.Slot.agrees, beq_iff_eq] at ha
    cases hσ : σ i with
    | none =>
      refine ⟨σ.set i t, by simp [DTerm.bindTo, hσ], fun v u hv => ?_, fun v u hv => ?_⟩
      · have : v ≠ i := fun e => by subst e; simp [hσ] at hv
        simp [Subst.set, this, hv]
      · by_cases hvi : v = i
        · subst hvi; simp [Subst.set] at hv; subst hv; exact ha
        · simp [Subst.set, hvi] at hv; exact hle v u hv
    | some u =>
      have h1 := hle i u hσ
      rw [ha] at h1
      simp only [Option.some.injEq] at h1
      subst h1
      exact ⟨σ, by simp [DTerm.bindTo, hσ], Sle.refl _, hle⟩
  | ref c =>
    simp only [Eval.Slot.agrees, beq_iff_eq] at ha
    subst ha
    exact ⟨σ, by simp [DTerm.bindTo, DTerm.get], Sle.refl _, hle⟩
  | val v =>
    simp only [Eval.Slot.agrees, beq_iff_eq] at ha
    subst ha
    exact ⟨σ, by simp [DTerm.bindTo, DTerm.get], Sle.refl _, hle⟩
  | here m hs =>
    subst hs
    simp only [Eval.Slot.agrees, beq_iff_eq] at ha
    subst ha
    exact ⟨σ, by simp [DTerm.bindTo, DTerm.get], Sle.refl _, hle⟩

theorem agrees_mono {y : Eval.Slot} {σ τ : Subst} {t : Term} (hle : Sle σ τ) (ha : y.agrees σ t = true) :
    y.agrees τ t = true := by
  cases y with
  | var v => simp only [Eval.Slot.agrees, beq_iff_eq] at ha ⊢; exact hle v t ha
  | term u => exact ha
  | any => rfl

/-- Optional slots: `_` is no slot. -/
inductive OSlotMatch (sD : Scope) : Option DTerm → Eval.Slot → Prop
  | none : OSlotMatch sD none .any
  | some {x : DTerm} {y : Eval.Slot} : SlotMatch sD x y → OSlotMatch sD (some x) y

theorem optBind_sound {sD : Scope} {ox : Option DTerm} {y : Eval.Slot} (h : OSlotMatch sD ox y) {σ σ1 : Subst}
    {t : Term} (hb : optBind sD σ ox t = some σ1) :
    Sle σ σ1 ∧ y.agrees σ1 t = true ∧ Dom σ σ1 (optVars ox) := by
  cases h with
  | none =>
    simp only [optBind, Option.some.injEq] at hb
    subst hb
    exact ⟨Sle.refl _, rfl, Dom.refl _ _⟩
  | some hm => exact bind_sound hm hb

theorem optBind_complete {sD : Scope} {ox : Option DTerm} {y : Eval.Slot} (h : OSlotMatch sD ox y) {σ τ : Subst}
    {t : Term} (hle : Sle σ τ) (ha : y.agrees τ t = true) :
    ∃ σ1, optBind sD σ ox t = some σ1 ∧ Sle σ σ1 ∧ Sle σ1 τ := by
  cases h with
  | none => exact ⟨σ, rfl, Sle.refl _, hle⟩
  | some hm => exact bind_complete hm hle ha

/-- A lowered Match and the Match `ofMatch` gives for it. -/
structure MatchRel (sD : Scope) (dm : DMatch) (mm : Eval.Match) : Prop where
  id : OSlotMatch sD dm.id mm.id
  home : OSlotMatch sD dm.home mm.home
  ty : OSlotMatch sD dm.ty mm.type
  subject : OSlotMatch sD dm.subject mm.subject
  object : OSlotMatch sD dm.object mm.object
  sub : dm.withSubtypes = mm.withSubtypes
  shape : mm.shape = dm.shape.map Eval.ofShape
  scope : mm.scope = .all
  closure : dm.withSubtypes = true → dm.ty ≠ none

theorem shape_iff (dm : DMatch) (mm : Eval.Match) (h : mm.shape = dm.shape.map Eval.ofShape) (e : Element) :
    (match dm.shape with | none => true | some .atom => e.isAtom | some .link => e.isLink) =
    (match mm.shape with | none => true | some .atom => e.isAtom | some .link => e.isLink) := by
  rw [h]
  cases dm.shape with
  | none => rfl
  | some sh => cases sh <;> rfl

theorem OSlotMatch.isNone {sD : Scope} {o : Option DTerm} {y : Eval.Slot} (h : OSlotMatch sD o y) :
    o.isNone = (y == Eval.Slot.any) := by
  cases h with
  | none => rfl
  | some hm => cases hm <;> rfl

theorem SlotMatch.get_of_agrees {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) {σ : Subst}
    {t : Term} (ha : y.agrees σ t = true) : y.get σ = some t := by
  cases h with
  | var i => simpa [Eval.Slot.agrees, Eval.Slot.get] using ha
  | ref c => simp only [Eval.Slot.agrees, beq_iff_eq] at ha; simp [Eval.Slot.get, ha]
  | val v => simp only [Eval.Slot.agrees, beq_iff_eq] at ha; simp [Eval.Slot.get, ha]
  | here m _ => simp only [Eval.Slot.agrees, beq_iff_eq] at ha; simp [Eval.Slot.get, ha]

theorem type_sound {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) {V : List Element}
    {σd σ1 : Subst} {e : Element}
    (hm : σ1 ∈ (if dm.withSubtypes = true then
      (match dm.ty with
        | none => [σd]
        | some x => List.filterMap (fun t => DTerm.bindTo sD σd x (Term.ref t)) (PS.supers V e.type))
      else (optBind sD σd dm.ty (Term.ref e.type)).toList)) :
    Sle σd σ1 ∧ Eval.typeAgrees (V.map Eval.observe) σ1 mm e.type = true ∧ Dom σd σ1 (optVars dm.ty) := by
  by_cases hw : dm.withSubtypes = true
  · simp only [hw, ite_true] at hm
    have hw' : mm.withSubtypes = true := hr.sub ▸ hw
    cases hty : dm.ty with
    | none => exact absurd hty (hr.closure hw)
    | some x =>
      simp only [hty, List.mem_filterMap] at hm
      obtain ⟨t, ht, hb⟩ := hm
      have hom := hr.ty
      rw [hty] at hom
      cases hom with
      | some hsm =>
        obtain ⟨hle, hag, hdom⟩ := bind_sound hsm hb
        refine ⟨hle, ?_, by simpa [optVars, hty] using hdom⟩
        simp only [Eval.typeAgrees, hw', ite_true, hsm.get_of_agrees hag]
        simp only [PS.descends, List.contains_iff_mem, NoCallProof.supers_observe]
        exact ht
  · have hw0 : dm.withSubtypes = false := by simpa using hw
    simp only [hw0, Bool.false_eq_true, ite_false, Option.mem_toList, Option.mem_def] at hm
    obtain ⟨hle, hag, hdom⟩ := optBind_sound hr.ty hm
    refine ⟨hle, ?_, hdom⟩
    have hw' : mm.withSubtypes = false := hr.sub ▸ hw0
    simp only [Eval.typeAgrees, hw', Bool.false_eq_true, ite_false]
    exact hag

theorem observe_isAtom (e : Element) : (Eval.observe e).isAtom = e.isAtom := rfl
theorem observe_isLink (e : Element) : (Eval.observe e).isLink = e.isLink := rfl

/-- The conjuncts of `matchesEl`, for an Element of the view and a Match with no scope of its own. -/
theorem matchesEl_of {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) {V : List Element}
    {σ : Subst} {e : Element} (hscope : inScope V sD e.id = true)
    (hshape : (match dm.shape with | none => true | some .atom => e.isAtom | some .link => e.isLink) = true)
    (hid : mm.id.agrees σ (Term.ref e.id) = true) (hhome : mm.home.agrees σ (Term.ref e.home) = true)
    (hty : Eval.typeAgrees (V.map Eval.observe) σ mm e.type = true)
    (hlink : (match e.link with
      | none => (mm.subject == Eval.Slot.any && mm.object == Eval.Slot.any) = true
      | some (sub, ob) => (mm.subject.agrees σ (Term.ref sub) && mm.object.agrees σ ob) = true)) :
    Eval.matchesEl (V.map Eval.observe) (some sD) σ mm (Eval.observe e) = true := by
  have hsh := shape_iff dm mm hr.shape e
  unfold Eval.matchesEl
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, hid⟩, hhome⟩, hty⟩, ?_⟩
  · simp only [hr.scope, Eval.ScopeRef.resolve]
    rw [NoCallProof.inScope_observe]
    exact hscope
  · simp only [observe_isAtom, observe_isLink]
    exact hsh.symm.trans hshape
  · simp only [Eval.observe]
    cases hl : e.link with
    | none => simpa [hl] using hlink
    | some so =>
      obtain ⟨sub, ob⟩ := so
      simpa [hl] using hlink

/-- Soundness of one Element: if Datalog's `matchEl` gives `σ1`, the query semantics accepts it. -/
theorem matchEl_sound {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) {V : List Element}
    {σ σ1 : Subst} {e : Element} (hin : e ∈ factsV V sD dm) (hm : σ1 ∈ matchEl V sD σ dm e) :
    Sle σ σ1 ∧ Eval.matchesEl (V.map Eval.observe) (some sD) σ1 mm (Eval.observe e) = true ∧
      Dom σ σ1 dm.vars := by
  have hin' := hin
  simp only [factsV, List.mem_filter, Bool.and_eq_true] at hin'
  obtain ⟨_, hscope, hshape⟩ := hin'
  unfold matchEl at hm
  cases hl : e.link with
  | none =>
    simp only [hl] at hm
    cases ha : optBind sD σ dm.id (Term.ref e.id) with
    | none => simp [ha] at hm
    | some σa =>
      simp only [ha, bind, Option.bind] at hm
      cases hb : optBind sD σa dm.home (Term.ref e.home) with
      | none => simp [hb] at hm
      | some σb =>
        simp only [hb, Option.bind] at hm
        by_cases hnn : (dm.subject.isNone && dm.object.isNone) = true
        · simp only [hnn, Bool.and_self, ite_true] at hm
          · obtain ⟨hle3, hty, hd3⟩ := type_sound hr hm
            obtain ⟨h1, hid, hd1⟩ := optBind_sound hr.id ha
            obtain ⟨h2, hhome, hd2⟩ := optBind_sound hr.home hb
            have hle : Sle σ σ1 := (h1.trans h2).trans hle3
            refine ⟨hle, matchesEl_of hr hscope hshape ?_ ?_ hty ?_, ?_⟩
            · exact agrees_mono (h2.trans hle3) hid
            · exact agrees_mono hle3 hhome
            · simp only [hl]
              have hs := hr.subject.isNone
              have ho := hr.object.isNone
              simp only [Bool.and_eq_true] at hnn
              rw [hnn.1] at hs
              rw [hnn.2] at ho
              simp only [Bool.and_eq_true]
              exact ⟨hs.symm, ho.symm⟩
            · exact ((hd1.trans hd2).trans hd3).mono (fun v hv => by
                simp only [DMatch.vars, List.mem_append]
                simp only [List.mem_append] at hv
                rcases hv with (h | h) | h
                · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
                · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
                · exact Or.inl (Or.inl (Or.inr h)))
        · simp [hnn] at hm
  | some so =>
    obtain ⟨sub, ob⟩ := so
    simp only [hl] at hm
    cases ha : optBind sD σ dm.id (Term.ref e.id) with
    | none => simp [ha] at hm
    | some σa =>
      simp only [ha, bind, Option.bind] at hm
      cases hb : optBind sD σa dm.home (Term.ref e.home) with
      | none => simp [hb] at hm
      | some σb =>
        simp only [hb, Option.bind] at hm
        cases hc : optBind sD σb dm.subject (Term.ref sub) with
        | none => simp [hc] at hm
        | some σc =>
          simp only [hc, Option.bind] at hm
          cases hd : optBind sD σc dm.object ob with
          | none => simp [hd] at hm
          | some σd =>
            simp only [hd, Option.bind] at hm
            obtain ⟨hle5, hty, hd5⟩ := type_sound hr hm
            obtain ⟨h1, hid, hd1⟩ := optBind_sound hr.id ha
            obtain ⟨h2, hhome, hd2⟩ := optBind_sound hr.home hb
            obtain ⟨h3, hsub, hd3⟩ := optBind_sound hr.subject hc
            obtain ⟨h4, hob, hd4⟩ := optBind_sound hr.object hd
            have hle : Sle σ σ1 := ((((h1.trans h2).trans h3).trans h4)).trans hle5
            refine ⟨hle, matchesEl_of hr hscope hshape ?_ ?_ hty ?_, ?_⟩
            · exact agrees_mono ((h2.trans h3).trans (h4.trans hle5)) hid
            · exact agrees_mono ((h3.trans h4).trans hle5) hhome
            · simp only [hl, Bool.and_eq_true]
              exact ⟨agrees_mono (h4.trans hle5) hsub, agrees_mono hle5 hob⟩
            · exact ((((hd1.trans hd2).trans hd3).trans hd4).trans hd5).mono (fun v hv => by
                simp only [DMatch.vars, List.mem_append]
                simp only [List.mem_append] at hv
                rcases hv with ((((h | h) | h) | h) | h)
                · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
                · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
                · exact Or.inl (Or.inr h)
                · exact Or.inr h
                · exact Or.inl (Or.inl (Or.inr h)))

theorem SlotMatch.agrees_of_get {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) {σ : Subst}
    {t : Term} (hg : y.get σ = some t) : y.agrees σ t = true := by
  cases h with
  | var i => simpa [Eval.Slot.agrees, Eval.Slot.get] using hg
  | ref c => simp only [Eval.Slot.get, Option.some.injEq] at hg; simp [Eval.Slot.agrees, hg]
  | val v => simp only [Eval.Slot.get, Option.some.injEq] at hg; simp [Eval.Slot.agrees, hg]
  | here m _ => simp only [Eval.Slot.get, Option.some.injEq] at hg; simp [Eval.Slot.agrees, hg]

theorem type_complete {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) {V : List Element}
    {σd τ : Subst} {e : Element} (hle : Sle σd τ)
    (hty : Eval.typeAgrees (V.map Eval.observe) τ mm e.type = true) :
    ∃ σ1, σ1 ∈ (if dm.withSubtypes = true then
      (match dm.ty with
        | none => [σd]
        | some x => List.filterMap (fun t => DTerm.bindTo sD σd x (Term.ref t)) (PS.supers V e.type))
      else (optBind sD σd dm.ty (Term.ref e.type)).toList) ∧ Sle σd σ1 ∧ Sle σ1 τ := by
  by_cases hw : dm.withSubtypes = true
  · simp only [hw, ite_true]
    have hw' : mm.withSubtypes = true := hr.sub ▸ hw
    cases hty' : dm.ty with
    | none => exact absurd hty' (hr.closure hw)
    | some x =>
      have hom := hr.ty
      rw [hty'] at hom
      cases hom with
      | some hsm =>
        simp only [Eval.typeAgrees, hw', ite_true] at hty
        cases hg : mm.type.get τ with
        | none => simp [hg] at hty
        | some u =>
          cases u with
          | val v => simp [hg] at hty
          | ref t =>
            simp only [hg] at hty
            simp only [NoCallProof.supers_observe, PS.descends, List.contains_iff_mem] at hty
            obtain ⟨σ1, hb, h1, h2⟩ := bind_complete hsm hle (hsm.agrees_of_get hg)
            refine ⟨σ1, ?_, h1, h2⟩
            simp only [List.mem_filterMap]
            exact ⟨t, hty, hb⟩
  · have hw0 : dm.withSubtypes = false := by simpa using hw
    have hw' : mm.withSubtypes = false := hr.sub ▸ hw0
    simp only [Eval.typeAgrees, hw', Bool.false_eq_true, ite_false] at hty
    obtain ⟨σ1, hb, h1, h2⟩ := optBind_complete hr.ty hle hty
    refine ⟨σ1, ?_, h1, h2⟩
    simp only [hw0, Bool.false_eq_true, ite_false, hb, Option.toList, List.mem_singleton]

/-- Completeness of one Element. -/
theorem matchEl_complete {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) {V : List Element}
    {σ τ : Subst} {e : Element} (hin : e ∈ V) (hle : Sle σ τ)
    (hm : Eval.matchesEl (V.map Eval.observe) (some sD) τ mm (Eval.observe e) = true) :
    e ∈ factsV V sD dm ∧ ∃ σ1 ∈ matchEl V sD σ dm e, Sle σ σ1 ∧ Sle σ1 τ := by
  have hsh := shape_iff dm mm hr.shape e
  unfold Eval.matchesEl at hm
  simp only [Bool.and_eq_true, hr.scope, Eval.ScopeRef.resolve, NoCallProof.inScope_observe,
    observe_isAtom, observe_isLink] at hm
  obtain ⟨⟨⟨⟨⟨hscope, hshape⟩, hid⟩, hhome⟩, hty⟩, hlink⟩ := hm
  have hfacts : e ∈ factsV V sD dm := by
    simp only [factsV, List.mem_filter, Bool.and_eq_true]
    exact ⟨hin, hscope, hsh.trans hshape⟩
  refine ⟨hfacts, ?_⟩
  obtain ⟨σa, ha, h1, h1'⟩ := optBind_complete hr.id hle (by simpa [Eval.observe] using hid)
  obtain ⟨σb, hb, h2, h2'⟩ := optBind_complete hr.home h1' (by simpa [Eval.observe] using hhome)
  have hty' : Eval.typeAgrees (V.map Eval.observe) τ mm e.type = true := by simpa [Eval.observe] using hty
  unfold matchEl
  cases hl : e.link with
  | none =>
    simp only [Eval.observe, hl] at hlink
    simp only [Bool.and_eq_true, beq_iff_eq] at hlink
    have hnn : (dm.subject.isNone && dm.object.isNone) = true := by
      have hs := hr.subject.isNone
      have ho := hr.object.isNone
      simp only [Bool.and_eq_true]
      rw [hs, ho]
      simp [hlink.1, hlink.2]
    obtain ⟨σ1, hm1, h3, h3'⟩ := type_complete hr h2' hty'
    refine ⟨σ1, ?_, (h1.trans h2).trans h3, h3'⟩
    simp only [hl, ha, hb, bind, Option.bind, hnn, Bool.and_self, ite_true]
    exact hm1
  | some so =>
    obtain ⟨sub, ob⟩ := so
    simp only [Eval.observe, hl, Bool.and_eq_true] at hlink
    obtain ⟨hsubA, hobA⟩ := hlink
    obtain ⟨σc, hc, h3, h3'⟩ := optBind_complete hr.subject h2' hsubA
    obtain ⟨σd, hd, h4, h4'⟩ := optBind_complete hr.object h3' hobA
    obtain ⟨σ1, hm1, h5, h5'⟩ := type_complete hr h4' hty'
    refine ⟨σ1, ?_, ((((h1.trans h2).trans h3).trans h4)).trans h5, h5'⟩
    simp only [hl, ha, hb, hc, hd, bind, Option.bind]
    exact hm1

end SimProof

end Metastrudel.Datalog
