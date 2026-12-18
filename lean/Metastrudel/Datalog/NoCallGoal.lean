import Metastrudel.Datalog.NoCallConj

/-!
# `answers_noCall_eq_eval`: one comparison

Task 2.4 of `add-reasoning-proofs`: the comparison literals. `Bd σ b` says `σ` binds exactly the
variables the ordered walk (`Lit.walk`) has bound.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

/-- `σ` binds exactly the variables of `b`. -/
def Bd (σ : Subst) (b : List Nat) : Prop := ∀ v, (σ v).isSome = true ↔ v ∈ b

theorem bd_bound {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) {σ : Subst} {b : List Nat}
    (hb : Bd σ b) : x.boundIn b = true ↔ (x.get sD σ).isSome = true := by
  cases h with
  | var i => simp [DTerm.boundIn, DTerm.get, ← hb i]
  | ref c => simp [DTerm.boundIn, DTerm.get]
  | val v => simp [DTerm.boundIn, DTerm.get]
  | here m hs => subst hs; simp [DTerm.boundIn, DTerm.get]

theorem eqStep_cases (b : List Nat) (x y : DTerm) (h : (eqStep b x y).2 = []) :
    (x.boundIn b = true ∧ y.boundIn b = true ∧ (eqStep b x y).1 = b) ∨
    (x.boundIn b = true ∧ y.boundIn b = false ∧ ∃ j, y = .var j ∧ (eqStep b x y).1 = b ++ [j]) ∨
    (x.boundIn b = false ∧ y.boundIn b = true ∧ ∃ i, x = .var i ∧ (eqStep b x y).1 = b ++ [i]) := by
  unfold eqStep at h ⊢
  cases hx : x.boundIn b <;> cases hy : y.boundIn b <;> simp only [hx, hy] at h ⊢
  · exfalso
    cases x with
    | var i =>
      simp only [DTerm.boundIn] at hx
      have hx' : i ∉ b := by simpa [List.contains_iff_mem] using hx
      simp [unbound, DTerm.vars, hx'] at h
    | _ => simp [DTerm.boundIn] at hx
  · cases x <;> simp_all [DTerm.boundIn, unbound]
  · cases y <;> simp_all [DTerm.boundIn, unbound]
  · simp

theorem get_mono {y : Eval.Slot} {σ τ : Subst} {t : Term} (hle : Sle σ τ) (h : y.get σ = some t) :
    y.get τ = some t := by
  cases y with
  | var v => exact hle v t h
  | term u => exact h
  | any => exact h

theorem set_bd {σ : Subst} {b : List Nat} (hb : Bd σ b) (w : Nat) (hw : (σ w).isSome = false) (x : Term) :
    Bd (σ.set w x) (b ++ [w]) := by
  intro v
  by_cases hv : v = w
  · subst hv; simp [Subst.set]
  · simp [Subst.set, hv, hb v]

theorem set_sle {σ τ : Subst} (hle : Sle σ τ) (w : Nat) (hw : σ w = none) {x : Term} (hx : τ w = some x) :
    Sle (σ.set w x) τ := by
  intro v u hv
  by_cases hvw : v = w
  · subst hvw; simp [Subst.set] at hv; subst hv; exact hx
  · simp [Subst.set, hvw] at hv; exact hle v u hv

theorem sle_set {σ : Subst} (w : Nat) (hw : σ w = none) (x : Term) : Sle σ (σ.set w x) := by
  intro v u hv
  have : v ≠ w := fun e => by subst e; simp [hw] at hv
  simp [Subst.set, this, hv]

theorem boundIn_of_vars {x : DTerm} {b : List Nat} (h : ∀ v ∈ x.vars, v ∈ b) : x.boundIn b = true := by
  cases x with
  | var i => simpa [DTerm.boundIn, DTerm.vars, List.contains_iff_mem] using h i (by simp [DTerm.vars])
  | _ => rfl

theorem unbound_nil {b vs : List Nat} (h : unbound b vs = []) : ∀ v ∈ vs, v ∈ b := by
  intro v hv
  refine Classical.byContradiction fun hn => ?_
  have : v ∈ unbound b vs := by
    simp only [unbound, List.mem_filter, Bool.not_eq_true', hv, true_and]
    simpa [List.contains_iff_mem] using hn
  rw [h] at this
  simp at this

/-- A comparison other than `=`: both sides are bound, so the test runs. -/
theorem cmp_goal_ne {sD : Scope} {a b : DTerm} {a' b' : Eval.Slot} (ha : SlotMatch sD a a') (hb : SlotMatch sD b b')
    {op : CmpOp} (hop : op ≠ .eq) {bnd : List Nat} {σ : Subst} (hBd : Bd σ bnd)
    (hsafe : unbound bnd (a.vars ++ b.vars) = []) :
    (∀ σ', σ' ∈ cmpLit sD σ op a b →
      Sle σ σ' ∧ Bd σ' bnd ∧ ∃ x y, a'.get σ' = some x ∧ b'.get σ' = some y ∧ Eval.cmp op x y = true) ∧
    (∀ τ, Sle σ τ → (∃ x y, a'.get τ = some x ∧ b'.get τ = some y ∧ Eval.cmp op x y = true) →
      ∃ σ', σ' ∈ cmpLit sD σ op a b ∧ Sle σ' τ ∧ Bd σ' bnd) := by
  have hv := unbound_nil hsafe
  have hba := (bd_bound ha hBd).1 (boundIn_of_vars (fun v hv' => hv v (List.mem_append.2 (Or.inl hv'))))
  have hbb := (bd_bound hb hBd).1 (boundIn_of_vars (fun v hv' => hv v (List.mem_append.2 (Or.inr hv'))))
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.1 hba
  obtain ⟨y0, hy0⟩ := Option.isSome_iff_exists.1 hbb
  have hx0' : a'.get σ = some x0 := (ha.get σ) ▸ hx0
  have hy0' : b'.get σ = some y0 := (hb.get σ) ▸ hy0
  constructor
  · intro σ' hm
    simp only [cmpLit, hx0, hy0] at hm
    split at hm
    · rename_i hc
      simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨Sle.refl _, hBd, x0, y0, hx0', hy0', hc⟩
    · simp at hm
  · rintro τ hle ⟨x, y, hx, hy, hc⟩
    have h1 := get_mono hle hx0'
    have h2 := get_mono hle hy0'
    rw [hx] at h1
    rw [hy] at h2
    cases h1; cases h2
    refine ⟨σ, ?_, hle, hBd⟩
    simp only [cmpLit, hx0, hy0, hc, ite_true, List.mem_singleton]

theorem cmp_eq_iff {x y : Term} : Eval.cmp .eq x y = true ↔ x = y := by
  simp [Eval.cmp]

/-- `=`: a test when both sides are bound, a binding of the unbound variable side otherwise. -/
theorem cmp_goal_eq {sD : Scope} {a b : DTerm} {a' b' : Eval.Slot} (ha : SlotMatch sD a a') (hb : SlotMatch sD b b')
    {bnd : List Nat} {σ : Subst} (hBd : Bd σ bnd) (hsafe : (eqStep bnd a b).2 = []) :
    (∀ σ', σ' ∈ cmpLit sD σ .eq a b →
      Sle σ σ' ∧ Bd σ' (eqStep bnd a b).1 ∧
        ∃ x y, a'.get σ' = some x ∧ b'.get σ' = some y ∧ Eval.cmp .eq x y = true) ∧
    (∀ τ, Sle σ τ → (∃ x y, a'.get τ = some x ∧ b'.get τ = some y ∧ Eval.cmp .eq x y = true) →
      ∃ σ', σ' ∈ cmpLit sD σ .eq a b ∧ Sle σ' τ ∧ Bd σ' (eqStep bnd a b).1) := by
  rcases eqStep_cases bnd a b hsafe with ⟨hxa, hxb, hb1⟩ | ⟨hxa, hxb, j, rfl, hb1⟩ | ⟨hxa, hxb, i, rfl, hb1⟩
  · -- both bound
    rw [hb1]
    obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.1 ((bd_bound ha hBd).1 hxa)
    obtain ⟨y0, hy0⟩ := Option.isSome_iff_exists.1 ((bd_bound hb hBd).1 hxb)
    have hx0' : a'.get σ = some x0 := (ha.get σ) ▸ hx0
    have hy0' : b'.get σ = some y0 := (hb.get σ) ▸ hy0
    constructor
    · intro σ' hm
      simp only [cmpLit, hx0, hy0] at hm
      split at hm
      · rename_i hc
        simp only [List.mem_singleton] at hm
        subst hm
        exact ⟨Sle.refl _, hBd, x0, y0, hx0', hy0', hc⟩
      · simp at hm
    · rintro τ hle ⟨x, y, hx, hy, hc⟩
      have h1 := get_mono hle hx0'
      have h2 := get_mono hle hy0'
      rw [hx] at h1
      rw [hy] at h2
      cases h1; cases h2
      refine ⟨σ, ?_, hle, hBd⟩
      simp only [cmpLit, hx0, hy0, hc, ite_true, List.mem_singleton]
  · -- the right side is an unbound variable
    rw [hb1]
    obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.1 ((bd_bound ha hBd).1 hxa)
    have hx0' : a'.get σ = some x0 := (ha.get σ) ▸ hx0
    have hnone : (DTerm.var j).get sD σ = none := by
      match hh : (DTerm.var j).get sD σ with
      | none => rfl
      | some _ =>
        have := (bd_bound hb hBd).2 (by simp [hh])
        rw [hxb] at this
        exact absurd this (by decide)
    have hjσ : σ j = none := by simpa [DTerm.get] using hnone
    cases hb with
    | var _ =>
      constructor
      · intro σ' hm
        simp only [cmpLit, hx0, hnone] at hm
        simp only [List.mem_singleton] at hm
        subst hm
        refine ⟨sle_set j hjσ x0, set_bd hBd j (by simp [hjσ]) x0, x0, x0, ?_, ?_, cmp_eq_iff.2 rfl⟩
        · exact get_mono (sle_set j hjσ x0) hx0'
        · simp [Eval.Slot.get, Subst.set]
      · rintro τ hle ⟨x, y, hx, hy, hc⟩
        have h1 := get_mono hle hx0'
        rw [hx] at h1
        cases h1
        have hxy : y = x0 := (cmp_eq_iff.1 hc).symm
        subst hxy
        have hτ : τ j = some y := by simpa [Eval.Slot.get] using hy
        refine ⟨σ.set j y, ?_, set_sle hle j hjσ hτ, set_bd hBd j (by simp [hjσ]) y⟩
        simp [cmpLit, hx0, hnone]
  · -- the left side is an unbound variable
    rw [hb1]
    obtain ⟨y0, hy0⟩ := Option.isSome_iff_exists.1 ((bd_bound hb hBd).1 hxb)
    have hy0' : b'.get σ = some y0 := (hb.get σ) ▸ hy0
    have hnone : (DTerm.var i).get sD σ = none := by
      match hh : (DTerm.var i).get sD σ with
      | none => rfl
      | some _ =>
        have := (bd_bound ha hBd).2 (by simp [hh])
        rw [hxa] at this
        exact absurd this (by decide)
    have hiσ : σ i = none := by simpa [DTerm.get] using hnone
    cases ha with
    | var _ =>
      constructor
      · intro σ' hm
        simp only [cmpLit, hy0, hnone] at hm
        simp only [List.mem_singleton] at hm
        subst hm
        refine ⟨sle_set i hiσ y0, set_bd hBd i (by simp [hiσ]) y0, y0, y0, ?_, ?_, cmp_eq_iff.2 rfl⟩
        · simp [Eval.Slot.get, Subst.set]
        · exact get_mono (sle_set i hiσ y0) hy0'
      · rintro τ hle ⟨x, y, hx, hy, hc⟩
        have h1 := get_mono hle hy0'
        rw [hy] at h1
        cases h1
        have hxy : x = y0 := cmp_eq_iff.1 hc
        subst hxy
        have hτ : τ i = some x := by simpa [Eval.Slot.get] using hx
        refine ⟨σ.set i x, ?_, set_sle hle i hiσ hτ, set_bd hBd i (by simp [hiσ]) x⟩
        simp [cmpLit, hy0, hnone]

theorem oslot_vars_bound {sD : Scope} {o : Option DTerm} {y : Eval.Slot} (h : OSlotMatch sD o y) {σ : Subst}
    {t : Term} (ha : y.agrees σ t = true) : ∀ v ∈ optVars o, (σ v).isSome = true := by
  cases h with
  | none => intro v hv; simp [optVars] at hv
  | some hm =>
    intro v hv
    cases hm with
    | var i =>
      simp only [optVars, DTerm.vars, List.mem_singleton] at hv
      subst hv
      simp only [Eval.Slot.agrees, beq_iff_eq] at ha
      simp [ha]
    | ref c => simp [optVars, DTerm.vars] at hv
    | val c => simp [optVars, DTerm.vars] at hv
    | here m _ => simp [optVars, DTerm.vars] at hv

theorem match_vars_bound {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) {W : List Element}
    {σ : Subst} {e : Element}
    (hm : Eval.matchesEl W (some sD) σ mm e = true) : ∀ v ∈ dm.vars, (σ v).isSome = true := by
  unfold Eval.matchesEl at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨_, _⟩, hid⟩, hhome⟩, hty⟩, hlink⟩ := hm
  intro v hv
  simp only [DMatch.vars, List.mem_append] at hv
  rcases hv with ((((hv | hv) | hv) | hv) | hv)
  · exact oslot_vars_bound hr.id hid v hv
  · exact oslot_vars_bound hr.home hhome v hv
  · -- the type slot
    by_cases hw : dm.withSubtypes = true
    · have hw' : mm.withSubtypes = true := hr.sub ▸ hw
      simp only [Eval.typeAgrees, hw', ite_true] at hty
      cases hg : mm.type.get σ with
      | none => simp [hg] at hty
      | some u =>
        have hot := hr.ty
        cases hty' : dm.ty with
        | none => simp [optVars, hty'] at hv
        | some x =>
          rw [hty'] at hot hv
          cases hot with
          | some hsm =>
            generalize mm.type = y at hsm hg
            cases hsm with
            | var i =>
              simp only [optVars, DTerm.vars, List.mem_singleton] at hv
              subst hv
              have hg' : σ v = some u := by simpa [Eval.Slot.get] using hg
              simp [hg']
            | ref c => simp [optVars, DTerm.vars] at hv
            | val c => simp [optVars, DTerm.vars] at hv
            | here m _ => simp [optVars, DTerm.vars] at hv
    · have hw0 : mm.withSubtypes = false := by rw [← hr.sub]; simpa using hw
      simp only [Eval.typeAgrees, hw0, Bool.false_eq_true, ite_false] at hty
      exact oslot_vars_bound hr.ty hty v hv
  · cases hl : e.link with
    | none =>
      simp only [hl] at hlink
      simp only [Bool.and_eq_true, beq_iff_eq] at hlink
      have : dm.subject = none := by
        have := hr.subject.isNone
        rw [hlink.1] at this
        simpa using this
      simp [this, optVars] at hv
    | some so =>
      obtain ⟨sub, ob⟩ := so
      simp only [hl, Bool.and_eq_true] at hlink
      exact oslot_vars_bound hr.subject hlink.1 v hv
  · cases hl : e.link with
    | none =>
      simp only [hl] at hlink
      simp only [Bool.and_eq_true, beq_iff_eq] at hlink
      have : dm.object = none := by
        have := hr.object.isNone
        rw [hlink.2] at this
        simpa using this
      simp [this, optVars] at hv
    | some so =>
      obtain ⟨sub, ob⟩ := so
      simp only [hl, Bool.and_eq_true] at hlink
      exact oslot_vars_bound hr.object hlink.2 v hv

theorem bd_extend {σ σ' : Subst} {b : List Nat} {A : List Nat} (hBd : Bd σ b) (hle : Sle σ σ') (hd : Dom σ σ' A)
    (hA : ∀ v ∈ A, (σ' v).isSome = true) : Bd σ' (b ++ A) := by
  intro v
  constructor
  · intro hv
    rcases hd v hv with h | h
    · exact List.mem_append.2 (Or.inl ((hBd v).1 h))
    · exact List.mem_append.2 (Or.inr h)
  · intro hv
    rcases List.mem_append.1 hv with h | h
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((hBd v).2 h)
      simp [hle v t ht]
    · exact hA v h

/-- A Match literal against the Match goal. -/
theorem match_goal {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) {V : List Element}
    {σ : Subst} {bnd : List Nat} (hBd : Bd σ bnd) :
    (∀ σ', σ' ∈ (factsV V sD dm).flatMap (matchEl V sD σ dm) →
      Sle σ σ' ∧ Bd σ' (bnd ++ dm.vars) ∧ Eval.SatMatch (V.map Eval.observe) (some sD) σ' mm) ∧
    (∀ τ, Sle σ τ → Eval.SatMatch (V.map Eval.observe) (some sD) τ mm →
      ∃ σ', σ' ∈ (factsV V sD dm).flatMap (matchEl V sD σ dm) ∧ Sle σ' τ ∧ Bd σ' (bnd ++ dm.vars)) := by
  have sound : ∀ σ', σ' ∈ (factsV V sD dm).flatMap (matchEl V sD σ dm) →
      Sle σ σ' ∧ Bd σ' (bnd ++ dm.vars) ∧ Eval.SatMatch (V.map Eval.observe) (some sD) σ' mm := by
    intro σ' hm
    obtain ⟨e, he, hme⟩ := List.mem_flatMap.1 hm
    obtain ⟨hle, hmatch, hdom⟩ := matchEl_sound hr he hme
    have hev : e ∈ V := (List.mem_filter.1 he).1
    refine ⟨hle, bd_extend hBd hle hdom (match_vars_bound hr hmatch), ?_⟩
    exact ⟨Eval.observe e, List.mem_map.2 ⟨e, hev, rfl⟩, hmatch⟩
  refine ⟨sound, ?_⟩
  intro τ hle ⟨e', he', hmatch⟩
  obtain ⟨e, hev, rfl⟩ := List.mem_map.1 he'
  obtain ⟨hfacts, σ1, hσ1, h1, h2⟩ := matchEl_complete hr hev hle hmatch
  exact ⟨σ1, List.mem_flatMap.2 ⟨e, hfacts, hσ1⟩, h2, (sound σ1 (List.mem_flatMap.2 ⟨e, hfacts, hσ1⟩)).2.1⟩

end SimProof

end Metastrudel.Datalog
