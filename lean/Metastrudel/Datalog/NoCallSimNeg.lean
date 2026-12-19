import Metastrudel.Datalog.NoCallNeg

/-!
# `answers_noCall_eq_eval`: the goals with negation

Task 2.5 of `add-reasoning-proofs`. Which goals the simulation covers now, that each of them gives
one goal, and that a lowered literal and its goal read the same variables.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

mutual
/-- The goals this simulation covers: Matches, comparisons, `not` and `M |- G`, but no `here |- G`
(which `ofGoal` flattens into the goals around it). -/
def QOK : Query.Goal → Bool
  | .match_ _ => true
  | .call _ _ => true
  | .not b => QOKL b
  | .within sc b => (match sc with | .const x => x != Eval.Builtin.here | _ => true) && QOKL b
  | _ => false
def QOKL : List Query.Goal → Bool
  | [] => true
  | g :: gs => QOK g && QOKL gs
end

theorem MatchRel.vars_iff {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) (v : Nat) :
    v ∈ dm.vars ↔ v ∈ mm.vars := by
  constructor
  · intro hv
    simp only [DMatch.vars, List.mem_append] at hv
    simp only [Eval.Match.vars, List.mem_append, hr.scope, Eval.ScopeRef.vars]
    rw [hr.id.vars_eq, hr.home.vars_eq, hr.ty.vars_eq, hr.subject.vars_eq, hr.object.vars_eq]
    simp only [List.not_mem_nil, or_false]
    exact hv
  · exact hr.vars_sub v

theorem ofGoal_single (s : Scope) : ∀ (q : Query.Goal) (gl : List Eval.Goal), QOK q = true →
    Eval.ofGoal s q = .ok gl → ∃ g, gl = [g]
  | .match_ m, gl, _, h => by
    simp only [Eval.ofGoal, bind, Except.bind] at h
    cases hm : Eval.ofMatch s m with
    | error e => simp [hm] at h
    | ok m' =>
      simp only [hm, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨_, h.symm⟩
  | .call p args, gl, _, h => by
    simp only [Eval.ofGoal, bind, Except.bind] at h
    cases hc : Eval.ofCall s p args with
    | error e => simp [hc] at h
    | ok g' =>
      simp only [hc, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨_, h.symm⟩
  | .or _ _, _, hq, _ => by simp [QOK] at hq
  | .not b, gl, _, h => by
    simp only [Eval.ofGoal, bind, Except.bind] at h
    cases hb : Eval.ofGoals s b with
    | error e => simp [hb] at h
    | ok body =>
      simp only [hb, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨_, h.symm⟩
  | .pi _ _, _, hq, _ => by simp [QOK] at hq
  | .sigma _ _, _, hq, _ => by simp [QOK] at hq
  | .hyp _ _, _, hq, _ => by simp [QOK] at hq
  | .within sc b, gl, hq, h => by
    simp only [QOK, Bool.and_eq_true] at hq
    simp only [Eval.ofGoal, bind, Except.bind] at h
    cases hb : Eval.ofGoals s b with
    | error e => simp [hb] at h
    | ok body =>
      simp only [hb] at h
      split at h
      · rename_i x
        have hx : x ≠ Eval.Builtin.here := by simpa using hq.1
        simp only [hx, ite_false, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨_, h.symm⟩
      · cases hy : Eval.ofSlot s sc with
        | error e => simp [hy] at h
        | ok y =>
          simp only [hy, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨_, h.symm⟩

mutual
theorem vars_corr_goal (s sD : Scope) : ∀ (q : Query.Goal) (l : Lit) (g : Eval.Goal), QOK q = true →
    lowerGoal q = .ok l → Eval.ofGoal s q = .ok [g] → Eval.Goal.hasCall g = false →
    (sD = s ∨ Lit.hasHere l = false) → ∀ v, v ∈ Lit.vars l ↔ v ∈ Eval.Goal.vars g
  | .match_ mp, l, g, _, hl, hg, _, hh, v => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    simp only [Eval.ofGoal, bind, Except.bind] at hg
    cases hm : Eval.ofMatch s mp with
    | error e => simp [hm] at hg
    | ok mm =>
      simp only [hm, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
      subst hg
      exact (match_rel hm (match_hh hh)).vars_iff v
  | .call p args, l, g, _, hl, hg, hnc, hh, v => by
    simp only [lowerGoal] at hl
    simp only [Eval.ofGoal, bind, Except.bind] at hg
    cases hc : Eval.ofCall s p args with
    | error e => simp [hc] at hg
    | ok g' =>
      simp only [hc, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
      subst hg
      obtain ⟨op, a, b, a', b', rfl, rfl, ha, hb⟩ := call_rel hl hc hnc (call_hh hl hh)
      simp only [Lit.vars, Eval.Goal.vars, List.mem_append, ha.vars_eq, hb.vars_eq]
  | .or _ _, _, _, hq, _, _, _, _, _ => by simp [QOK] at hq
  | .not b, l, g, hq, hl, hg, hnc, hh, v => by
    simp only [QOK] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      simp only [Eval.ofGoal, bind, Except.bind] at hg
      cases hgb : Eval.ofGoals s b with
      | error e => simp [hgb] at hg
      | ok hb =>
        simp only [hgb, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
        subst hg
        have hnc' : Eval.Goal.hasCallL hb = false := by simpa [Eval.Goal.hasCall] using hnc
        have hh' : sD = s ∨ Lit.hasHereL lb = false := by
          rcases hh with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [Lit.hasHere] using h)
        simpa [Lit.vars, Eval.Goal.vars] using vars_corr_list s sD b lb hb hq hlb hgb hnc' hh' v
  | .pi _ _, _, _, hq, _, _, _, _, _ => by simp [QOK] at hq
  | .sigma _ _, _, _, hq, _, _, _, _, _ => by simp [QOK] at hq
  | .hyp _ _, _, _, hq, _, _, _, _, _ => by simp [QOK] at hq
  | .within sc b, l, g, hq, hl, hg, hnc, hh, v => by
    simp only [QOK, Bool.and_eq_true] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      simp only [Eval.ofGoal, bind, Except.bind] at hg
      cases hgb : Eval.ofGoals s b with
      | error e => simp [hgb] at hg
      | ok hb =>
        simp only [hgb] at hg
        have hnc' : Eval.Goal.hasCallL hb = false := by
          split at hg
          · rename_i x
            have hx : x ≠ Eval.Builtin.here := by simpa using hq.1
            simp only [hx, ite_false, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
            subst hg
            simpa [Eval.Goal.hasCall] using hnc
          · cases hy : Eval.ofSlot s sc with
            | error e => simp [hy] at hg
            | ok y =>
              simp only [hy, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
              subst hg
              simpa [Eval.Goal.hasCall] using hnc
        have hh' : sD = s ∨ Lit.hasHereL lb = false := by
          rcases hh with h | h
          · exact Or.inl h
          · right
            simp only [Lit.hasHere, Bool.or_eq_false_iff] at h
            exact h.2
        have hhx : sc = .const Eval.Builtin.here → sD = s := by
          intro e
          subst e
          rcases hh with h | h
          · exact h
          · simp [Lit.hasHere, lowerSlot, lowerConst] at h
        have hbv := vars_corr_list s sD b lb hb hq.2 hlb hgb hnc' hh' v
        split at hg
        · rename_i x
          have hx : x ≠ Eval.Builtin.here := by simpa using hq.1
          simp only [hx, ite_false, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
          subst hg
          have hsm := slot_rel (sD := sD) (s := Scope.all) (Query.Slot.const x) (y := .term (.ref x))
            (by simp only [Eval.ofSlot, Eval.ofConst, hx, ite_false]; rfl)
            (fun e => absurd (Query.Slot.const.inj e) hx)
          simp only [Lit.vars, Eval.Goal.vars, List.mem_append, Eval.Goal.varsL, List.append_nil, hsm.vars_eq, hbv]
        · cases hy : Eval.ofSlot s sc with
          | error e => simp [hy] at hg
          | ok y =>
            simp only [hy, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
            subst hg
            have hsm := slot_rel sc hy hhx
            simp only [Lit.vars, Eval.Goal.vars, List.mem_append, Eval.Goal.varsL, List.append_nil, hsm.vars_eq, hbv]
theorem vars_corr_list (s sD : Scope) : ∀ (gs : List Query.Goal) (ls : List Lit) (hs : List Eval.Goal),
    QOKL gs = true → lowerGoals gs = .ok ls → Eval.ofGoals s gs = .ok hs → Eval.Goal.hasCallL hs = false →
    (sD = s ∨ Lit.hasHereL ls = false) → ∀ v, v ∈ Lit.varsL ls ↔ v ∈ Eval.Goal.varsL hs
  | [], ls, hs, _, hl, hg, _, _, v => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at hl
    simp only [Eval.ofGoals, pure, Except.pure, Except.ok.injEq] at hg
    subst hl; subst hg
    simp [Lit.varsL, Eval.Goal.varsL]
  | g :: gs, ls, hs, hq, hl, hg, hnc, hh, v => by
    simp only [QOKL, Bool.and_eq_true] at hq
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at hl
    simp only [Eval.ofGoals, bind, Except.bind, pure, Except.pure] at hg
    cases h1 : lowerGoal g with
    | error e => simp [h1] at hl
    | ok l =>
      cases h2 : lowerGoals gs with
      | error e => simp [h1, h2] at hl
      | ok ls' =>
        simp only [h1, h2, Except.ok.injEq] at hl
        subst hl
        cases h3 : Eval.ofGoal s g with
        | error e => simp [h3] at hg
        | ok gl =>
          cases h4 : Eval.ofGoals s gs with
          | error e => simp [h3, h4] at hg
          | ok hs' =>
            simp only [h3, h4, Except.ok.injEq] at hg
            subst hg
            obtain ⟨g', rfl⟩ := ofGoal_single s g gl hq.1 h3
            rw [hasCallL_append, Bool.or_eq_false_iff] at hnc
            have hnc1 : Eval.Goal.hasCall g' = false := by simpa [Eval.Goal.hasCallL] using hnc.1
            have hh1 : sD = s ∨ Lit.hasHere l = false := by
              rcases hh with h | h
              · exact Or.inl h
              · right; simp only [Lit.hasHereL, Bool.or_eq_false_iff] at h; exact h.1
            have hh2 : sD = s ∨ Lit.hasHereL ls' = false := by
              rcases hh with h | h
              · exact Or.inl h
              · right; simp only [Lit.hasHereL, Bool.or_eq_false_iff] at h; exact h.2
            simp only [Lit.varsL, List.cons_append, List.nil_append, Eval.Goal.varsL, List.mem_append]
            rw [vars_corr_goal s sD g l g' hq.1 h1 h3 hnc1 hh1 v, vars_corr_list s sD gs ls' hs' hq.2 h2 h4 hnc.2 hh2 v]
end

mutual
theorem fvG_sub : ∀ g : Eval.Goal, ∀ v ∈ fvG g, v ∈ Eval.Goal.vars g
  | .match_ _, v, hv => by simpa [fvG, Eval.Goal.vars] using hv
  | .cmp _ _ _, v, hv => by simpa [fvG, Eval.Goal.vars] using hv
  | .call _ _ _, v, hv => by simpa [fvG, Eval.Goal.vars] using hv
  | .not ls b, v, hv => by
    simp only [fvG, List.mem_filter] at hv
    simpa [Eval.Goal.vars] using hv.1
  | .scoped s b, v, hv => by
    simp only [fvG, List.mem_append] at hv
    simp only [Eval.Goal.vars, List.mem_append]
    rcases hv with h | h
    · exact Or.inl h
    · exact Or.inr (fvL_sub b v h)
theorem fvL_sub : ∀ gs : List Eval.Goal, ∀ v ∈ fvL gs, v ∈ Eval.Goal.varsL gs
  | [], v, hv => by simp [fvL] at hv
  | g :: gs, v, hv => by
    simp only [fvL, List.mem_append] at hv
    simp only [Eval.Goal.varsL, List.mem_append]
    rcases hv with h | h
    · exact Or.inl (fvG_sub g v h)
    · exact Or.inr (fvL_sub gs v h)
end

theorem SimG.toFv {V : List Element} {dom : List Term} {pos neg : FactSet} {sD : Scope} {outer bnd : List Nat}
    {σ : Subst} {l : Lit} {gl : List Eval.Goal} (h : SimG V dom pos neg sD outer bnd σ l gl) :
    SimG' V dom pos neg sD outer bnd σ l gl :=
  ⟨fun v hv => h.1 v (fvL_sub gl v hv), h.2.1, h.2.2⟩

/-- One literal, then the rest, with free variables. -/
theorem simL_cons' {V : List Element} {dom : List Term} {pos neg : FactSet} {sD : Scope}
    {outer pre bnd : List Nat} {σ : Subst} {l : Lit} {ls : List Lit} {gl hs : List Eval.Goal}
    (hG : SimG' V dom pos neg sD (outer ++ pre ++ Lit.varsL ls) bnd σ l gl)
    (hL : ∀ σ1, Bd σ1 (Lit.walk (outer ++ pre ++ Lit.varsL ls) bnd l).1 →
      SimL' V dom pos neg sD outer (pre ++ Lit.vars l) (Lit.walk (outer ++ pre ++ Lit.varsL ls) bnd l).1 σ1 ls hs) :
    SimL' V dom pos neg sD outer pre bnd σ (l :: ls) (gl ++ hs) := by
  obtain ⟨hvG, hsG, hcG⟩ := hG
  obtain ⟨σ0, hσ0⟩ := exists_bd (Lit.walk (outer ++ pre ++ Lit.varsL ls) bnd l).1
  obtain ⟨hvL0, _, _⟩ := hL σ0 hσ0
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [Lit.walkL]
    rw [fvL_append] at hv
    rcases List.mem_append.1 hv with h | h
    · exact walkL_mono outer _ _ ls v (hvG v h)
    · exact hvL0 v h
  · intro σ' hm
    simp only [evalLits, List.mem_flatMap] at hm
    obtain ⟨σ1, h1, h2⟩ := hm
    obtain ⟨hle1, hb1, hsat1⟩ := hsG σ1 h1
    obtain ⟨_, hsL, _⟩ := hL σ1 hb1
    obtain ⟨hle2, hb2, hsat2⟩ := hsL σ' h2
    refine ⟨hle1.trans hle2, by simpa [Lit.walkL] using hb2, ?_⟩
    rw [Eval.SatAll_append]
    refine ⟨?_, hsat2⟩
    refine (SatAll_fvcongr gl (fun v hv => ?_)).1 hsat1
    exact (sle_bd_get hb1 hle2 (hvG v hv)).symm
  · intro τ hle hsat
    rw [Eval.SatAll_append] at hsat
    obtain ⟨σ1, h1, hle1, hb1⟩ := hcG τ hle hsat.1
    obtain ⟨_, _, hcL⟩ := hL σ1 hb1
    obtain ⟨σ', h2, hle2, hb2⟩ := hcL τ hle1 hsat.2
    exact ⟨σ', by simp only [evalLits, List.mem_flatMap]; exact ⟨σ1, h1, h2⟩, hle2, by simpa [Lit.walkL] using hb2⟩

theorem annotateL_match (o b : List Eval.Var) : ∀ (gs : List Eval.Goal), (∃ mm, Eval.Goal.match_ mm ∈ gs) →
    ∃ mm, Eval.Goal.match_ mm ∈ Eval.Goal.annotateL o b gs
  | [], ⟨mm, h⟩ => by simp at h
  | g :: gs, ⟨mm, h⟩ => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨mm, by simp [Eval.Goal.annotateL, Eval.Goal.annotate]⟩
    · obtain ⟨mm', h'⟩ := annotateL_match o (b ++ Eval.Goal.vars g) gs ⟨mm, h⟩
      exact ⟨mm', by simp [Eval.Goal.annotateL, h']⟩

/-- `M |- G`, with free variables: the body is evaluated in the scope `M` names, if that is a Context. -/
theorem simG_scoped' {V : List Element} {dom : List Term} {pos neg : FactSet} {sD : Scope}
    (hVO : Eval.ViewOk (V.map Eval.observe)) {x : DTerm} {y : Eval.Slot} (hxy : SlotMatch sD x y)
    {ls : List Lit} {hs : List Eval.Goal} {outer bnd : List Nat} {σ : Subst}
    (hbody : (Lit.walkL outer [] bnd ls).2 = [] → ∀ sD', isContextB V sD' = true →
      SimL' V dom pos neg sD' outer [] bnd σ ls hs)
    (hun : Eval.Goal.unscopedL hs = true) (hmatch : ∃ mm, Eval.Goal.match_ mm ∈ hs)
    (hD : isContextB V sD = true) (hBd : Bd σ bnd)
    (hsafe : (Lit.walk outer bnd (.scoped x ls)).2 = []) :
    SimG' V dom pos neg sD outer bnd σ (.scoped x ls) [.scoped y hs] := by
  simp only [Lit.walk] at hsafe ⊢
  have hsafe1 : unbound bnd x.vars = [] := (List.append_eq_nil_iff.1 hsafe).1
  have hsafe2 : (Lit.walkL outer [] bnd ls).2 = [] := (List.append_eq_nil_iff.1 hsafe).2
  have hbx : (y.get σ).isSome = true := by
    rw [← hxy.get σ]
    exact (bd_bound hxy hBd).1 (boundIn_of_vars (unbound_nil hsafe1))
  have hscope := scopeOf_eq hxy σ
  obtain ⟨hv0, _, _⟩ := hbody hsafe2 sD hD
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [fvL, fvG, List.append_nil, List.mem_append] at hv
    rcases hv with hv | hv
    · rw [hxy.vars_eq] at hv
      exact walkL_mono outer [] bnd ls v (unbound_nil hsafe1 v hv)
    · exact hv0 v hv
  · intro σ' hm
    simp only [evalLit, hscope] at hm
    cases hs' : y.scope? σ with
    | none => simp [hs'] at hm
    | some s' =>
      simp only [hs'] at hm
      by_cases hc : isContextB V s' = true
      · simp only [hc, ite_true] at hm
        obtain ⟨_, hsL, _⟩ := hbody hsafe2 s' hc
        obtain ⟨h1, h2, h3⟩ := hsL σ' hm
        refine ⟨h1, h2, ?_, trivial⟩
        simp only [Eval.SatGoal]
        rw [scope_mono hxy h1 hbx, hs']
        exact h3
      · simp [hc] at hm
  · intro τ hle hsat
    have hsat' : Eval.SatAll Eval.noCalls (V.map Eval.observe) (y.scope? τ) τ hs := hsat.1
    rw [scope_mono hxy hle hbx] at hsat'
    simp only [evalLit, hscope]
    cases hs' : y.scope? σ with
    | none =>
      rw [hs'] at hsat'
      exact absurd hsat' (sat_none hun hmatch τ)
    | some s' =>
      rw [hs'] at hsat'
      by_cases hc : isContextB V s' = true
      · simp only [hc, ite_true]
        obtain ⟨_, _, hcL⟩ := hbody hsafe2 s' hc
        exact hcL τ hle hsat'
      · exfalso
        have hc' : isContextB V s' = false := by simpa using hc
        exact sat_nonctx hVO hc' hun hmatch τ hsat'

open Eval in
theorem ofGoal_not_body (s : Scope) {b : List Query.Goal} {gl : List Goal} (h : ofGoal s (.not b) = .ok gl)
    (hnc : Goal.hasCallL gl = false) : ∃ hb, ofGoals s b = .ok hb ∧ Goal.hasCallL hb = false := by
  simp only [ofGoal, bind, Except.bind] at h
  cases hb : ofGoals s b with
  | error e => simp [hb] at h
  | ok body =>
    simp only [hb, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨body, rfl, by simpa [Goal.hasCallL, Goal.hasCall] using hnc⟩

open Eval in
mutual
theorem lit_noCall_ok (s : Scope) : ∀ (q : Query.Goal) (l : Lit) (gl : List Goal), QOK q = true →
    lowerGoal q = .ok l → ofGoal s q = .ok gl → Goal.hasCallL gl = false → Lit.hasCall l = false
  | .match_ m, l, gl, _, hl, _, _ => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at hl
    subst hl; rfl
  | .call p args, l, gl, _, hl, hg, hnc => lit_noCall s (.call p args) l gl (by simp [QNF]) hl hg hnc
  | .or _ _, _, _, hq, _, _, _ => by simp [QOK] at hq
  | .not b, l, gl, hq, hl, hg, hnc => by
    simp only [QOK] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      obtain ⟨hb, hgb, hnb⟩ := ofGoal_not_body s hg hnc
      simp only [Lit.hasCall]
      exact lits_noCall_ok s b lb hb hq hlb hgb hnb
  | .pi _ _, _, _, hq, _, _, _ => by simp [QOK] at hq
  | .sigma _ _, _, _, hq, _, _, _ => by simp [QOK] at hq
  | .hyp _ _, _, _, hq, _, _, _ => by simp [QOK] at hq
  | .within sc b, l, gl, hq, hl, hg, hnc => by
    simp only [QOK, Bool.and_eq_true] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      obtain ⟨hb, hgb, hnb⟩ := ofGoal_within_body s hg hnc
      simp only [Lit.hasCall]
      exact lits_noCall_ok s b lb hb hq.2 hlb hgb hnb
theorem lits_noCall_ok (s : Scope) : ∀ (gs : List Query.Goal) (ls : List Lit) (hs : List Goal), QOKL gs = true →
    lowerGoals gs = .ok ls → ofGoals s gs = .ok hs → Goal.hasCallL hs = false → Lit.hasCallL ls = false
  | [], ls, hs, _, hl, _, _ => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at hl
    subst hl; rfl
  | g :: gs, ls, hs, hq, hl, hg, hnc => by
    simp only [QOKL, Bool.and_eq_true] at hq
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at hl
    simp only [ofGoals, bind, Except.bind, pure, Except.pure] at hg
    cases h1 : lowerGoal g with
    | error e => simp [h1] at hl
    | ok l =>
      cases h2 : lowerGoals gs with
      | error e => simp [h1, h2] at hl
      | ok ls' =>
        simp only [h1, h2, Except.ok.injEq] at hl
        subst hl
        cases h3 : ofGoal s g with
        | error e => simp [h3] at hg
        | ok gl =>
          cases h4 : ofGoals s gs with
          | error e => simp [h3, h4] at hg
          | ok hs' =>
            simp only [h3, h4, Except.ok.injEq] at hg
            subst hg
            rw [hasCallL_append, Bool.or_eq_false_iff] at hnc
            simp only [Lit.hasCallL, Bool.or_eq_false_iff]
            exact ⟨lit_noCall_ok s g l gl hq.1 h1 h3 hnc.1, lits_noCall_ok s gs ls' hs' hq.2 h2 h4 hnc.2⟩
end

section Main'
variable {V : List Element} {dom : List Term} {pos neg : FactSet} (hVO : Eval.ViewOk (V.map Eval.observe))
include hVO

mutual
theorem sim_goal' : ∀ (q : Query.Goal) (l : Lit) (g : Eval.Goal) (sD s : Scope) (outer bnd : List Nat)
    (σ : Subst) (o_l : List Nat), QOK q = true → lowerGoal q = .ok l → Eval.ofGoal s q = .ok [g] →
    Eval.Goal.hasCall g = false → (sD = s ∨ Lit.hasHere l = false) → Lit.hereOk l = true →
    Lit.scopedOk l = true → isContextB V sD = true → Bd σ bnd → (Lit.walk outer bnd l).2 = [] →
    (∀ v ∈ o_l, v ∈ outer ∨ v ∈ bnd) → (∀ v ∈ bnd, v ∈ o_l) →
    SimG' V dom pos neg sD outer bnd σ l [Eval.Goal.annotate o_l g]
  | .match_ mp, l, g, sD, s, outer, bnd, σ, o_l, _, hl, hg, _, hh, _, _, _, hBd, _, _, _ => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    have hnn := ofGoal_noNot s (.match_ mp) [g] (by simp [QNF]) hg
    simp only [NoNotL, Bool.and_eq_true] at hnn
    rw [annotate_id o_l g hnn.1]
    exact (simG_match hg hh hBd).toFv
  | .call p args, l, g, sD, s, outer, bnd, σ, o_l, _, hl, hg, hnc, hh, _, _, _, hBd, hsafe, _, _ => by
    have hnn := ofGoal_noNot s (.call p args) [g] (by simp [QNF]) hg
    simp only [NoNotL, Bool.and_eq_true] at hnn
    rw [annotate_id o_l g hnn.1]
    exact (simG_call hl hg (by simpa [Eval.Goal.hasCallL] using hnc) hh hBd hsafe).toFv
  | .or _ _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _, _, _ => by simp [QOK] at hq
  | .not b, l, g, sD, s, outer, bnd, σ, o_l, hq, hl, hg, hnc, hh, hhere, hsc, hD, hBd, hsafe, ha, hb => by
    simp only [QOK] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      simp only [Eval.ofGoal, bind, Except.bind] at hg
      cases hgb : Eval.ofGoals s b with
      | error e => simp [hgb] at hg
      | ok hbd =>
        simp only [hgb, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
        subst hg
        have hnc' : Eval.Goal.hasCallL hbd = false := by simpa [Eval.Goal.hasCall] using hnc
        simp only [Lit.hereOk] at hhere
        simp only [Lit.scopedOk] at hsc
        have hh' : sD = s ∨ Lit.hasHereL lb = false := by
          rcases hh with h | h
          · exact Or.inl h
          · exact Or.inr (by simpa [Lit.hasHere] using h)
        have hsafe' := hsafe
        simp only [Lit.walk, List.append_eq_nil_iff] at hsafe'
        have hbodySim := sim_list' b lb hbd sD s outer [] bnd σ o_l [] hq hlb hgb hnc' hh' hhere hsc hD hBd
          hsafe'.2 ha (fun v => Iff.rfl) (fun v hv => Or.inr (hb v hv))
        have hlnc : Lit.hasCallL lb = false := lits_noCall_ok s b lb hbd hq hlb hgb hnc'
        have hvc := vars_corr_list s sD b lb hbd hq hlb hgb hnc' hh'
        simp only [Eval.Goal.annotate]
        refine simG_neg hbodySim hlnc ?_ ?_ hBd
        · intro v hv hvL
          rw [NoCallProof.varsL_annotateL] at hv
          have hvo : v ∈ o_l := by
            refine Classical.byContradiction fun hn => ?_
            apply hvL
            rw [mem_sortVars, List.mem_filter]
            exact ⟨hv, by simpa [List.contains_iff_mem] using hn⟩
          rcases ha v hvo with h | h
          · exact unbound_nil hsafe'.1 v (List.mem_filter.2 ⟨(hvc v).2 hv, by simpa [List.contains_iff_mem] using h⟩)
          · exact h
        · intro v hv hvb
          rw [mem_sortVars, List.mem_filter] at hv
          have : v ∈ o_l := hb v hvb
          simp [List.contains_iff_mem, this] at hv
  | .pi _ _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _, _, _ => by simp [QOK] at hq
  | .sigma _ _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _, _, _ => by simp [QOK] at hq
  | .hyp _ _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _, _, _ => by simp [QOK] at hq
  | .within sc b, l, g, sD, s, outer, bnd, σ, o_l, hq, hl, hg, hnc, hh, hhere, hsc, hD, hBd, hsafe, ha, hb => by
    simp only [QOK, Bool.and_eq_true] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      simp only [Eval.ofGoal, bind, Except.bind] at hg
      cases hgb : Eval.ofGoals s b with
      | error e => simp [hgb] at hg
      | ok hbd =>
        simp only [hgb] at hg
        simp only [Lit.hereOk, Bool.not_eq_true'] at hhere
        simp only [Lit.scopedOk, Bool.and_eq_true] at hsc
        have hun := NoCallProof.ofGoals_unscoped s b hbd hgb
        have hmatch0 := list_match b hlb hgb hsc.1
        have hhx : sc = .const Eval.Builtin.here → sD = s := by
          intro h
          subst h
          rcases hh with h | h
          · exact h
          · simp [Lit.hasHere, lowerSlot, lowerConst] at h
        have hsafe' := hsafe
        simp only [Lit.walk, List.append_eq_nil_iff] at hsafe'
        have key : Eval.Goal.hasCallL hbd = false → ∀ (y : Eval.Slot), SlotMatch sD (lowerSlot sc) y →
            SimG' V dom pos neg sD outer bnd σ (.scoped (lowerSlot sc) lb)
              [Eval.Goal.annotate o_l (.scoped y hbd)] := by
          intro hnc' y hsm
          simp only [Eval.Goal.annotate]
          refine simG_scoped' hVO hsm ?_ ?_ ?_ hD hBd hsafe
          · intro hs2 sD' hD'
            refine sim_list' b lb hbd sD' s outer [] bnd σ (o_l ++ y.vars) [] hq.2 hlb hgb hnc' (Or.inr hhere)
              (hereOkL_of_no_here lb hhere) hsc.2 hD' hBd hs2 ?_ (fun v => Iff.rfl) ?_
            · intro v hv
              rcases List.mem_append.1 hv with h | h
              · exact ha v h
              · rw [hsm.vars_eq] at h
                exact Or.inr (unbound_nil hsafe'.1 v h)
            · intro v hv
              exact Or.inr (List.mem_append.2 (Or.inl (hb v hv)))
          · rw [NoCallProof.unscopedL_annotateL]; exact hun
          · exact annotateL_match _ _ hbd hmatch0
        split at hg
        · rename_i x
          have hx : x ≠ Eval.Builtin.here := by simpa using hq.1
          simp only [hx, ite_false, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
          subst hg
          have hnc' : Eval.Goal.hasCallL hbd = false := by simpa [Eval.Goal.hasCall] using hnc
          exact key hnc' _ (slot_rel (sD := sD) (s := Scope.all) (Query.Slot.const x) (y := .term (.ref x))
            (by simp only [Eval.ofSlot, Eval.ofConst, hx, ite_false]; rfl) (fun e => absurd (Query.Slot.const.inj e) hx))
        · cases hy : Eval.ofSlot s sc with
          | error e => simp [hy] at hg
          | ok y =>
            simp only [hy, pure, Except.pure, Except.ok.injEq, List.cons.injEq, and_true] at hg
            subst hg
            have hnc' : Eval.Goal.hasCallL hbd = false := by simpa [Eval.Goal.hasCall] using hnc
            exact key hnc' y (slot_rel sc hy hhx)
theorem sim_list' : ∀ (gs : List Query.Goal) (ls : List Lit) (hs : List Eval.Goal) (sD s : Scope)
    (outer pre bnd : List Nat) (σ : Subst) (o bf : List Nat), QOKL gs = true → lowerGoals gs = .ok ls →
    Eval.ofGoals s gs = .ok hs → Eval.Goal.hasCallL hs = false → (sD = s ∨ Lit.hasHereL ls = false) →
    Lit.hereOkL ls = true → Lit.scopedOkL ls = true → isContextB V sD = true → Bd σ bnd →
    (Lit.walkL outer pre bnd ls).2 = [] → (∀ v ∈ o, v ∈ outer ∨ v ∈ bnd) → (∀ v, v ∈ bf ↔ v ∈ pre) →
    (∀ v ∈ bnd, v ∈ bf ∨ v ∈ o) → SimL' V dom pos neg sD outer pre bnd σ ls (Eval.Goal.annotateL o bf hs)
  | [], ls, hs, sD, s, outer, pre, bnd, σ, o, bf, _, hl, hg, _, _, _, _, _, hBd, _, _, _, _ => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at hl
    simp only [Eval.ofGoals, pure, Except.pure, Except.ok.injEq] at hg
    subst hl; subst hg
    refine ⟨by simp [Eval.Goal.annotateL, fvL], ?_, ?_⟩
    · intro σ' hm
      simp only [evalLits, List.mem_singleton] at hm
      subst hm
      exact ⟨Sle.refl _, by simpa [Lit.walkL] using hBd, trivial⟩
    · intro τ hle _
      exact ⟨σ, by simp [evalLits], hle, by simpa [Lit.walkL] using hBd⟩
  | g :: gs, ls, hs, sD, s, outer, pre, bnd, σ, o, bf, hq, hl, hg, hnc, hh, hhere, hsc, hD, hBd, hsafe, h1, h2, h3 => by
    simp only [QOKL, Bool.and_eq_true] at hq
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at hl
    simp only [Eval.ofGoals, bind, Except.bind, pure, Except.pure] at hg
    cases e1 : lowerGoal g with
    | error e => simp [e1] at hl
    | ok l =>
      cases e2 : lowerGoals gs with
      | error e => simp [e1, e2] at hl
      | ok ls' =>
        simp only [e1, e2, Except.ok.injEq] at hl
        subst hl
        cases e3 : Eval.ofGoal s g with
        | error e => simp [e3] at hg
        | ok gl =>
          cases e4 : Eval.ofGoals s gs with
          | error e => simp [e3, e4] at hg
          | ok hs' =>
            simp only [e3, e4, Except.ok.injEq] at hg
            subst hg
            obtain ⟨g', rfl⟩ := ofGoal_single s g gl hq.1 e3
            rw [hasCallL_append, Bool.or_eq_false_iff] at hnc
            have hnc1 : Eval.Goal.hasCall g' = false := by simpa [Eval.Goal.hasCallL] using hnc.1
            simp only [Lit.hereOkL, Bool.and_eq_true] at hhere
            simp only [Lit.scopedOkL, Bool.and_eq_true] at hsc
            have hh1 : sD = s ∨ Lit.hasHere l = false := by
              rcases hh with h | h
              · exact Or.inl h
              · right; simp only [Lit.hasHereL, Bool.or_eq_false_iff] at h; exact h.1
            have hh2 : sD = s ∨ Lit.hasHereL ls' = false := by
              rcases hh with h | h
              · exact Or.inl h
              · right; simp only [Lit.hasHereL, Bool.or_eq_false_iff] at h; exact h.2
            have hsafe' := hsafe
            simp only [Lit.walkL, List.append_eq_nil_iff] at hsafe'
            have hvc := vars_corr_list s sD gs ls' hs' hq.2 e2 e4 hnc.2 hh2
            have hvg := vars_corr_goal s sD g l g' hq.1 e1 e3 hnc1 hh1
            have ha : ∀ v ∈ o ++ bf ++ Eval.Goal.varsL hs', v ∈ outer ++ pre ++ Lit.varsL ls' ∨ v ∈ bnd := by
              intro v hv
              simp only [List.mem_append] at hv
              rcases hv with (hv | hv) | hv
              · rcases h1 v hv with h | h
                · left; simp [h]
                · right; exact h
              · left; simp [(h2 v).1 hv]
              · left; simp [(hvc v).2 hv]
            have hbb : ∀ v ∈ bnd, v ∈ o ++ bf ++ Eval.Goal.varsL hs' := by
              intro v hv
              rcases h3 v hv with h | h <;> simp [h]
            have hH1 : ∀ v ∈ o, v ∈ outer ∨ v ∈ (Lit.walk (outer ++ pre ++ Lit.varsL ls') bnd l).1 := by
              intro v hv
              rcases h1 v hv with h | h
              · exact Or.inl h
              · exact Or.inr (walk_mono _ bnd l v h)
            have hH2 : ∀ v, v ∈ bf ++ Eval.Goal.vars g' ↔ v ∈ pre ++ Lit.vars l := by
              intro v
              simp only [List.mem_append, h2 v, hvg v]
            have hH3 : ∀ v ∈ (Lit.walk (outer ++ pre ++ Lit.varsL ls') bnd l).1,
                v ∈ bf ++ Eval.Goal.vars g' ∨ v ∈ o := by
              intro v hv
              rcases walk_sub _ bnd l v hv with h | h
              · rcases h3 v h with h' | h'
                · exact Or.inl (List.mem_append.2 (Or.inl h'))
                · exact Or.inr h'
              · exact Or.inl (List.mem_append.2 (Or.inr ((hvg v).1 h)))
            show SimL' V dom pos neg sD outer pre bnd σ (l :: ls')
              ([Eval.Goal.annotate (o ++ bf ++ Eval.Goal.varsL hs') g'] ++
                Eval.Goal.annotateL o (bf ++ Eval.Goal.vars g') hs')
            exact simL_cons'
              (sim_goal' g l g' sD s (outer ++ pre ++ Lit.varsL ls') bnd σ (o ++ bf ++ Eval.Goal.varsL hs')
                hq.1 e1 e3 hnc1 hh1 hhere.1 hsc.1 hD hBd hsafe'.1 ha hbb)
              (fun σ1 hb1 => sim_list' gs ls' hs' sD s outer _ _ σ1 o (bf ++ Eval.Goal.vars g')
                hq.2 e2 e4 hnc.2 hh2 hhere.2 hsc.2 hD hb1 hsafe'.2 hH1 hH2 hH3)
end

end Main'

end SimProof

end Metastrudel.Datalog
