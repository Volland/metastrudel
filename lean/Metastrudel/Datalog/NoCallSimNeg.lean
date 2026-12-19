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

end SimProof

end Metastrudel.Datalog
