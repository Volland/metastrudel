import Metastrudel.Datalog.NoCallSim

/-!
# `answers_noCall_eq_eval`: lowering and `ofDecoded` agree slot by slot

Task 2.4 of `add-reasoning-proofs`, continued: a lowered slot, Match and comparison against what
`ofSlot`, `ofMatch` and `ofCall` give for the same `Query` term.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

theorem slot_rel {sD s : Scope} (q : Query.Slot) {y : Eval.Slot} (hy : Eval.ofSlot s q = .ok y)
    (hh : q = .const Eval.Builtin.here → sD = s) : SlotMatch sD (lowerSlot q) y := by
  cases q with
  | var i =>
    simp only [Eval.ofSlot, pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    exact SlotMatch.var i
  | val v =>
    simp only [Eval.ofSlot, pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    exact SlotMatch.val v
  | const x =>
    simp only [Eval.ofSlot, Eval.ofConst] at hy
    by_cases hx : x = Eval.Builtin.here
    · subst hx
      simp only [ite_true] at hy
      cases s with
      | ctx m =>
        simp only [pure, Except.pure, Except.ok.injEq] at hy
        subst hy
        have := hh rfl
        simp only [lowerSlot, lowerConst, ite_true]
        exact SlotMatch.here m this
      | all => simp [throw, throwThe, MonadExcept.throw] at hy
    · simp only [hx, ite_false, pure, Except.pure, Except.ok.injEq] at hy
      subst hy
      simp only [lowerSlot, lowerConst, hx, ite_false]
      exact SlotMatch.ref x

theorem oslot_rel {sD s : Scope} (q : Option Query.Slot) {y : Eval.Slot} (hy : Eval.ofOptSlot s q = .ok y)
    (hh : ∀ x, q = some x → x = .const Eval.Builtin.here → sD = s) : OSlotMatch sD (q.map lowerSlot) y := by
  cases q with
  | none =>
    simp only [Eval.ofOptSlot, pure, Except.pure, Except.ok.injEq] at hy
    subst hy
    exact OSlotMatch.none
  | some x =>
    simp only [Eval.ofOptSlot] at hy
    exact OSlotMatch.some (slot_rel x hy (hh x rfl))

theorem match_rel {sD s : Scope} {mp : Query.MatchPat} {mm : Eval.Match} (hm : Eval.ofMatch s mp = .ok mm)
    (hh : ∀ x, x = Query.Slot.const Eval.Builtin.here → sD = s) :
    MatchRel sD (lowerMatch mp) mm := by
  unfold Eval.ofMatch at hm
  by_cases hc : (mp.withSubtypes && mp.ty.isNone) = true
  · simp only [hc, ite_true, bind, Except.bind, throw, throwThe, MonadExcept.throw] at hm
    cases hm
  · simp only [hc, bind, Except.bind, pure, Except.pure] at hm
    cases h1 : Eval.ofOptSlot s mp.id <;> simp only [h1] at hm
    · cases hm
    cases h2 : Eval.ofOptSlot s mp.home <;> simp only [h2] at hm
    · cases hm
    cases h3 : Eval.ofOptSlot s mp.ty <;> simp only [h3] at hm
    · cases hm
    cases h4 : Eval.ofOptSlot s mp.subject <;> simp only [h4] at hm
    · cases hm
    cases h5 : Eval.ofOptSlot s mp.object <;> simp only [h5] at hm
    · cases hm
    cases hm
    rename_i y1 y2 y3 y4 y5
    refine ⟨oslot_rel _ h1 (fun x _ => hh x), oslot_rel _ h2 (fun x _ => hh x), oslot_rel _ h3 (fun x _ => hh x),
      oslot_rel _ h4 (fun x _ => hh x), oslot_rel _ h5 (fun x _ => hh x), rfl, rfl, rfl, ?_⟩
    intro hw hn
    apply hc
    have hw' : mp.withSubtypes = true := hw
    have hn' : mp.ty = none := by simpa [lowerMatch] using hn
    simp [hw', hn']

end SimProof

end Metastrudel.Datalog
