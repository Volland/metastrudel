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
    (hh : ∀ o ∈ [mp.id, mp.home, mp.ty, mp.subject, mp.object], ∀ x, o = some x →
      x = Query.Slot.const Eval.Builtin.here → sD = s) :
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
    refine ⟨oslot_rel _ h1 (fun x hx => hh mp.id (by simp) x hx), oslot_rel _ h2 (fun x hx => hh mp.home (by simp) x hx),
      oslot_rel _ h3 (fun x hx => hh mp.ty (by simp) x hx),
      oslot_rel _ h4 (fun x hx => hh mp.subject (by simp) x hx),
      oslot_rel _ h5 (fun x hx => hh mp.object (by simp) x hx), rfl, rfl, rfl, ?_⟩
    intro hw hn
    apply hc
    have hw' : mp.withSubtypes = true := hw
    have hn' : mp.ty = none := by simpa [lowerMatch] using hn
    simp [hw', hn']

/-- Pointwise relation between two lists. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b as bs} : R a b → All2 R as bs → All2 R (a :: as) (b :: bs)

theorem term_rel {sD s : Scope} (t : Query.Term) {x : DTerm} {y : Eval.Slot} (hx : lowerTerm t = .ok x)
    (hy : Eval.ofTerm s t = .ok y) (hh : t = .const Eval.Builtin.here → sD = s) : SlotMatch sD x y := by
  cases t with
  | var i =>
    simp only [lowerTerm, Eval.ofTerm, pure, Except.pure, Except.ok.injEq] at hx hy
    subst hx; subst hy
    exact SlotMatch.var i
  | val v =>
    simp only [lowerTerm, Eval.ofTerm, pure, Except.pure, Except.ok.injEq] at hx hy
    subst hx; subst hy
    exact SlotMatch.val v
  | const c =>
    simp only [lowerTerm, pure, Except.pure, Except.ok.injEq] at hx
    subst hx
    exact slot_rel (Query.Slot.const c) (by simpa [Eval.ofSlot, Eval.ofTerm] using hy)
      (fun e => hh (by simp only [Query.Slot.const.injEq] at e; subst e; rfl))
  | app _ _ => simp [lowerTerm, throw, throwThe, MonadExcept.throw] at hx
  | lam _ _ => simp [lowerTerm, throw, throwThe, MonadExcept.throw] at hx

theorem terms_rel {sD s : Scope} : ∀ (args : List Query.Term) {xs : List DTerm} {ys : List Eval.Slot},
    args.mapM lowerTerm = .ok xs → args.mapM (Eval.ofTerm s) = .ok ys →
    (∀ t ∈ args, t = .const Eval.Builtin.here → sD = s) → All2 (SlotMatch sD) xs ys
  | [], xs, ys, hx, hy, _ => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hx hy
    subst hx; subst hy
    exact All2.nil
  | t :: ts, xs, ys, hx, hy, hh => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hx hy
    cases h1 : lowerTerm t with
    | error e => simp [h1] at hx
    | ok x =>
      cases h2 : ts.mapM lowerTerm with
      | error e => simp [h1, h2] at hx
      | ok xs' =>
        cases h3 : Eval.ofTerm s t with
        | error e => simp [h3] at hy
        | ok y =>
          cases h4 : ts.mapM (Eval.ofTerm s) with
          | error e => simp [h3, h4] at hy
          | ok ys' =>
            simp only [h1, h2] at hx
            simp only [h3, h4] at hy
            cases hx; cases hy
            exact All2.cons (term_rel t h1 h3 (hh t (by simp)))
              (terms_rel ts h2 h4 (fun u hu => hh u (by simp [hu])))

open Eval in
theorem ofCall_cases {s : Scope} {p : Id} {args : List Query.Term} {g : Goal} (h : ofCall s p args = .ok g) :
    ∃ as, args.mapM (ofTerm s) = .ok as ∧
      ((∃ a b, as = [a, b] ∧ ((p = Builtin.eq ∧ g = .cmp .eq a b) ∨ (p = Builtin.ne ∧ g = .cmp .ne a b) ∨
        (p = Builtin.lt ∧ g = .cmp .lt a b) ∨ (p = Builtin.le ∧ g = .cmp .le a b) ∨
        (p = Builtin.gt ∧ g = .cmp .lt b a) ∨ (p = Builtin.ge ∧ g = .cmp .le b a))) ∨ g = .call p as .all) := by
  unfold ofCall at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases ha : args.mapM (ofTerm s) with
  | error e => simp [ha] at h
  | ok as =>
    simp only [ha] at h
    refine ⟨as, rfl, ?_⟩
    iterate 20 (all_goals (try split at h))
    all_goals first
      | (simp [throw, throwThe, MonadExcept.throw] at h; done)
      | (cases h
         first
          | exact Or.inl ⟨_, _, rfl, Or.inl ⟨‹_›, rfl⟩⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inl ⟨‹_›, rfl⟩)⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩)))⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))))⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, rfl⟩))))⟩
          | exact Or.inr rfl)

theorem len2 {α : Type} {as : List α} (h : as.length = 2) : ∃ a b, as = [a, b] := by
  match as, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

open Eval in
theorem lowerCall_cases {p : Id} {args : List Query.Term} {l : Lit} (h : lowerCall p args = .ok l) :
    ∃ as, args.mapM lowerTerm = .ok as ∧
      ((∃ a b, as = [a, b] ∧ ((p = Builtin.eq ∧ l = .cmp .eq a b) ∨ (p = Builtin.ne ∧ l = .cmp .ne a b) ∨
        (p = Builtin.lt ∧ l = .cmp .lt a b) ∨ (p = Builtin.le ∧ l = .cmp .le a b) ∨
        (p = Builtin.gt ∧ l = .cmp .lt b a) ∨ (p = Builtin.ge ∧ l = .cmp .le b a))) ∨
        (l = .call p as ∧ (as.length = 2 → p ≠ Builtin.eq ∧ p ≠ Builtin.ne ∧ p ≠ Builtin.lt ∧ p ≠ Builtin.le ∧
          p ≠ Builtin.gt ∧ p ≠ Builtin.ge))) := by
  unfold lowerCall at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases ha : args.mapM lowerTerm with
  | error e => simp [ha] at h
  | ok as =>
    simp only [ha] at h
    refine ⟨as, rfl, ?_⟩
    iterate 20 (all_goals (try split at h))
    all_goals first
      | (simp [throw, throwThe, MonadExcept.throw] at h; done)
      | (cases h
         first
          | exact Or.inl ⟨_, _, rfl, Or.inl ⟨‹_›, rfl⟩⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inl ⟨‹_›, rfl⟩)⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩)))⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))))⟩
          | exact Or.inl ⟨_, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, rfl⟩))))⟩
          | (refine Or.inr ⟨rfl, fun hlen => ?_⟩
             obtain ⟨a, b, hab⟩ := len2 hlen
             subst hab
             simp_all))

open Eval in
theorem call_rel {sD s : Scope} {p : Id} {args : List Query.Term} {l : Lit} {g : Eval.Goal}
    (hl : lowerCall p args = .ok l) (hg : ofCall s p args = .ok g) (hnc : Eval.Goal.hasCall g = false)
    (hh : ∀ t ∈ args, t = .const Eval.Builtin.here → sD = s) :
    ∃ op a b a' b', l = .cmp op a b ∧ g = .cmp op a' b' ∧ SlotMatch sD a a' ∧ SlotMatch sD b b' := by
  obtain ⟨as1, h1, hlc⟩ := lowerCall_cases hl
  obtain ⟨as2, h2, hgc⟩ := ofCall_cases hg
  have hf := terms_rel args h1 h2 hh
  rcases hgc with ⟨a2, b2, rfl, hcg⟩ | rfl
  · obtain ⟨a1, b1, rfl⟩ : ∃ a b, as1 = [a, b] := by
      cases hf with
      | cons h1 t1 => cases t1 with
        | cons h2 t2 => cases t2; exact ⟨_, _, rfl⟩
    cases hf with
    | cons ha tl => cases tl with
      | cons hb tl2 =>
        rcases hlc with ⟨a1', b1', hab, hcl⟩ | ⟨rfl, hne⟩
        · cases hab
          rcases hcl with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ <;>
          rcases hcg with ⟨hp2, rfl⟩ | ⟨hp2, rfl⟩ | ⟨hp2, rfl⟩ | ⟨hp2, rfl⟩ | ⟨hp2, rfl⟩ | ⟨hp2, rfl⟩ <;>
          first
            | (exfalso; rw [hp1] at hp2; exact absurd hp2 (by decide))
            | exact ⟨_, _, _, _, _, rfl, rfl, ha, hb⟩
            | exact ⟨_, _, _, _, _, rfl, rfl, hb, ha⟩
        · exfalso
          have hl2 := hne rfl
          rcases hcg with ⟨hp2, _⟩ | ⟨hp2, _⟩ | ⟨hp2, _⟩ | ⟨hp2, _⟩ | ⟨hp2, _⟩ | ⟨hp2, _⟩
          · exact hl2.1 hp2
          · exact hl2.2.1 hp2
          · exact hl2.2.2.1 hp2
          · exact hl2.2.2.2.1 hp2
          · exact hl2.2.2.2.2.1 hp2
          · exact hl2.2.2.2.2.2 hp2
  · simp [Goal.hasCall] at hnc

end SimProof

end Metastrudel.Datalog
