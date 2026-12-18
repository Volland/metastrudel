import Metastrudel.Datalog.NoCallGoal

/-!
# `answers_noCall_eq_eval`: the walk grows, and the goals' variables

Task 2.4 of `add-reasoning-proofs`, the facts the induction over a conjunction needs: the ordered
walk only adds variables, `Goal.varsL` distributes over `++`, and a Match literal's variables
are those of the Match goal.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

theorem eqStep_mono (b : List Nat) (x y : DTerm) : ∀ v ∈ b, v ∈ (eqStep b x y).1 := by
  intro v hv
  unfold eqStep
  split <;> simp [List.mem_append, hv]

mutual
theorem walk_mono (outer : List Nat) (b : List Nat) : ∀ l : Lit, ∀ v ∈ b, v ∈ (Lit.walk outer b l).1
  | .match_ m, v, hv => by simp [Lit.walk, hv]
  | .call _ as, v, hv => by simp [Lit.walk, hv]
  | .cmp .eq x y, v, hv => by simpa [Lit.walk] using eqStep_mono b x y v hv
  | .cmp .ne x y, v, hv => by simp [Lit.walk, hv]
  | .cmp .lt x y, v, hv => by simp [Lit.walk, hv]
  | .cmp .le x y, v, hv => by simp [Lit.walk, hv]
  | .neg body, v, hv => by simp [Lit.walk, hv]
  | .or l r, v, hv => by
    simp only [Lit.walk, List.mem_filter, List.contains_iff_mem]
    exact ⟨walkL_mono outer [] b l v hv, walkL_mono outer [] b r v hv⟩
  | .scoped m body, v, hv => by
    simp only [Lit.walk]
    exact walkL_mono outer [] b body v hv
theorem walkL_mono (outer pre b : List Nat) : ∀ ls : List Lit, ∀ v ∈ b, v ∈ (Lit.walkL outer pre b ls).1
  | [], v, hv => by simpa [Lit.walkL] using hv
  | l :: ls, v, hv => by
    simp only [Lit.walkL]
    exact walkL_mono outer _ _ ls v (walk_mono _ b l v hv)
end

theorem varsL_append (l l' : List Eval.Goal) : Eval.Goal.varsL (l ++ l') = Eval.Goal.varsL l ++ Eval.Goal.varsL l' := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [Eval.Goal.varsL, ih, List.append_assoc]

theorem SlotMatch.vars_eq {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) : y.vars = x.vars := by
  cases h <;> rfl

theorem OSlotMatch.vars_eq {sD : Scope} {o : Option DTerm} {y : Eval.Slot} (h : OSlotMatch sD o y) :
    y.vars = optVars o := by
  cases h with
  | none => rfl
  | some hm => exact hm.vars_eq

theorem MatchRel.vars_sub {sD : Scope} {dm : DMatch} {mm : Eval.Match} (hr : MatchRel sD dm mm) :
    ∀ v ∈ mm.vars, v ∈ dm.vars := by
  intro v hv
  simp only [Eval.Match.vars, List.mem_append, hr.scope, Eval.ScopeRef.vars] at hv
  simp only [DMatch.vars, List.mem_append]
  rw [hr.id.vars_eq, hr.home.vars_eq, hr.ty.vars_eq, hr.subject.vars_eq, hr.object.vars_eq] at hv
  simp at hv
  exact hv

theorem scopeOf_eq {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) (σ : Subst) :
    scopeOf sD σ x = y.scope? σ := by
  cases h with
  | var i =>
    simp only [scopeOf, Eval.Slot.scope?, Eval.Slot.get]
    rfl
  | ref c => simp [scopeOf, Eval.Slot.scope?, Eval.Slot.get]
  | val v => simp [scopeOf, Eval.Slot.scope?, Eval.Slot.get]
  | here m hs => subst hs; simp [scopeOf, Eval.Slot.scope?, Eval.Slot.get]

theorem match_hh {sD s : Scope} {mp : Query.MatchPat}
    (h : sD = s ∨ Lit.hasHere (.match_ (lowerMatch mp)) = false) :
    ∀ o ∈ [mp.id, mp.home, mp.ty, mp.subject, mp.object], ∀ x, o = some x →
      x = Query.Slot.const Eval.Builtin.here → sD = s := by
  rcases h with h | h
  · exact fun _ _ _ _ _ => h
  · intro o ho x hox hx
    exfalso
    have hh : Lit.hasHere (.match_ (lowerMatch mp)) = true := by
      simp only [Lit.hasHere, List.any_eq_true, lowerMatch]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact ⟨mp.id.map lowerSlot, by simp, by simp [hox, hx, lowerSlot, lowerConst]⟩
      · exact ⟨mp.home.map lowerSlot, by simp, by simp [hox, hx, lowerSlot, lowerConst]⟩
      · exact ⟨mp.ty.map lowerSlot, by simp, by simp [hox, hx, lowerSlot, lowerConst]⟩
      · exact ⟨mp.subject.map lowerSlot, by simp, by simp [hox, hx, lowerSlot, lowerConst]⟩
      · exact ⟨mp.object.map lowerSlot, by simp, by simp [hox, hx, lowerSlot, lowerConst]⟩
    rw [hh] at h
    cases h

theorem mapM_mem_lowerTerm : ∀ (args : List Query.Term) {as : List DTerm}, args.mapM lowerTerm = .ok as →
    ∀ t ∈ args, ∃ x ∈ as, lowerTerm t = .ok x
  | [], as, h, t, ht => by simp at ht
  | u :: us, as, h, t, ht => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases h1 : lowerTerm u with
    | error e => simp [h1] at h
    | ok x =>
      cases h2 : us.mapM lowerTerm with
      | error e => simp [h1, h2] at h
      | ok xs =>
        simp only [h1, h2] at h
        cases h
        rcases List.mem_cons.1 ht with rfl | ht'
        · exact ⟨x, by simp, h1⟩
        · obtain ⟨y, hy, hty⟩ := mapM_mem_lowerTerm us h2 t ht'
          exact ⟨y, List.mem_cons_of_mem _ hy, hty⟩

theorem call_hh {sD s : Scope} {p : Id} {args : List Query.Term} {l : Lit} (hl : lowerCall p args = .ok l)
    (h : sD = s ∨ Lit.hasHere l = false) : ∀ t ∈ args, t = .const Eval.Builtin.here → sD = s := by
  rcases h with h | h
  · exact fun _ _ _ => h
  · intro t ht htt
    exfalso
    obtain ⟨as, h1, hc⟩ := lowerCall_cases hl
    obtain ⟨x, hx, hlt⟩ := mapM_mem_lowerTerm args h1 t ht
    subst htt
    have hxh : x = .here := by
      simp only [lowerTerm, lowerConst, ite_true, pure, Except.pure, Except.ok.injEq] at hlt
      exact hlt.symm
    subst hxh
    rcases hc with ⟨a, b, rfl, hcl⟩ | ⟨rfl, _⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hcl with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hx with rfl | rfl <;> simp [Lit.hasHere] at h
    · simp [Lit.hasHere] at h
      exact h _ hx rfl

theorem unscopedL_mem {gs : List Eval.Goal} (h : Eval.Goal.unscopedL gs = true) :
    ∀ g ∈ gs, Eval.Goal.unscoped g = true := by
  induction gs with
  | nil => intro g hg; simp at hg
  | cons g' gs ih =>
    simp only [Eval.Goal.unscopedL, Bool.and_eq_true] at h
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h.1
    · exact ih h.2 g hg

/-- A scope that is not a Context has no members, so a conjunction with a Match has no solution there. -/
theorem sat_nonctx {V : List Element} (hVO : Eval.ViewOk (V.map Eval.observe)) {sc : Scope}
    (hnc : isContextB V sc = false) {gs : List Eval.Goal} (hun : Eval.Goal.unscopedL gs = true)
    (hm : ∃ mm, Eval.Goal.match_ mm ∈ gs) (σ : Subst) :
    ¬ Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sc) σ gs := by
  obtain ⟨mm, hmm⟩ := hm
  intro h
  have hg := Eval.SatAll_iff.1 h _ hmm
  simp only [Eval.SatGoal, Eval.SatMatch] at hg
  obtain ⟨e, _, he⟩ := hg
  have hsc : mm.scope = .all := by
    have := unscopedL_mem hun _ hmm
    simpa [Eval.Goal.unscoped] using this
  unfold Eval.matchesEl at he
  simp only [Bool.and_eq_true, hsc, Eval.ScopeRef.resolve] at he
  obtain ⟨⟨⟨⟨⟨hin, _⟩, _⟩, _⟩, _⟩, _⟩ := he
  cases sc with
  | all => simp [isContextB] at hnc
  | ctx m =>
    simp only [isContextB] at hnc
    simp only [inScope] at hin
    have hW : PS.isContext (V.map Eval.observe) m = false := by
      rw [NoCallProof.isContext_observe]; exact hnc
    rw [Eval.memberB_nonctx hVO hW] at hin
    cases hin

theorem match_of_lit {s : Scope} {q : Query.Goal} {dm : DMatch} {gl : List Eval.Goal}
    (hl : lowerGoal q = .ok (.match_ dm)) (hg : Eval.ofGoal s q = .ok gl) : ∃ mm, gl = [.match_ mm] := by
  cases q with
  | match_ mp =>
    simp only [Eval.ofGoal, bind, Except.bind] at hg
    cases hm : Eval.ofMatch s mp with
    | error e => simp [hm] at hg
    | ok mm =>
      simp only [hm, pure, Except.pure, Except.ok.injEq] at hg
      exact ⟨mm, hg.symm⟩
  | call p args =>
    simp only [lowerGoal] at hl
    obtain ⟨as, _, hc⟩ := lowerCall_cases hl
    rcases hc with ⟨a, b, _, hcl⟩ | ⟨h, _⟩
    · rcases hcl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · cases h
  | or l r =>
    exfalso
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases h1 : lowerGoals l <;> cases h2 : lowerGoals r <;> simp [h1, h2] at hl
  | not b =>
    exfalso
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases h1 : lowerGoals b <;> simp [h1] at hl
  | pi _ _ => simp [lowerGoal, throw, throwThe, MonadExcept.throw] at hl
  | sigma _ _ => simp [lowerGoal, throw, throwThe, MonadExcept.throw] at hl
  | hyp _ _ => simp [lowerGoal, throw, throwThe, MonadExcept.throw] at hl
  | within sc b =>
    exfalso
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases h1 : lowerGoals b <;> simp [h1] at hl

end SimProof

end Metastrudel.Datalog
