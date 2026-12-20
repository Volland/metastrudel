import Metastrudel.Frontend.Sparql.Safety
import Metastrudel.Frontend.Sparql.Translate

/-!
# `orderGoals` lowers to positive literals, comparisons, negations

Task 3.3, stage 2b (add-query-frontends). `litRank` is `goalRank` on lowered literals.
For simple goals (Matches, Calls, and negations of such Calls) the lowering keeps the
rank, so `orderGoals` lowers to the positive literals first, then the comparisons, then
the negations. With every variable of a comparison, a negation and the head occurring in a
positive literal, the clause is ordered-safe by `Safety.lean` (`ordered_safe_of_covered`).
`GRAPH`'s `within` goal is not simple yet: it needs the scoped case of the walk.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal)

/-- The literal `lowerCall` builds from lowered arguments. -/
def callLit (p : Id) (as : List DTerm) : Lit :=
  let two (k : DTerm → DTerm → Lit) : Lit :=
    match as with
    | [a, b] => k a b
    | _ => .call p as
  if p = Eval.Builtin.eq then two (.cmp .eq)
  else if p = Eval.Builtin.ne then two (.cmp .ne)
  else if p = Eval.Builtin.lt then two (.cmp .lt)
  else if p = Eval.Builtin.le then two (.cmp .le)
  else if p = Eval.Builtin.gt then two (fun a b => .cmp .lt b a)
  else if p = Eval.Builtin.ge then two (fun a b => .cmp .le b a)
  else .call p as

theorem lowerCall_eq (p : Id) (args : List Metastrudel.Query.Term) (l : Lit)
    (h : lowerCall p args = .ok l) :
    ∃ as, args.mapM lowerTerm = .ok as ∧ l = callLit p as := by
  cases hm : args.mapM lowerTerm with
  | error e => simp [lowerCall, hm, bind, Except.bind] at h
  | ok as =>
    refine ⟨as, rfl, ?_⟩
    by_cases hc : p = Eval.Builtin.cut
    · simp [lowerCall, hm, hc, bind, Except.bind] at h
    by_cases ha : p ∈ Eval.Builtin.arithmetic
    · simp [lowerCall, hm, hc, ha, bind, Except.bind] at h
    simp [lowerCall, hm, hc, ha, bind, Except.bind, pure, Except.pure] at h
    rw [← h]
    rfl

/-- 0: a positive literal, 1: a comparison, 2: a negation (as `goalRank`). -/
def litRank : Lit → Nat
  | .neg _ => 2
  | .cmp .. => 1
  | _ => 0

theorem mapM_lowerTerm_length : ∀ (args : List Metastrudel.Query.Term) (as : List DTerm),
    args.mapM lowerTerm = .ok as → as.length = args.length
  | [], as, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; rfl
  | a :: args, as, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases h1 : lowerTerm a with
    | error e => simp [h1] at h
    | ok x =>
      cases h2 : args.mapM lowerTerm with
      | error e => simp [h1, h2] at h
      | ok ys =>
        simp [h1, h2] at h
        subst h
        simp [mapM_lowerTerm_length args ys h2]

private theorem ifP {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ifN {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem callLit_two (p : Id) (a b : DTerm) :
    (isCmpPred p = true ∧ ∃ op x y, callLit p [a, b] = .cmp op x y) ∨
    (isCmpPred p = false ∧ callLit p [a, b] = .call p [a, b]) := by
  by_cases h1 : p = Eval.Builtin.eq
  · exact Or.inl ⟨by simp [isCmpPred, h1], .eq, a, b, by simp only [callLit, ifP h1]⟩
  by_cases h2 : p = Eval.Builtin.ne
  · exact Or.inl ⟨by simp [isCmpPred, h2], .ne, a, b, by simp only [callLit, ifN h1, ifP h2]⟩
  by_cases h3 : p = Eval.Builtin.lt
  · exact Or.inl ⟨by simp [isCmpPred, h3], .lt, a, b,
      by simp only [callLit, ifN h1, ifN h2, ifP h3]⟩
  by_cases h4 : p = Eval.Builtin.le
  · exact Or.inl ⟨by simp [isCmpPred, h4], .le, a, b,
      by simp only [callLit, ifN h1, ifN h2, ifN h3, ifP h4]⟩
  by_cases h5 : p = Eval.Builtin.gt
  · exact Or.inl ⟨by simp [isCmpPred, h5], .lt, b, a,
      by simp only [callLit, ifN h1, ifN h2, ifN h3, ifN h4, ifP h5]⟩
  by_cases h6 : p = Eval.Builtin.ge
  · exact Or.inl ⟨by simp [isCmpPred, h6], .le, b, a,
      by simp only [callLit, ifN h1, ifN h2, ifN h3, ifN h4, ifN h5, ifP h6]⟩
  exact Or.inr ⟨by simp [isCmpPred, h1, h2, h3, h4, h5, h6],
    by simp only [callLit, ifN h1, ifN h2, ifN h3, ifN h4, ifN h5, ifN h6]⟩

theorem callLit_rank (p : Id) (as : List DTerm) (hs : as.length = 2 ∨ isCmpPred p = false) :
    litRank (callLit p as) = (if isCmpPred p = true then 1 else 0) ∧
      (litRank (callLit p as) = 0 → (callLit p as).Pos) := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · have hp : isCmpPred p = false := by simpa using hs
    simp [callLit, hp, litRank, Lit.Pos]
  · have hp : isCmpPred p = false := by simpa using hs
    simp [callLit, hp, litRank, Lit.Pos]
  · rcases callLit_two p a b with ⟨hp, op, x, y, h⟩ | ⟨hp, h⟩
    · simp [h, hp, litRank]
    · simp [h, hp, litRank, Lit.Pos]
  · have hp : isCmpPred p = false := by simpa using hs
    simp [callLit, hp, litRank, Lit.Pos]

/-- A goal whose lowering keeps its rank: a Match, a Call (a comparison with two
arguments), or a negation of Matches and non-comparison Calls. -/
def Simple : Goal → Prop
  | .match_ _ => True
  | .call p args => args.length = 2 ∨ isCmpPred p = false
  | .not b => ∀ g ∈ b, match g with
    | .match_ _ => True
    | .call p _ => isCmpPred p = false
    | _ => False
  | _ => False

/-- What the lowering of a simple goal is: its rank, positivity of a rank-0 literal,
and positivity of the body of a negation. -/
def LitClass (g : Goal) (l : Lit) : Prop :=
  litRank l = goalRank g ∧ (litRank l = 0 → l.Pos) ∧ ∀ b, l = .neg b → ∀ x ∈ b, x.Pos

theorem lowerGoal_call (p : Id) (args : List Metastrudel.Query.Term) (l : Lit)
    (hs : args.length = 2 ∨ isCmpPred p = false) (h : lowerGoal (.call p args) = .ok l) :
    LitClass (.call p args) l := by
  simp only [lowerGoal] at h
  obtain ⟨as, hm, rfl⟩ := lowerCall_eq p args l h
  have hl := mapM_lowerTerm_length args as hm
  have := callLit_rank p as (by rw [hl]; exact hs)
  refine ⟨?_, this.2, ?_⟩
  · simp only [goalRank]; rw [this.1]
  · intro b hb
    exfalso
    have h2 := this.1
    rw [hb] at h2
    simp [litRank] at h2
    split at h2 <;> omega

theorem lowerGoals_cons {g : Goal} {gs : List Goal} {ls : List Lit}
    (h : lowerGoals (g :: gs) = .ok ls) :
    ∃ l ls', lowerGoal g = .ok l ∧ lowerGoals gs = .ok ls' ∧ ls = l :: ls' := by
  simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at h
  cases h1 : lowerGoal g with
  | error e => simp [h1] at h
  | ok l =>
    cases h2 : lowerGoals gs with
    | error e => simp [h1, h2] at h
    | ok ls' => simp [h1, h2] at h; exact ⟨l, ls', rfl, rfl, h.symm⟩

/-- Every literal a list of Matches and non-comparison Calls lowers to is positive. -/
theorem lowerGoals_pos : ∀ (b : List Goal) (ls : List Lit),
    (∀ g ∈ b, match g with
      | .match_ _ => True
      | .call p _ => isCmpPred p = false
      | _ => False) →
    lowerGoals b = .ok ls → ∀ x ∈ ls, x.Pos
  | [], ls, _, h => by simp [lowerGoals, pure, Except.pure] at h; subst h; simp
  | g :: b, ls, hs, h => by
    obtain ⟨l, ls', h1, h2, rfl⟩ := lowerGoals_cons h
    have ih := lowerGoals_pos b ls' (fun g hg => hs g (by simp [hg])) h2
    have hg := hs g (by simp)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases g with
      | match_ m => simp [lowerGoal, pure, Except.pure] at h1; subst h1; trivial
      | call p args =>
        have hc : isCmpPred p = false := hg
        have := lowerGoal_call p args x (Or.inr hc) h1
        exact this.2.1 (by rw [this.1]; simp [goalRank, hc])
      | _ => exact hg.elim
    · exact ih x hx

theorem lowerGoal_class (g : Goal) (hs : Simple g) (l : Lit) (h : lowerGoal g = .ok l) :
    LitClass g l := by
  cases g with
  | match_ m =>
    simp [lowerGoal, pure, Except.pure] at h; subst h
    simp [LitClass, litRank, goalRank, Lit.Pos]
  | call p args => exact lowerGoal_call p args l hs h
  | not b =>
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    cases hb : lowerGoals b with
    | error e => simp [hb] at h
    | ok ls =>
      simp [hb] at h; subst h
      refine ⟨by simp [litRank, goalRank], by simp [litRank], ?_⟩
      intro b' hb' x hx
      cases hb'
      exact lowerGoals_pos b ls hs hb x hx
  | _ => exact hs.elim

theorem lowerGoals_classes : ∀ (gs : List Goal) (ls : List Lit), (∀ g ∈ gs, Simple g) →
    lowerGoals gs = .ok ls → ∀ l ∈ ls, (litRank l = 0 → l.Pos) ∧ ∀ b, l = .neg b → ∀ x ∈ b, x.Pos
  | [], ls, _, h => by simp [lowerGoals, pure, Except.pure] at h; subst h; simp
  | g :: gs, ls, hs, h => by
    obtain ⟨l, ls', h1, h2, rfl⟩ := lowerGoals_cons h
    have ih := lowerGoals_classes gs ls' (fun g hg => hs g (by simp [hg])) h2
    have hc := lowerGoal_class g (hs g (by simp)) l h1
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hc.2.1, hc.2.2⟩
    · exact ih x hx

/-- Lowering commutes with filtering goals by rank. -/
theorem lowerGoals_filter (k : Nat) : ∀ (gs : List Goal) (ls : List Lit), (∀ g ∈ gs, Simple g) →
    lowerGoals gs = .ok ls →
    lowerGoals (gs.filter (fun g => goalRank g == k)) = .ok (ls.filter (fun l => litRank l == k))
  | [], ls, _, h => by
    simp [lowerGoals, pure, Except.pure] at h; subst h; simp [lowerGoals, pure, Except.pure]
  | g :: gs, ls, hs, h => by
    obtain ⟨l, ls', h1, h2, rfl⟩ := lowerGoals_cons h
    have ih := lowerGoals_filter k gs ls' (fun g hg => hs g (by simp [hg])) h2
    have hc := lowerGoal_class g (hs g (by simp)) l h1
    simp only [List.filter_cons, hc.1]
    split
    · simp only [lowerGoals, bind, Except.bind, pure, Except.pure, h1, ih]
    · exact ih

theorem lowerGoals_append : ∀ (as bs : List Goal) (la lb : List Lit),
    lowerGoals as = .ok la → lowerGoals bs = .ok lb → lowerGoals (as ++ bs) = .ok (la ++ lb)
  | [], bs, la, lb, ha, hb => by
    simp [lowerGoals, pure, Except.pure] at ha; subst ha; simpa using hb
  | g :: as, bs, la, lb, ha, hb => by
    obtain ⟨l, ls', h1, h2, rfl⟩ := lowerGoals_cons ha
    have ih := lowerGoals_append as bs ls' lb h2 hb
    simp only [List.cons_append, lowerGoals, bind, Except.bind, pure, Except.pure, h1, ih]

/-- A body ordered by `orderGoals` over simple goals lowers to ordered-safe clauses, given
that every variable of a comparison or negation, and of the head, occurs in a positive
literal. -/
-- @tg: implements:: [[openspec:frontends#Translations are safe Datalog]] {confidence: partial}
theorem ordered_safe_of_covered (gs : List Goal) (ls : List Lit) (hs : ∀ g ∈ gs, Simple g)
    (hl : lowerGoals gs = .ok ls)
    (hcov : ∀ l ∈ ls, litRank l ≠ 0 → ∀ v ∈ l.vars,
      v ∈ Lit.varsL (ls.filter (fun l => litRank l == 0))) :
    ∃ ls', lowerGoals (orderGoals gs) = .ok ls' ∧ ∀ c : DClause, c.body = ls' →
      (∀ v ∈ c.headVars, v ∈ Lit.varsL (ls.filter (fun l => litRank l == 0))) → OrderedSafe c := by
  have f0 := lowerGoals_filter 0 gs ls hs hl
  have f1 := lowerGoals_filter 1 gs ls hs hl
  have f2 := lowerGoals_filter 2 gs ls hs hl
  have cls := lowerGoals_classes gs ls hs hl
  refine ⟨(ls.filter (fun l => litRank l == 0) ++ ls.filter (fun l => litRank l == 1)) ++
    ls.filter (fun l => litRank l == 2), ?_, ?_⟩
  · unfold orderGoals
    exact lowerGoals_append _ _ _ _ (lowerGoals_append _ _ _ _ f0 f1) f2
  · intro c hb hh
    refine orderedSafe_of_ordered c (ls.filter (fun l => litRank l == 0))
      (ls.filter (fun l => litRank l == 1) ++ ls.filter (fun l => litRank l == 2)) (by simp [hb, List.append_assoc]) ?_ ?_ hh
    · intro l hl0
      simp only [List.mem_filter, beq_iff_eq] at hl0
      exact (cls l hl0.1).1 hl0.2
    · intro l hl'
      simp only [List.mem_append, List.mem_filter, beq_iff_eq] at hl'
      rcases hl' with ⟨hm, hr⟩ | ⟨hm, hr⟩
      · cases l with
        | cmp op x y =>
          intro v hv
          exact hcov _ hm (by simp [litRank]) v (by simpa [Lit.vars] using hv)
        | _ => simp [litRank] at hr
      · cases l with
        | neg body =>
          refine ⟨(cls _ hm).2 body rfl, fun v hv => ?_⟩
          exact hcov _ hm (by simp [litRank]) v (by simpa [Lit.vars] using hv)
        | _ => simp [litRank] at hr

end Metastrudel.Frontend.Sparql
