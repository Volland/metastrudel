import Metastrudel.Datalog.SccWise

/-!
# `answers_noCall_eq_eval`: the Call-free case

Task 2.1 of `add-reasoning-proofs`, in the steps of its design. This file holds parts A and B:
a Call-free clause reads no fact set, and the query semantics reads a view only through the id,
home, type and link of its Elements, so `observe` changes nothing it reads.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace NoCallProof

/-! ## B. `observe` changes nothing a query reads -/

section Observe
variable (S : List Element)

theorem observe_id (e : Element) : (Eval.observe e).id = e.id := rfl
theorem observe_home (e : Element) : (Eval.observe e).home = e.home := rfl
theorem observe_type (e : Element) : (Eval.observe e).type = e.type := rfl
theorem observe_link (e : Element) : (Eval.observe e).link = e.link := rfl

theorem find_observe (x : Id) : PS.find (S.map Eval.observe) x = (PS.find S x).map Eval.observe := by
  simp only [PS.find, List.find?_map]
  rfl

theorem has_observe (x : Id) : PS.has (S.map Eval.observe) x = PS.has S x := by
  simp only [PS.has, List.any_map]
  rfl

theorem typeOf_observe (x : Id) : PS.typeOf (S.map Eval.observe) x = PS.typeOf S x := by
  simp only [PS.typeOf, find_observe, Option.map_map]
  rfl

theorem subOfEdges_observe : PS.subOfEdges (S.map Eval.observe) = PS.subOfEdges S := by
  simp only [PS.subOfEdges, List.filterMap_map]
  rfl

theorem supers_observe (x : Id) : PS.supers (S.map Eval.observe) x = PS.supers S x := by
  simp only [PS.supers, subOfEdges_observe, List.length_map]

theorem descends_observe (x y : Id) : PS.descends (S.map Eval.observe) x y = PS.descends S x y := by
  simp only [PS.descends, supers_observe]

theorem isContext_observe (x : Id) : PS.isContext (S.map Eval.observe) x = PS.isContext S x := by
  simp only [PS.isContext, typeOf_observe, descends_observe]

theorem isMembershipType_observe (t : Id) :
    PS.isMembershipType (S.map Eval.observe) t = PS.isMembershipType S t := by
  simp only [PS.isMembershipType, descends_observe]

theorem memberB_observe (m x : Id) : memberB (S.map Eval.observe) m x = memberB S m x := by
  simp only [memberB, find_observe, has_observe, isMembershipType_observe, List.any_map]
  cases PS.find S x <;> rfl

theorem inScope_observe (sc : Scope) (x : Id) : inScope (S.map Eval.observe) sc x = inScope S sc x := by
  cases sc with
  | ctx m => exact memberB_observe S m x
  | all => exact has_observe S x

end Observe

/-! ## A. A Call-free clause reads no fact set -/

end NoCallProof

mutual
/-- A literal Calls a predicate. -/
def Lit.hasCall : Lit → Bool
  | .call _ _ => true
  | .neg b => Lit.hasCallL b
  | .or l r => Lit.hasCallL l || Lit.hasCallL r
  | .scoped _ b => Lit.hasCallL b
  | _ => false
def Lit.hasCallL : List Lit → Bool
  | [] => false
  | l :: ls => Lit.hasCall l || Lit.hasCallL ls
end

namespace NoCallProof

mutual
theorem demands_noCall (keep : Scope → Bool) (vars : List Scope) (s : Scope) :
    ∀ l : Lit, Lit.hasCall l = false → Lit.demands keep vars s l = []
  | .match_ _, _ => rfl
  | .cmp _ _ _, _ => rfl
  | .call _ _, h => by simp [Lit.hasCall] at h
  | .neg b, h => by
    simp only [Lit.hasCall] at h
    simp only [Lit.demands]
    exact demandsL_noCall keep vars s b h
  | .or l r, h => by
    simp only [Lit.hasCall, Bool.or_eq_false_iff] at h
    simp only [Lit.demands, demandsL_noCall keep vars s l h.1, demandsL_noCall keep vars s r h.2]
    rfl
  | .scoped m b, h => by
    simp only [Lit.hasCall] at h
    simp only [Lit.demands]
    apply List.flatMap_eq_nil_iff.2
    intro s' _
    exact demandsL_noCall keep vars s' b h
theorem demandsL_noCall (keep : Scope → Bool) (vars : List Scope) (s : Scope) :
    ∀ ls : List Lit, Lit.hasCallL ls = false → Lit.demandsL keep vars s ls = []
  | [], _ => rfl
  | l :: ls, h => by
    simp only [Lit.hasCallL, Bool.or_eq_false_iff] at h
    simp only [Lit.demandsL, demands_noCall keep vars s l h.1, demandsL_noCall keep vars s ls h.2]
    rfl
end

theorem demandClose_nil (P : List DClause) (keep : Scope → Bool) (vars : List Scope) :
    ∀ n, demandClose P keep vars n [] = []
  | 0 => rfl
  | n + 1 => by simp [demandClose]

theorem normFacts_nil : normFacts [] = [] := by simp [normFacts]

theorem iter_nil (f : FactSet → FactSet) (hf : f [] = []) : ∀ n, iter f n [] = []
  | 0 => rfl
  | n + 1 => by simp [iter, hf, normFacts_nil]

theorem naive_nil (P : List DClause) (g : Graph) (a : AsOf) : naive P g a [] = [] := by
  unfold naive naiveWith
  cases stratify P with
  | error e => rfl
  | ok S =>
    simp only
    suffices h : ∀ (S : List (List (List Id))) (lower : FactSet), lower = [] →
        S.foldl (fun lower st => normFacts (lower ++ iter (fun J => tpOn (clausesOn st.flatten P) (view g a)
          (adom P (view g a)) (pairsOn st.flatten []) lower (lower ++ J)) (naiveFuel P g a []) [])) lower = [] from
      h S [] rfl
    intro S
    induction S with
    | nil => intro lower h; exact h
    | cons st S ih =>
      intro lower h
      subst h
      simp only [List.foldl_cons]
      have : iter (fun J => tpOn (clausesOn st.flatten P) (view g a) (adom P (view g a))
          (pairsOn st.flatten []) [] ([] ++ J)) (naiveFuel P g a []) [] = [] :=
        iter_nil _ (by simp [tpOn, pairsOn]) _
      rw [this]
      simp only [List.append_nil]
      rw [normFacts_nil]
      exact ih [] rfl

theorem answers_noCall (P : List DClause) (g : Graph) (a : AsOf) (s : Scope) (d : DClause)
    (h : Lit.hasCallL d.body = false) :
    answers P g a s d = if isContextB (view g a) s then
      normTuples (evalClause ⟨view g a, adom P (view g a), [], []⟩ s d) else [] := by
  unfold answers
  by_cases hc : isContextB (view g a) s = true
  · simp only [hc, ite_true]
    have hd : demanded P g a s d = [] := by
      unfold demanded
      simp only [demandsL_noCall _ _ _ _ h, List.eraseDups_nil]
      exact demandClose_nil _ _ _ _
    rw [hd, naive_nil]
  · simp only [hc]
    rfl

/-! ## D. `ofDecoded` gives an annotated query of unscoped Matches -/

open Eval in
mutual
theorem vars_annotate (o : List Var) : ∀ g : Goal, Goal.vars (Goal.annotate o g) = Goal.vars g
  | .match_ _ => rfl
  | .cmp _ _ _ => rfl
  | .call _ _ _ => rfl
  | .not l b => by simp only [Goal.annotate, Goal.vars, varsL_annotateL o [] b]
  | .scoped sl b => by simp only [Goal.annotate, Goal.vars, varsL_annotateL (o ++ sl.vars) [] b]
theorem varsL_annotateL (o b : List Var) : ∀ gs : List Goal, Goal.varsL (Goal.annotateL o b gs) = Goal.varsL gs
  | [] => rfl
  | g :: gs => by
    simp only [Goal.annotateL, Goal.varsL, vars_annotate, varsL_annotateL o (b ++ Goal.vars g) gs]
end

open Eval in
mutual
theorem annotate_idem (o : List Var) : ∀ g : Goal, Goal.annotate o (Goal.annotate o g) = Goal.annotate o g
  | .match_ _ => rfl
  | .cmp _ _ _ => rfl
  | .call _ _ _ => rfl
  | .not l b => by
    simp only [Goal.annotate, varsL_annotateL o [] b, annotateL_idem o [] b]
  | .scoped sl b => by
    simp only [Goal.annotate, annotateL_idem (o ++ sl.vars) [] b]
theorem annotateL_idem (o b : List Var) :
    ∀ gs : List Goal, Goal.annotateL o b (Goal.annotateL o b gs) = Goal.annotateL o b gs
  | [] => rfl
  | g :: gs => by
    simp only [Goal.annotateL, varsL_annotateL, vars_annotate, annotate_idem, annotateL_idem o (b ++ Goal.vars g) gs]
end

theorem annotated_annotate (q : Eval.Query) : Eval.Annotated (Eval.Query.annotate q) := by
  unfold Eval.Annotated Eval.Query.annotate
  simp only [Eval.Query.mk.injEq, true_and]
  exact annotateL_idem q.answer [] q.body

open Eval in
mutual
theorem unscoped_annotate (o : List Var) : ∀ g : Goal, Goal.unscoped (Goal.annotate o g) = Goal.unscoped g
  | .match_ _ => rfl
  | .cmp _ _ _ => rfl
  | .call _ _ _ => rfl
  | .not l b => by simp only [Goal.annotate, Goal.unscoped, unscopedL_annotateL o [] b]
  | .scoped sl b => by simp only [Goal.annotate, Goal.unscoped, unscopedL_annotateL (o ++ sl.vars) [] b]
theorem unscopedL_annotateL (o b : List Var) :
    ∀ gs : List Goal, Goal.unscopedL (Goal.annotateL o b gs) = Goal.unscopedL gs
  | [] => rfl
  | g :: gs => by
    simp only [Goal.annotateL, Goal.unscopedL, unscoped_annotate, unscopedL_annotateL o (b ++ Goal.vars g) gs]
end

open Eval in
theorem ofMatch_scope {s : Scope} {m : Query.MatchPat} {m' : Match} (h : ofMatch s m = .ok m') : m'.scope = .all := by
  unfold ofMatch at h
  by_cases hc : (m.withSubtypes && m.ty.isNone) = true
  · simp only [hc, ite_true, bind, Except.bind, throw, throwThe, MonadExcept.throw] at h
    cases h
  · simp only [hc, ite_false, bind, Except.bind, pure, Except.pure] at h
    cases h1 : ofOptSlot s m.id <;> simp only [h1] at h
    · cases h
    cases h2 : ofOptSlot s m.home <;> simp only [h2] at h
    · cases h
    cases h3 : ofOptSlot s m.ty <;> simp only [h3] at h
    · cases h
    cases h4 : ofOptSlot s m.subject <;> simp only [h4] at h
    · cases h
    cases h5 : ofOptSlot s m.object <;> simp only [h5] at h
    · cases h
    cases h
    rfl

open Eval in
theorem ofCall_unscoped {s : Scope} {p : Id} {args : List Query.Term} {g : Goal} (h : ofCall s p args = .ok g) :
    Goal.unscoped g = true := by
  unfold ofCall at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases ha : args.mapM (ofTerm s) with
  | error e => simp [ha] at h
  | ok as =>
    simp only [ha] at h
    iterate 20 (all_goals (try split at h))
    all_goals first | (cases h; rfl) | (simp [throw, throwThe, MonadExcept.throw] at h)

open Eval in
theorem unscopedL_append (l l' : List Goal) :
    Goal.unscopedL (l ++ l') = (Goal.unscopedL l && Goal.unscopedL l') := by
  induction l with
  | nil => simp [Goal.unscopedL]
  | cons g gs ih => simp [Goal.unscopedL, ih, Bool.and_assoc]

open Eval in
mutual
theorem ofGoal_unscoped (s : Scope) : ∀ (g : Query.Goal) (gs : List Goal), ofGoal s g = .ok gs →
    Goal.unscopedL gs = true
  | .match_ m, gs, h => by
    simp only [ofGoal, bind, Except.bind] at h
    cases hm : ofMatch s m with
    | error e => simp [hm] at h
    | ok m' =>
      simp only [hm, pure, Except.pure] at h
      cases h
      simp [Goal.unscopedL, Goal.unscoped, ofMatch_scope hm]
  | .call p args, gs, h => by
    simp only [ofGoal, bind, Except.bind] at h
    cases hc : ofCall s p args with
    | error e => simp [hc] at h
    | ok g' =>
      simp only [hc, pure, Except.pure] at h
      cases h
      simp [Goal.unscopedL, ofCall_unscoped hc]
  | .or _ _, gs, h => by simp [ofGoal, throw, throwThe, MonadExcept.throw] at h
  | .not b, gs, h => by
    simp only [ofGoal, bind, Except.bind] at h
    cases hb : ofGoals s b with
    | error e => simp [hb] at h
    | ok body =>
      simp only [hb, pure, Except.pure] at h
      cases h
      simp [Goal.unscopedL, Goal.unscoped, ofGoals_unscoped s b body hb]
  | .pi _ _, gs, h => by simp [ofGoal, throw, throwThe, MonadExcept.throw] at h
  | .sigma _ _, gs, h => by simp [ofGoal, throw, throwThe, MonadExcept.throw] at h
  | .hyp _ _, gs, h => by simp [ofGoal, throw, throwThe, MonadExcept.throw] at h
  | .within sc b, gs, h => by
    simp only [ofGoal, bind, Except.bind] at h
    cases hb : ofGoals s b with
    | error e => simp [hb] at h
    | ok body =>
      simp only [hb] at h
      have hbody := ofGoals_unscoped s b body hb
      iterate 6 (all_goals (try split at h))
      all_goals first
        | (simp only [pure, Except.pure] at h; cases h; simp [Goal.unscopedL, Goal.unscoped, hbody]; done)
        | (simp only [pure, Except.pure] at h; cases h; exact hbody)
        | (simp [bind, Except.bind] at h; split at h <;> (simp only [pure, Except.pure] at h; first | (cases h; simp [Goal.unscopedL, Goal.unscoped, hbody]) | cases h))
        | (cases h)
theorem ofGoals_unscoped (s : Scope) : ∀ (gs : List Query.Goal) (hs : List Goal), ofGoals s gs = .ok hs →
    Goal.unscopedL hs = true
  | [], hs, h => by simp [ofGoals, pure, Except.pure] at h; subst h; rfl
  | g :: gs, hs, h => by
    simp only [ofGoals, bind, Except.bind] at h
    cases h1 : ofGoal s g with
    | error e => simp [h1] at h
    | ok a =>
      simp only [h1] at h
      cases h2 : ofGoals s gs with
      | error e => simp [h2] at h
      | ok b =>
        simp only [h2, pure, Except.pure] at h
        cases h
        rw [unscopedL_append, ofGoal_unscoped s g a h1, ofGoals_unscoped s gs b h2]
        rfl
end

open Eval in
theorem ofDecoded_annotated {s : Scope} {c : Query.Clause} {q : Query} (h : ofDecoded s c = .ok q) :
    Annotated q ∧ Goal.unscopedL q.body = true := by
  obtain ⟨p, args, body⟩ := c
  simp only [ofDecoded, bind, Except.bind] at h
  cases hv : args.mapM headVar with
  | error e => simp [hv] at h
  | ok vs =>
    simp only [hv] at h
    cases hb : ofGoals s body with
    | error e => simp [hb] at h
    | ok gs =>
      simp only [hb, pure, Except.pure] at h
      cases h
      refine ⟨annotated_annotate _, ?_⟩
      simp only [Query.annotate]
      rw [unscopedL_annotateL]
      exact ofGoals_unscoped s body gs hb

end NoCallProof

end Metastrudel.Datalog
