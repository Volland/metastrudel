import Metastrudel.Datalog
import Metastrudel.Normalize
import Metastrudel.Frontend.Sparql.SafeOrder

/-!
# Ordered safety is invariant under an injective renaming of variables

Task 3.3, stage 4a (add-query-frontends). `canonClause` renumbers the variables of every
translated clause by binding order, and `sparql_translate_rename` compares two translations
up to such a renumbering. The Datalog half of both is here: renaming the variables of a
lowered clause by an injective function `r` renames, and does not change, what the walk of
`OrderedSafe` finds (the bound set and the unsafe uses), so the clause is ordered-safe
exactly when its renaming is.
-/
namespace Metastrudel.Datalog

def DTerm.ren (r : Nat → Nat) : DTerm → DTerm
  | .var i => .var (r i)
  | t => t

def DMatch.ren (r : Nat → Nat) (m : DMatch) : DMatch :=
  { m with id := m.id.map (·.ren r), home := m.home.map (·.ren r), ty := m.ty.map (·.ren r),
           subject := m.subject.map (·.ren r), object := m.object.map (·.ren r) }

mutual
def Lit.ren (r : Nat → Nat) : Lit → Lit
  | .match_ m => .match_ (m.ren r)
  | .call p as => .call p (as.map (·.ren r))
  | .neg b => .neg (Lit.renL r b)
  | .or l rr => .or (Lit.renL r l) (Lit.renL r rr)
  | .cmp op a b => .cmp op (a.ren r) (b.ren r)
  | .scoped m b => .scoped (m.ren r) (Lit.renL r b)
def Lit.renL (r : Nat → Nat) : List Lit → List Lit
  | [] => []
  | l :: ls => Lit.ren r l :: Lit.renL r ls
end

section
variable {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y)
include hr

theorem contains_map (xs : List Nat) (x : Nat) : (xs.map r).contains (r x) = xs.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    exact hr _ _ h ▸ ha
  · intro h
    exact ⟨x, h, rfl⟩

theorem unbound_map (b vs : List Nat) : unbound (b.map r) (vs.map r) = (unbound b vs).map r := by
  unfold unbound
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp, contains_map hr]

omit hr in
theorem DTerm.vars_ren (t : DTerm) : (t.ren r).vars = t.vars.map r := by
  cases t <;> simp [DTerm.ren, DTerm.vars]

theorem DTerm.boundIn_ren (b : List Nat) (t : DTerm) : (t.ren r).boundIn (b.map r) = t.boundIn b := by
  cases t <;> first | rfl | exact contains_map hr _ _

omit hr in
theorem optVars_ren (o : Option DTerm) : optVars (o.map (·.ren r)) = (optVars o).map r := by
  cases o <;> simp [optVars, DTerm.vars_ren]

omit hr in
theorem DMatch.vars_ren (m : DMatch) : (m.ren r).vars = m.vars.map r := by
  simp [DMatch.ren, DMatch.vars, optVars_ren, List.map_append]

theorem eqStep_ren (b : List Nat) (x y : DTerm) :
    eqStep (b.map r) (x.ren r) (y.ren r) = ((eqStep b x y).1.map r, (eqStep b x y).2.map r) := by
  have hx := DTerm.boundIn_ren hr b x
  have hy := DTerm.boundIn_ren hr b y
  have hu := unbound_map hr b (x.vars ++ y.vars)
  simp only [DTerm.vars_ren, List.map_append] at hu
  unfold eqStep
  rw [hx, hy]
  cases x <;> cases y <;> simp_all [DTerm.ren, eqStep, DTerm.boundIn, DTerm.vars] <;>
    split <;> simp_all

omit hr in
theorem flatMap_vars_ren (as : List DTerm) :
    (as.map (·.ren r)).flatMap DTerm.vars = (as.flatMap DTerm.vars).map r := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [DTerm.vars_ren, ih, List.map_append]

theorem filter_contains_map (xs ys : List Nat) :
    (xs.map r).filter (ys.map r).contains = (xs.filter ys.contains).map r := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp only [Function.comp, contains_map hr]

omit hr in
mutual
theorem Lit.vars_ren : ∀ l : Lit, (l.ren r).vars = l.vars.map r
  | .match_ m => by simp [Lit.ren, Lit.vars, DMatch.vars_ren]
  | .call p as => by simp [Lit.ren, Lit.vars, flatMap_vars_ren]
  | .neg b => by simp [Lit.ren, Lit.vars, Lit.varsL_ren b]
  | .or l rr => by simp [Lit.ren, Lit.vars, Lit.varsL_ren l, Lit.varsL_ren rr, List.map_append]
  | .cmp op a b => by simp [Lit.ren, Lit.vars, DTerm.vars_ren, List.map_append]
  | .scoped m b => by simp [Lit.ren, Lit.vars, DTerm.vars_ren, Lit.varsL_ren b, List.map_append]
theorem Lit.varsL_ren : ∀ ls : List Lit, Lit.varsL (Lit.renL r ls) = (Lit.varsL ls).map r
  | [] => rfl
  | l :: ls => by
    simp [Lit.renL, Lit.varsL, Lit.vars_ren l, Lit.varsL_ren ls, List.map_append]
end

mutual
theorem walk_ren : ∀ (l : Lit) (outer b : List Nat),
    Lit.walk (outer.map r) (b.map r) (l.ren r) =
      ((Lit.walk outer b l).1.map r, (Lit.walk outer b l).2.map r)
  | .match_ m, outer, b => by
    simp [Lit.ren, Lit.walk, DMatch.vars_ren, List.map_append]
  | .call p as, outer, b => by
    simp [Lit.ren, Lit.walk, flatMap_vars_ren, List.map_append]
  | .cmp op x y, outer, b => by
    cases op with
    | eq => simpa [Lit.ren, Lit.walk] using eqStep_ren hr b x y
    | _ =>
      have hu := unbound_map hr b (x.vars ++ y.vars)
      simp only [DTerm.vars_ren, List.map_append] at hu
      simp [Lit.ren, Lit.walk, DTerm.vars_ren, hu, List.map_append]
  | .neg body, outer, b => by
    have h1 := filter_contains_map hr (Lit.varsL body) outer
    have h2 := unbound_map hr b ((Lit.varsL body).filter outer.contains)
    have h3 := walkL_ren body outer [] b
    simp only [Lit.ren, Lit.walk, Lit.varsL_ren, h1, h2, List.map_append]
    simp only [List.map_nil] at h3
    rw [h3]
  | .or l rr, outer, b => by
    have h1 := walkL_ren l outer [] b
    have h2 := walkL_ren rr outer [] b
    simp only [List.map_nil] at h1 h2
    simp only [Lit.ren, Lit.walk, h1, h2, filter_contains_map hr, List.map_append]
  | .scoped m body, outer, b => by
    have h1 := walkL_ren body outer [] b
    have h2 := unbound_map hr b m.vars
    simp only [List.map_nil] at h1
    simp only [Lit.ren, Lit.walk, h1, DTerm.vars_ren, h2, List.map_append]
theorem walkL_ren : ∀ (ls : List Lit) (outer pre b : List Nat),
    Lit.walkL (outer.map r) (pre.map r) (b.map r) (Lit.renL r ls) =
      ((Lit.walkL outer pre b ls).1.map r, (Lit.walkL outer pre b ls).2.map r)
  | [], outer, pre, b => by simp [Lit.renL, Lit.walkL]
  | l :: ls, outer, pre, b => by
    have e : outer.map r ++ pre.map r ++ Lit.varsL (Lit.renL r ls) =
        (outer ++ pre ++ Lit.varsL ls).map r := by
      simp [Lit.varsL_ren, List.map_append]
    have e2 : pre.map r ++ Lit.vars (l.ren r) = (pre ++ Lit.vars l).map r := by
      simp [Lit.vars_ren, List.map_append]
    have h1 := walk_ren l (outer ++ pre ++ Lit.varsL ls) b
    have h2 := walkL_ren ls outer (pre ++ Lit.vars l) (Lit.walk (outer ++ pre ++ Lit.varsL ls) b l).1
    simp only [Lit.renL, Lit.walkL, e, e2, h1]
    rw [h2]
    simp [List.map_append]
end
end


def DClause.ren (r : Nat → Nat) (c : DClause) : DClause :=
  { c with args := c.args.map (·.ren r), body := Lit.renL r c.body }

section
variable {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y)
include hr

theorem walkBody_ren (c : DClause) :
    walkBody (c.ren r) = ((walkBody c).1.map r, (walkBody c).2.map r) := by
  have hh : (c.ren r).headVars = c.headVars.map r := by
    simp [DClause.ren, DClause.headVars, flatMap_vars_ren]
  have := walkL_ren hr c.body c.headVars [] []
  have hb : (c.ren r).body = Lit.renL r c.body := rfl
  unfold walkBody
  rw [hh, hb]
  exact this

/-- Renaming the variables of a clause by an injective function keeps it ordered-safe. -/
theorem orderedSafe_ren (c : DClause) (h : OrderedSafe c) : OrderedSafe (c.ren r) := by
  obtain ⟨h1, h2⟩ := h
  have hh : (c.ren r).headVars = c.headVars.map r := by
    simp [DClause.ren, DClause.headVars, flatMap_vars_ren]
  refine ⟨by simp [walkBody_ren hr, h1], fun v hv => ?_⟩
  rw [hh, List.mem_map] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  rw [walkBody_ren hr]
  exact List.mem_map_of_mem (h2 x hx)

theorem orderedSafe_ren_iff (c : DClause) : OrderedSafe (c.ren r) ↔ OrderedSafe c := by
  constructor
  · rintro ⟨h1, h2⟩
    have hh : (c.ren r).headVars = c.headVars.map r := by
      simp [DClause.ren, DClause.headVars, flatMap_vars_ren]
    rw [walkBody_ren hr] at h1 h2
    refine ⟨by simpa using h1, fun v hv => ?_⟩
    have := h2 (r v) (by rw [hh]; exact List.mem_map_of_mem hv)
    rw [List.mem_map] at this
    obtain ⟨y, hy, e⟩ := this
    exact hr _ _ e ▸ hy
  · exact orderedSafe_ren hr c
end


/-! ## Lowering commutes with renaming -/

open Metastrudel.Query in
theorem lowerSlot_rename (r : Nat → Nat) (s : Slot) : lowerSlot (s.rename r) = (lowerSlot s).ren r := by
  cases s <;> simp [lowerSlot, Slot.rename, DTerm.ren, lowerConst] <;> split <;> rfl

open Metastrudel.Query in
theorem lowerMatch_rename (r : Nat → Nat) (m : MatchPat) :
    lowerMatch (m.rename r) = (lowerMatch m).ren r := by
  cases m
  simp [lowerMatch, MatchPat.rename, DMatch.ren, Option.map_map, Function.comp_def, lowerSlot_rename]

open Metastrudel.Query in
theorem lowerTerm_rename (r : Nat → Nat) (t : Query.Term) :
    lowerTerm (t.rename r) = (lowerTerm t).map (DTerm.ren r) := by
  cases t <;> simp [lowerTerm, Term.rename, DTerm.ren, lowerConst] <;> try (split <;> rfl)
  all_goals rfl

open Metastrudel.Query in
theorem mapM_lowerTerm_rename (r : Nat → Nat) :
    ∀ ts : List Query.Term, (Query.Term.renameL r ts).mapM lowerTerm = (ts.mapM lowerTerm).map (List.map (DTerm.ren r))
  | [] => rfl
  | t :: ts => by
    simp only [Term.renameL, List.mapM_cons, lowerTerm_rename, mapM_lowerTerm_rename r ts]
    cases lowerTerm t <;> simp [bind, Except.bind, pure, Except.pure, Except.map]
    all_goals (cases ts.mapM lowerTerm <;> simp [Except.map])


open Metastrudel.Frontend.Sparql (callLit)

private theorem ifP' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ifN' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem callLit_ren (r : Nat → Nat) (p : Id) (as : List DTerm) :
    callLit p (as.map (DTerm.ren r)) = (callLit p as).ren r := by
  have key : ∀ (k : DTerm → DTerm → Lit) (k' : DTerm → DTerm → Lit),
      (∀ a b, k' (a.ren r) (b.ren r) = (k a b).ren r) →
      (match as.map (DTerm.ren r) with | [a, b] => k' a b | _ => Lit.call p (as.map (DTerm.ren r))) =
      (match as with | [a, b] => k a b | _ => Lit.call p as).ren r := by
    intro k k' hk
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp [Lit.ren, hk]
  by_cases h1 : p = Eval.Builtin.eq
  · simp only [callLit, ifP' h1]; exact key _ _ (fun a b => rfl)
  by_cases h2 : p = Eval.Builtin.ne
  · simp only [callLit, ifN' h1, ifP' h2]; exact key _ _ (fun a b => rfl)
  by_cases h3 : p = Eval.Builtin.lt
  · simp only [callLit, ifN' h1, ifN' h2, ifP' h3]; exact key _ _ (fun a b => rfl)
  by_cases h4 : p = Eval.Builtin.le
  · simp only [callLit, ifN' h1, ifN' h2, ifN' h3, ifP' h4]; exact key _ _ (fun a b => rfl)
  by_cases h5 : p = Eval.Builtin.gt
  · simp only [callLit, ifN' h1, ifN' h2, ifN' h3, ifN' h4, ifP' h5]; exact key _ _ (fun a b => rfl)
  by_cases h6 : p = Eval.Builtin.ge
  · simp only [callLit, ifN' h1, ifN' h2, ifN' h3, ifN' h4, ifN' h5, ifP' h6]
    exact key _ _ (fun a b => rfl)
  simp only [callLit, ifN' h1, ifN' h2, ifN' h3, ifN' h4, ifN' h5, ifN' h6]
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp [Lit.ren]

theorem lowerCall_of_ok (p : Id) (args : List Query.Term) (as : List DTerm)
    (hm : args.mapM lowerTerm = .ok as) :
    lowerCall p args =
      if p = Eval.Builtin.cut then .error .cut
      else if p ∈ Eval.Builtin.arithmetic then .error .functionSymbol
      else .ok (callLit p as) := by
  by_cases hc : p = Eval.Builtin.cut
  · simp [lowerCall, hm, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  by_cases ha : p ∈ Eval.Builtin.arithmetic
  · simp [lowerCall, hm, hc, ha, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  have ha' : ¬ (Eval.Builtin.arithmetic.contains p = true) := by simpa [List.contains_iff_mem] using ha
  simp only [lowerCall, hm, hc, ha, ha', bind, Except.bind, pure, Except.pure, if_false, ite_false]
  rfl

open Metastrudel.Query in
theorem lowerCall_rename (r : Nat → Nat) (p : Id) (args : List Query.Term) :
    lowerCall p (Query.Term.renameL r args) = (lowerCall p args).map (Lit.ren r) := by
  cases hm : args.mapM lowerTerm with
  | error e =>
    have h1 : (Query.Term.renameL r args).mapM lowerTerm = .error e := by
      rw [mapM_lowerTerm_rename, hm]; rfl
    unfold lowerCall
    simp [hm, h1, bind, Except.bind, Except.map]
  | ok as =>
    have h1 : (Query.Term.renameL r args).mapM lowerTerm = .ok (as.map (DTerm.ren r)) := by
      rw [mapM_lowerTerm_rename, hm]; rfl
    rw [lowerCall_of_ok p _ _ h1, lowerCall_of_ok p _ _ hm]
    by_cases hc : p = Eval.Builtin.cut
    · simp [hc, Except.map]
    by_cases ha : p ∈ Eval.Builtin.arithmetic
    · simp [hc, ha, Except.map]
    simp [hc, ha, Except.map, callLit_ren]


open Metastrudel.Query in
mutual
theorem lowerGoal_rename (r : Nat → Nat) : ∀ g : Goal,
    lowerGoal (Goal.rename r g) = (lowerGoal g).map (Lit.ren r)
  | .match_ m => by simp [lowerGoal, Goal.rename, lowerMatch_rename, Lit.ren, Except.map, pure, Except.pure]
  | .call p args => by simp only [lowerGoal, Goal.rename, lowerCall_rename]
  | .or l rr => by
    simp only [lowerGoal, Goal.rename, lowerGoals_rename r l, lowerGoals_rename r rr]
    cases lowerGoals l <;> cases lowerGoals rr <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.ren]
  | .not b => by
    simp only [lowerGoal, Goal.rename, lowerGoals_rename r b]
    cases lowerGoals b <;> simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.ren]
  | .pi _ _ => by simp [lowerGoal, Goal.rename, throw, throwThe, MonadExceptOf.throw, Except.map]
  | .sigma _ _ => by simp [lowerGoal, Goal.rename, throw, throwThe, MonadExceptOf.throw, Except.map]
  | .hyp _ _ => by simp [lowerGoal, Goal.rename, throw, throwThe, MonadExceptOf.throw, Except.map]
  | .within s b => by
    simp only [lowerGoal, Goal.rename, lowerGoals_rename r b, lowerSlot_rename]
    cases lowerGoals b <;> simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.ren]
theorem lowerGoals_rename (r : Nat → Nat) : ∀ gs : List Goal,
    lowerGoals (Goal.renameL r gs) = (lowerGoals gs).map (Lit.renL r)
  | [] => by simp [lowerGoals, Goal.renameL, pure, Except.pure, Except.map, Lit.renL]
  | g :: gs => by
    simp only [lowerGoals, Goal.renameL, lowerGoal_rename r g, lowerGoals_rename r gs]
    cases lowerGoal g <;> cases lowerGoals gs <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.renL]
end


open Metastrudel.Query in
mutual
theorem termReasons_rename (r : Nat → Nat) : ∀ t : Query.Term,
    termReasons (Query.Term.rename r t) = termReasons t
  | .var _ => rfl
  | .const _ => rfl
  | .val _ => rfl
  | .app f args => by simp only [Query.Term.rename, termReasons, termsReasons_rename r args]
  | .lam b t => by simp only [Query.Term.rename, termReasons, termReasons_rename r t]
theorem termsReasons_rename (r : Nat → Nat) : ∀ ts : List Query.Term,
    termsReasons (Query.Term.renameL r ts) = termsReasons ts
  | [] => rfl
  | t :: ts => by simp only [Query.Term.renameL, termsReasons, termReasons_rename r t, termsReasons_rename r ts]
end

open Metastrudel.Query in
mutual
theorem goalReasons_rename (r : Nat → Nat) : ∀ g : Goal,
    goalReasons (Goal.rename r g) = goalReasons g
  | .match_ _ => rfl
  | .call p args => by simp only [Goal.rename, goalReasons, termsReasons_rename]
  | .or l rr => by simp only [Goal.rename, goalReasons, goalsReasons_rename r l, goalsReasons_rename r rr]
  | .not b => by simp only [Goal.rename, goalReasons, goalsReasons_rename r b]
  | .pi _ b => by simp only [Goal.rename, goalReasons, goalsReasons_rename r b]
  | .sigma _ b => by simp only [Goal.rename, goalReasons, goalsReasons_rename r b]
  | .hyp a b => by
    simp only [Goal.rename, goalReasons, clausesReasons_rename r a, goalsReasons_rename r b]
  | .within _ b => by simp only [Goal.rename, goalReasons, goalsReasons_rename r b]
theorem goalsReasons_rename (r : Nat → Nat) : ∀ gs : List Goal,
    goalsReasons (Goal.renameL r gs) = goalsReasons gs
  | [] => rfl
  | g :: gs => by simp only [Goal.renameL, goalsReasons, goalReasons_rename r g, goalsReasons_rename r gs]
theorem clauseReasons_rename (r : Nat → Nat) : ∀ c : Clause,
    clauseReasons (Clause.rename r c) = clauseReasons c
  | .mk p args body => by
    simp only [Clause.rename, clauseReasons, termsReasons_rename, goalsReasons_rename]
theorem clausesReasons_rename (r : Nat → Nat) : ∀ cs : List Clause,
    clausesReasons (Clause.renameL r cs) = clausesReasons cs
  | [] => rfl
  | c :: cs => by
    simp only [Clause.renameL, clausesReasons, clauseReasons_rename r c, clausesReasons_rename r cs]
end

open Metastrudel.Query in
/-- Lowering a renamed clause is the renaming of the lowered clause. -/
theorem lower_rename (r : Nat → Nat) (h : Id) (c : Clause) :
    lower h (Clause.rename r c) = (lower h c).map (DClause.ren r) := by
  cases c with
  | mk p args body =>
    have hr : lowerReason? (Clause.rename r (.mk p args body)) = lowerReason? (.mk p args body) := by
      simp only [lowerReason?, Clause.rename, clauseReasons, termsReasons_rename, goalsReasons_rename]
    unfold lower
    rw [hr]
    cases lowerReason? (.mk p args body) with
    | some e => rfl
    | none =>
      simp only [Clause.rename, Clause.args, Clause.body, Clause.pred, mapM_lowerTerm_rename, lowerGoals_rename]
      cases args.mapM lowerTerm <;> cases lowerGoals body <;>
        simp [bind, Except.bind, pure, Except.pure, Except.map, DClause.ren]


/-! ## Two renamings that agree on the variables of a clause rename it the same -/

open Metastrudel.Query

def _root_.Metastrudel.Query.Ev.idx : Ev → Nat
  | .use i | .bind i => i

theorem Slot.rename_congr (r r' : Nat → Nat) (s : Slot) (h : ∀ e ∈ s.evs, r e.idx = r' e.idx) :
    s.rename r = s.rename r' := by
  cases s <;> simp_all [Slot.rename, Slot.evs, Query.Ev.idx]

theorem optSlot_rename_congr (r r' : Nat → Nat) (o : Option Slot) (h : ∀ e ∈ optEvs o, r e.idx = r' e.idx) :
    o.map (·.rename r) = o.map (·.rename r') := by
  cases o with
  | none => rfl
  | some s => simp only [Option.map_some, Option.some.injEq]; exact Slot.rename_congr r r' s h

theorem MatchPat.rename_congr (r r' : Nat → Nat) (m : MatchPat) (h : ∀ e ∈ m.evs, r e.idx = r' e.idx) :
    m.rename r = m.rename r' := by
  have h' := fun e he => h e (by simpa [MatchPat.evs] using he)
  simp only [MatchPat.rename, MatchPat.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial, trivial⟩ <;>
    apply optSlot_rename_congr <;> intro e he <;> apply h' <;> simp [he]

mutual
theorem Term.rename_congr (r r' : Nat → Nat) : ∀ t : Query.Term,
    (∀ e ∈ t.evs, r e.idx = r' e.idx) → Query.Term.rename r t = Query.Term.rename r' t
  | .var i, h => by simpa [Query.Term.rename, Query.Term.evs, Query.Ev.idx] using h (.use i) (by simp [Query.Term.evs])
  | .const _, _ => rfl
  | .val _, _ => rfl
  | .app f args, h => by
    simp only [Query.Term.rename, Query.Term.app.injEq, true_and]
    exact Term.renameL_congr r r' args h
  | .lam b t, h => by
    have hb := h (.bind b) (by simp [Query.Term.evs])
    simp only [Query.Term.rename, Query.Term.lam.injEq]
    exact ⟨hb, Term.rename_congr r r' t (fun e he => h e (by simp [Query.Term.evs, he]))⟩
theorem Term.renameL_congr (r r' : Nat → Nat) : ∀ ts : List Query.Term,
    (∀ e ∈ Query.Term.evsL ts, r e.idx = r' e.idx) → Query.Term.renameL r ts = Query.Term.renameL r' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Query.Term.renameL, List.cons.injEq]
    exact ⟨Term.rename_congr r r' t (fun e he => h e (by simp [Query.Term.evsL, he])),
      Term.renameL_congr r r' ts (fun e he => h e (by simp [Query.Term.evsL, he]))⟩
end

mutual
theorem Goal.rename_congr (r r' : Nat → Nat) : ∀ g : Goal,
    (∀ e ∈ g.evs, r e.idx = r' e.idx) → Goal.rename r g = Goal.rename r' g
  | .match_ m, h => by
    simp only [Goal.rename, Goal.match_.injEq]; exact MatchPat.rename_congr r r' m h
  | .call p args, h => by
    simp only [Goal.rename, Goal.call.injEq, true_and]; exact Term.renameL_congr r r' args h
  | .or l rr, h => by
    simp only [Goal.rename, Goal.or.injEq]
    exact ⟨Goal.renameL_congr r r' l (fun e he => h e (by simp [Goal.evs, he])),
      Goal.renameL_congr r r' rr (fun e he => h e (by simp [Goal.evs, he]))⟩
  | .not b, h => by
    simp only [Goal.rename, Goal.not.injEq]; exact Goal.renameL_congr r r' b h
  | .pi x b, h => by
    simp only [Goal.rename, Goal.pi.injEq]
    exact ⟨h (.bind x) (by simp [Goal.evs]),
      Goal.renameL_congr r r' b (fun e he => h e (by simp [Goal.evs, he]))⟩
  | .sigma x b, h => by
    simp only [Goal.rename, Goal.sigma.injEq]
    exact ⟨h (.bind x) (by simp [Goal.evs]),
      Goal.renameL_congr r r' b (fun e he => h e (by simp [Goal.evs, he]))⟩
  | .hyp a b, h => by
    simp only [Goal.rename, Goal.hyp.injEq]
    exact ⟨Clause.renameL_congr r r' a (fun e he => h e (by simp [Goal.evs, he])),
      Goal.renameL_congr r r' b (fun e he => h e (by simp [Goal.evs, he]))⟩
  | .within s b, h => by
    simp only [Goal.rename, Goal.within.injEq]
    exact ⟨Slot.rename_congr r r' s (fun e he => h e (by simp [Goal.evs, he])),
      Goal.renameL_congr r r' b (fun e he => h e (by simp [Goal.evs, he]))⟩
theorem Goal.renameL_congr (r r' : Nat → Nat) : ∀ gs : List Goal,
    (∀ e ∈ Goal.evsL gs, r e.idx = r' e.idx) → Goal.renameL r gs = Goal.renameL r' gs
  | [], _ => rfl
  | g :: gs, h => by
    simp only [Goal.renameL, List.cons.injEq]
    exact ⟨Goal.rename_congr r r' g (fun e he => h e (by simp [Goal.evsL, he])),
      Goal.renameL_congr r r' gs (fun e he => h e (by simp [Goal.evsL, he]))⟩
theorem Clause.rename_congr (r r' : Nat → Nat) : ∀ c : Clause,
    (∀ e ∈ c.evs, r e.idx = r' e.idx) → Clause.rename r c = Clause.rename r' c
  | .mk p args body, h => by
    simp only [Clause.rename, Clause.mk.injEq, true_and]
    exact ⟨Term.renameL_congr r r' args (fun e he => h e (by simp [Clause.evs, he])),
      Goal.renameL_congr r r' body (fun e he => h e (by simp [Clause.evs, he]))⟩
theorem Clause.renameL_congr (r r' : Nat → Nat) : ∀ cs : List Clause,
    (∀ e ∈ Clause.evsL cs, r e.idx = r' e.idx) → Clause.renameL r cs = Clause.renameL r' cs
  | [], _ => rfl
  | c :: cs, h => by
    simp only [Clause.renameL, List.cons.injEq]
    exact ⟨Clause.rename_congr r r' c (fun e he => h e (by simp [Clause.evsL, he])),
      Clause.renameL_congr r r' cs (fun e he => h e (by simp [Clause.evsL, he]))⟩
end


/-! ## `canonClause` keeps a clause in the fragment -/

def sitesStep (acc : List Nat) : Ev → List Nat
  | .bind i => acc ++ [i]
  | .use i => if acc.contains i then acc else acc ++ [i]

theorem sitesStep_mono (acc : List Nat) (e : Ev) (x : Nat) (hx : x ∈ acc) : x ∈ sitesStep acc e := by
  cases e with
  | bind i => simp [sitesStep, hx]
  | use i => by_cases hc : i ∈ acc <;> simp [sitesStep, hc, hx]

theorem sitesStep_self (acc : List Nat) (e : Ev) : e.idx ∈ sitesStep acc e := by
  cases e with
  | bind i => simp [sitesStep, Query.Ev.idx]
  | use i =>
    by_cases hc : i ∈ acc <;> simp [sitesStep, hc, Query.Ev.idx]

theorem sites_foldl (es : List Ev) : ∀ acc : List Nat,
    (∀ x ∈ acc, x ∈ es.foldl sitesStep acc) ∧ (∀ e ∈ es, e.idx ∈ es.foldl sitesStep acc) := by
  induction es with
  | nil => intro acc; simp
  | cons e es ih =>
    intro acc
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (sitesStep acc e)
    refine ⟨fun x hx => ih1 x (sitesStep_mono acc e x hx), fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with he1 | he2
    · rw [he1]; exact ih1 _ (sitesStep_self acc e)
    · exact ih2 e' he2

theorem sites_mem (es : List Ev) (e : Ev) (he : e ∈ es) : e.idx ∈ sites es :=
  (sites_foldl es []).2 e he

/-- The renumbering by binding order, made injective on every variable. -/
def renumInj (perm : List Nat) (t : Nat) : Nat :=
  if perm.contains t then perm.idxOf t else perm.length + t

theorem renumInj_injective (perm : List Nat) : ∀ x y, renumInj perm x = renumInj perm y → x = y := by
  intro x y h
  simp only [renumInj, List.contains_iff_mem] at h
  by_cases hx : x ∈ perm <;> by_cases hy : y ∈ perm
  · simp only [hx, hy, ite_true] at h
    have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)
    have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy)
    rw [← a, ← b]
    simp only [h]
  · simp only [hx, hy, ite_true, ite_false] at h
    have := List.idxOf_lt_length_iff.mpr hx
    omega
  · simp only [hx, hy, ite_true, ite_false] at h
    have := List.idxOf_lt_length_iff.mpr hy
    omega
  · simp only [hx, hy, ite_false] at h
    omega

theorem canonClause_rename_eq (display : List (Nat × String)) (c : Clause) :
    (canonClause display c).1 = Clause.rename (renumInj (sites c.evs)) c := by
  unfold canonClause
  apply Clause.rename_congr
  intro e he
  have hm : e.idx ∈ sites c.evs := sites_mem c.evs e he
  simp [renum, renumInj, List.contains_iff_mem, hm]

-- @tg: implements:: [[openspec:frontends#Variable names do not change identity]] {confidence: partial}
/-- A clause renumbered by binding order is in the Datalog fragment exactly when it was. -/
theorem inFragment_canonClause (display : List (Nat × String)) (h : Id) (c : Clause) :
    InFragment h (canonClause display c).1 ↔ InFragment h c := by
  rw [canonClause_rename_eq]
  have hr := renumInj_injective (sites c.evs)
  unfold InFragment
  rw [lower_rename]
  cases hl : lower h c with
  | error e => simp [Except.map]
  | ok d =>
    simp only [Except.map, Except.ok.injEq, exists_eq_left']
    exact orderedSafe_ren_iff hr d

end Metastrudel.Datalog

