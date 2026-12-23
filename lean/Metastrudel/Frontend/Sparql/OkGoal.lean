import Metastrudel.Frontend.Sparql.OkWalk
import Metastrudel.Frontend.Sparql.SafeOrder
import Metastrudel.Frontend.Sparql.RenameSafe
import Metastrudel.Datalog.Route

/-!
# Ordered safety of the goals the translator emits

Task 3.3, stage 5b (add-query-frontends). `GOk B gs B'` says the goals `gs` lower and pass
the check of `OkWalk.lean` with `B` bound before them and `B'` bound after. It composes along
`++`, a `within` passes its body's result on, and `orderGoals` of goals whose positive part
passes and whose comparisons and negations are inert over what it binds passes too. A clause
whose body passes and whose head variables are in the result is in the fragment.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal Clause)

/-- What the translator may call: a placeholder of a definition, or a builtin. No id a
definition is given (`2^127` to `2^128`) is either. -/
def CallOk (p : Id) : Prop := phBase ≤ p.raw ∨ p.raw < 2 ^ 127

def CallsOk (gs : List Goal) : Prop := ∀ p ∈ goalsCalls gs, CallOk p

theorem goalsCalls_append : ∀ a b : List Goal, goalsCalls (a ++ b) = goalsCalls a ++ goalsCalls b
  | [], _ => rfl
  | g :: a, b => by simp [goalsCalls, goalsCalls_append a b]

/-- The goals `gs` lower and pass the check from `B` to `B'`, and call only what they may. -/
def GOk (B : List Nat) (gs : List Goal) (B' : List Nat) : Prop :=
  ∃ ls, lowerGoals gs = .ok ls ∧ Lit.okAfterL B ls = some B' ∧ CallsOk gs

theorem CallsOk.append {a b : List Goal} (ha : CallsOk a) (hb : CallsOk b) : CallsOk (a ++ b) := by
  intro p hp
  rw [goalsCalls_append] at hp
  exact (List.mem_append.mp hp).elim (ha p) (hb p)

theorem GOk_nil (B : List Nat) : GOk B [] B := ⟨[], rfl, rfl, by simp [CallsOk, goalsCalls]⟩

theorem okAfterL_append : ∀ (B : List Nat) (a b : List Lit) (B1 B2 : List Nat),
    Lit.okAfterL B a = some B1 → Lit.okAfterL B1 b = some B2 → Lit.okAfterL B (a ++ b) = some B2
  | B, [], b, B1, B2, ha, hb => by
    simp only [Lit.okAfterL, Option.some.injEq] at ha; subst ha; simpa using hb
  | B, l :: a, b, B1, B2, ha, hb => by
    simp only [Lit.okAfterL] at ha
    cases hl : Lit.okAfter B l with
    | none => simp [hl] at ha
    | some B3 =>
      simp only [hl] at ha
      simp only [List.cons_append, Lit.okAfterL, hl]
      exact okAfterL_append B3 a b B1 B2 ha hb

theorem GOk_append {B B1 B2 : List Nat} {a b : List Goal} (ha : GOk B a B1) (hb : GOk B1 b B2) :
    GOk B (a ++ b) B2 := by
  obtain ⟨la, h1, h2, c1⟩ := ha
  obtain ⟨lb, h3, h4, c2⟩ := hb
  exact ⟨la ++ lb, lowerGoals_append _ _ _ _ h1 h3, okAfterL_append B la lb B1 B2 h2 h4, c1.append c2⟩

theorem GOk_within {B B' : List Nat} (s : Query.Slot) (b : List Goal)
    (hs : ∀ v ∈ (lowerSlot s).vars, v ∈ B) (h : GOk B b B') : GOk B [.within s b] B' := by
  obtain ⟨ls, h1, h2, hc⟩ := h
  refine ⟨[.scoped (lowerSlot s) ls], ?_, ?_, by simpa [CallsOk, goalsCalls, goalCalls] using hc⟩
  · simp [lowerGoals, lowerGoal, h1, bind, Except.bind, pure, Except.pure]
  · have : (lowerSlot s).vars.all B.contains = true := by
      simpa [List.all_eq_true] using hs
    simp [Lit.okAfterL, Lit.okAfter, this, h2]

theorem GOk_match {B : List Nat} (m : Query.MatchPat) : GOk B [.match_ m] (B ++ (lowerMatch m).vars) :=
  ⟨[.match_ (lowerMatch m)], by simp [lowerGoals, lowerGoal, bind, Except.bind, pure, Except.pure],
    by simp [Lit.okAfterL, Lit.okAfter], by simp [CallsOk, goalsCalls, goalCalls]⟩

/-- Goals each of which is inert over `B` (a comparison or a negation of positive goals whose
variables are in `B`) pass with `B` unchanged. -/
theorem GOk_inert (B : List Nat) : ∀ gs : List Goal, (∀ g ∈ gs, GOk B [g] B) → GOk B gs B
  | [], _ => GOk_nil B
  | g :: gs, h => by
    have h1 : GOk B [g] B := h g (by simp)
    have h2 := GOk_inert B gs (fun x hx => h x (by simp [hx]))
    simpa using GOk_append h1 h2

/-- `orderGoals` of goals whose positive part passes, with every comparison and negation
inert over what that part binds. -/
theorem orderGoals_ok (gs : List Goal) (Bp : List Nat)
    (hpos : GOk [] (gs.filter (goalRank · == 0)) Bp)
    (hin : ∀ g ∈ gs, goalRank g ≠ 0 → GOk Bp [g] Bp) :
    GOk [] (orderGoals gs) Bp := by
  unfold orderGoals
  have h1 : GOk Bp (gs.filter (goalRank · == 1)) Bp :=
    GOk_inert Bp _ (fun g hg => by
      simp only [List.mem_filter, beq_iff_eq] at hg
      exact hin g hg.1 (by omega))
  have h2 : GOk Bp (gs.filter (goalRank · == 2)) Bp :=
    GOk_inert Bp _ (fun g hg => by
      simp only [List.mem_filter, beq_iff_eq] at hg
      exact hin g hg.1 (by omega))
  exact GOk_append (GOk_append hpos h1) h2


theorem termReasons_of_lower : ∀ (t : Query.Term) (d : DTerm), lowerTerm t = .ok d → termReasons t = []
  | .var _, _, _ => rfl
  | .const _, _, _ => rfl
  | .val _, _, _ => rfl
  | .app _ _, d, h => by simp [lowerTerm, throw, throwThe, MonadExceptOf.throw] at h
  | .lam _ _, d, h => by simp [lowerTerm, throw, throwThe, MonadExceptOf.throw] at h

theorem termsReasons_of_mapM : ∀ (ts : List Query.Term) (ds : List DTerm),
    ts.mapM lowerTerm = .ok ds → termsReasons ts = []
  | [], _, _ => rfl
  | t :: ts, ds, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases h1 : lowerTerm t with
    | error e => simp [h1] at h
    | ok x =>
      cases h2 : ts.mapM lowerTerm with
      | error e => simp [h1, h2] at h
      | ok ys =>
        simp only [termsReasons, termReasons_of_lower t x h1, termsReasons_of_mapM ts ys h2,
          List.append_nil]

theorem callReasons_of_lower (p : Id) (args : List Query.Term) (l : Lit)
    (h : lowerCall p args = .ok l) : callReasons p ++ termsReasons args = [] := by
  cases hm : args.mapM lowerTerm with
  | error e => simp [lowerCall, hm, bind, Except.bind] at h
  | ok as =>
    rw [lowerCall_of_ok p args as hm] at h
    by_cases hc : p = Eval.Builtin.cut
    · simp [hc] at h
    by_cases ha : p ∈ Eval.Builtin.arithmetic
    · simp [hc, ha] at h
    have ha' : ¬ (Eval.Builtin.arithmetic.contains p = true) := by simpa [List.contains_iff_mem] using ha
    simp [callReasons, hc, ha, termsReasons_of_mapM args as hm]

mutual
theorem goalReasons_of_lower : ∀ (g : Goal) (l : Lit), lowerGoal g = .ok l → goalReasons g = []
  | .match_ _, _, _ => rfl
  | .call p args, l, h => callReasons_of_lower p args l h
  | .or a b, l, h => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    cases h1 : lowerGoals a with
    | error e => simp [h1] at h
    | ok x =>
      cases h2 : lowerGoals b with
      | error e => simp [h1, h2] at h
      | ok y =>
        simp only [goalReasons, goalsReasons_of_lower a x h1, goalsReasons_of_lower b y h2, List.append_nil]
  | .not b, l, h => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    cases h1 : lowerGoals b with
    | error e => simp [h1] at h
    | ok x => simp only [goalReasons, goalsReasons_of_lower b x h1]
  | .pi _ _, _, h => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
  | .sigma _ _, _, h => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
  | .hyp _ _, _, h => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
  | .within s b, l, h => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    cases h1 : lowerGoals b with
    | error e => simp [h1] at h
    | ok x => simp only [goalReasons, goalsReasons_of_lower b x h1]
theorem goalsReasons_of_lower : ∀ (gs : List Goal) (ls : List Lit), lowerGoals gs = .ok ls → goalsReasons gs = []
  | [], _, _ => rfl
  | g :: gs, ls, h => by
    obtain ⟨l, ls', h1, h2, rfl⟩ := lowerGoals_cons h
    simp only [goalsReasons, goalReasons_of_lower g l h1, goalsReasons_of_lower gs ls' h2, List.append_nil]
end

/-- A clause whose body passes the check, with every head variable bound by it, is in the fragment. -/
theorem inFragment_of_GOk (h p : Id) (args : List Query.Term) (body : List Goal) (as : List DTerm)
    (B' : List Nat) (hargs : args.mapM lowerTerm = .ok as) (hb : GOk [] body B')
    (hh : ∀ v ∈ as.flatMap DTerm.vars, v ∈ B') : InFragment h (Clause.mk p args body) := by
  obtain ⟨ls, h1, h2, _⟩ := hb
  have hr : lowerReason? (Clause.mk p args body) = none := by
    simp [lowerReason?, clauseReasons, termsReasons_of_mapM args as hargs,
      goalsReasons_of_lower body ls h1]
  refine ⟨⟨p, as, ls, h⟩, ?_, ?_⟩
  · simp only [lower, hr, Clause.args, Clause.body, Clause.pred, hargs, h1, bind, Except.bind, pure, Except.pure]
  · exact orderedSafe_of_okAfter _ B' h2 (by simpa [DClause.headVars] using hh)

end Metastrudel.Frontend.Sparql

