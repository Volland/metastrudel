import Metastrudel.Frontend.Sparql.RenameSafe
import Metastrudel.Frontend.Sparql.Translate

/-!
# Substituting predicate ids keeps a clause in the fragment

Task 3.3, stage 4b (add-query-frontends). `nameDefs` replaces the placeholder ids of a
definition's Calls by the ids of the earlier definitions. A Call's predicate matters to
lowering only when it is `!`, an arithmetic builtin or a comparison; the placeholders (at
least `2 ^ 136`) and the hashed ids (at least `2 ^ 127`) are none of these. So the
substitution changes no lowering reason, no literal but the predicate of a Call, and
nothing the ordered-safety walk looks at.
-/
namespace Metastrudel.Datalog

open Metastrudel.Frontend.Sparql (callLit isCmpPred substG substL)
open Metastrudel.Query (Goal Clause)

/-- A predicate that lowering treats as an ordinary Call. -/
def Plain (p : Id) : Prop :=
  p ≠ Eval.Builtin.cut ∧ p ∉ Eval.Builtin.arithmetic ∧ isCmpPred p = false

/-- A substitution of predicate ids that never turns a special predicate into another
predicate or the reverse. -/
def PredSafe (f : Id → Id) : Prop := ∀ p, f p = p ∨ (Plain p ∧ Plain (f p))

mutual
def Lit.substP (f : Id → Id) : Lit → Lit
  | .match_ m => .match_ m
  | .call p as => .call (f p) as
  | .neg b => .neg (Lit.substPL f b)
  | .or l r => .or (Lit.substPL f l) (Lit.substPL f r)
  | .cmp op a b => .cmp op a b
  | .scoped m b => .scoped m (Lit.substPL f b)
def Lit.substPL (f : Id → Id) : List Lit → List Lit
  | [] => []
  | l :: ls => Lit.substP f l :: Lit.substPL f ls
end

mutual
theorem Lit.vars_substP (f : Id → Id) : ∀ l : Lit, (l.substP f).vars = l.vars
  | .match_ _ => rfl
  | .call _ _ => rfl
  | .neg b => by simp only [Lit.substP, Lit.vars, Lit.varsL_substP f b]
  | .or l r => by simp only [Lit.substP, Lit.vars, Lit.varsL_substP f l, Lit.varsL_substP f r]
  | .cmp .. => rfl
  | .scoped m b => by simp only [Lit.substP, Lit.vars, Lit.varsL_substP f b]
theorem Lit.varsL_substP (f : Id → Id) : ∀ ls : List Lit, Lit.varsL (Lit.substPL f ls) = Lit.varsL ls
  | [] => rfl
  | l :: ls => by simp only [Lit.substPL, Lit.varsL, Lit.vars_substP f l, Lit.varsL_substP f ls]
end

mutual
theorem walk_substP (f : Id → Id) : ∀ (l : Lit) (outer b : List Nat),
    Lit.walk outer b (l.substP f) = Lit.walk outer b l
  | .match_ _, _, _ => rfl
  | .call _ _, _, _ => rfl
  | .cmp .., _, _ => rfl
  | .neg body, outer, b => by
    simp only [Lit.substP, Lit.walk, Lit.varsL_substP, walkL_substP f body outer [] b]
  | .or l r, outer, b => by
    simp only [Lit.substP, Lit.walk, walkL_substP f l outer [] b, walkL_substP f r outer [] b]
  | .scoped m body, outer, b => by
    simp only [Lit.substP, Lit.walk, walkL_substP f body outer [] b]
theorem walkL_substP (f : Id → Id) : ∀ (ls : List Lit) (outer pre b : List Nat),
    Lit.walkL outer pre b (Lit.substPL f ls) = Lit.walkL outer pre b ls
  | [], _, _, _ => rfl
  | l :: ls, outer, pre, b => by
    simp only [Lit.substPL, Lit.walkL, Lit.varsL_substP, Lit.vars_substP, walk_substP f l,
      walkL_substP f ls]
end

def DClause.substP (f : Id → Id) (c : DClause) : DClause := { c with body := Lit.substPL f c.body }

theorem orderedSafe_substP (f : Id → Id) (c : DClause) : OrderedSafe (c.substP f) ↔ OrderedSafe c := by
  have : walkBody (c.substP f) = walkBody c := walkL_substP f c.body c.headVars [] []
  simp only [OrderedSafe, this]
  rfl

theorem callLit_plain (p : Id) (as : List DTerm) (h : Plain p) : callLit p as = .call p as := by
  obtain ⟨hc, ha, hp⟩ := h
  simp only [isCmpPred, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hp
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hp
  simp [callLit, h1, h2, h3, h4, h5, h6]

theorem callLit_cases (p : Id) (as : List DTerm) :
    (∃ op x y, callLit p as = .cmp op x y) ∨ callLit p as = .call p as := by
  by_cases h1 : p = Eval.Builtin.eq
  · simp only [callLit, if_pos h1]; rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp
  by_cases h2 : p = Eval.Builtin.ne
  · simp only [callLit, if_neg h1, if_pos h2]; rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp
  by_cases h3 : p = Eval.Builtin.lt
  · simp only [callLit, if_neg h1, if_neg h2, if_pos h3]
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp
  by_cases h4 : p = Eval.Builtin.le
  · simp only [callLit, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp
  by_cases h5 : p = Eval.Builtin.gt
  · simp only [callLit, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp
  by_cases h6 : p = Eval.Builtin.ge
  · simp only [callLit, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> simp
  right
  simp only [callLit, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

theorem lowerCall_subst (f : Id → Id) (hf : PredSafe f) (p : Id) (args : List Query.Term) :
    lowerCall (f p) args = (lowerCall p args).map (Lit.substP f) := by
  cases hm : args.mapM lowerTerm with
  | error e =>
    have h1 : ∀ q, lowerCall q args = .error e := by
      intro q; unfold lowerCall; simp [hm, bind, Except.bind]
    rw [h1, h1]; rfl
  | ok as =>
    rw [lowerCall_of_ok (f p) args as hm, lowerCall_of_ok p args as hm]
    rcases hf p with h | ⟨h1, h2⟩
    · rw [h]
      by_cases hc : p = Eval.Builtin.cut
      · simp [hc, Except.map]
      by_cases ha : p ∈ Eval.Builtin.arithmetic
      · simp [hc, ha, Except.map]
      simp only [hc, ha, if_false, Except.map]
      congr 1
      rcases callLit_cases p as with ⟨op, x, y, e⟩ | e <;> simp [e, Lit.substP, h]
    · have c1 : ¬ f p = Eval.Builtin.cut := h2.1
      have c2 : f p ∉ Eval.Builtin.arithmetic := h2.2.1
      simp only [h1.1, h1.2.1, c1, c2, if_false, Except.map, callLit_plain _ _ h1,
        callLit_plain _ _ h2, Lit.substP]


theorem callReasons_subst (f : Id → Id) (hf : PredSafe f) (p : Id) : callReasons (f p) = callReasons p := by
  rcases hf p with h | ⟨h1, h2⟩
  · rw [h]
  · have c1 : ¬ f p = Eval.Builtin.cut := h2.1
    have c2 : f p ∉ Eval.Builtin.arithmetic := h2.2.1
    have a1 : ¬ p = Eval.Builtin.cut := h1.1
    have a2 : p ∉ Eval.Builtin.arithmetic := h1.2.1
    simp [callReasons, c1, c2, a1, a2, List.contains_iff_mem]

open Metastrudel.Query in
mutual
theorem goalReasons_subst (f : Id → Id) (hf : PredSafe f) : ∀ g : Goal,
    goalReasons (substG f g) = goalReasons g
  | .match_ _ => rfl
  | .call p args => by simp only [substG, goalReasons, callReasons_subst f hf]
  | .or l r => by simp only [substG, goalReasons, goalsReasons_subst f hf l, goalsReasons_subst f hf r]
  | .not b => by simp only [substG, goalReasons, goalsReasons_subst f hf b]
  | .pi _ b => by simp only [substG, goalReasons, goalsReasons_subst f hf b]
  | .sigma _ b => by simp only [substG, goalReasons, goalsReasons_subst f hf b]
  | .hyp a b => by simp only [substG, goalReasons, goalsReasons_subst f hf b]
  | .within _ b => by simp only [substG, goalReasons, goalsReasons_subst f hf b]
theorem goalsReasons_subst (f : Id → Id) (hf : PredSafe f) : ∀ gs : List Goal,
    goalsReasons (substL f gs) = goalsReasons gs
  | [] => rfl
  | g :: gs => by
    simp only [substL, goalsReasons, goalReasons_subst f hf g, goalsReasons_subst f hf gs]
end

open Metastrudel.Query in
mutual
theorem lowerGoal_subst (f : Id → Id) (hf : PredSafe f) : ∀ g : Goal,
    lowerGoal (substG f g) = (lowerGoal g).map (Lit.substP f)
  | .match_ m => by simp [lowerGoal, substG, Lit.substP, Except.map, pure, Except.pure]
  | .call p args => by simp only [lowerGoal, substG, lowerCall_subst f hf]
  | .or l r => by
    simp only [lowerGoal, substG, lowerGoals_subst f hf l, lowerGoals_subst f hf r]
    cases lowerGoals l <;> cases lowerGoals r <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.substP]
  | .not b => by
    simp only [lowerGoal, substG, lowerGoals_subst f hf b]
    cases lowerGoals b <;> simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.substP]
  | .pi _ _ => by simp [lowerGoal, substG, throw, throwThe, MonadExceptOf.throw, Except.map]
  | .sigma _ _ => by simp [lowerGoal, substG, throw, throwThe, MonadExceptOf.throw, Except.map]
  | .hyp _ _ => by simp [lowerGoal, substG, throw, throwThe, MonadExceptOf.throw, Except.map]
  | .within s b => by
    simp only [lowerGoal, substG, lowerGoals_subst f hf b]
    cases lowerGoals b <;> simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.substP]
theorem lowerGoals_subst (f : Id → Id) (hf : PredSafe f) : ∀ gs : List Goal,
    lowerGoals (substL f gs) = (lowerGoals gs).map (Lit.substPL f)
  | [] => by simp [lowerGoals, substL, pure, Except.pure, Except.map, Lit.substPL]
  | g :: gs => by
    simp only [lowerGoals, substL, lowerGoal_subst f hf g, lowerGoals_subst f hf gs]
    cases lowerGoal g <;> cases lowerGoals gs <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map, Lit.substPL]
end

open Metastrudel.Query in
/-- Substituting predicate ids in a clause's body does not change whether it is in the fragment. -/
theorem inFragment_subst (f : Id → Id) (hf : PredSafe f) (h p : Id) (args : List Query.Term)
    (body : List Goal) :
    InFragment h (Clause.mk p args (substL f body)) ↔ InFragment h (Clause.mk p args body) := by
  have hr : lowerReason? (Clause.mk p args (substL f body)) = lowerReason? (Clause.mk p args body) := by
    simp only [lowerReason?, clauseReasons, goalsReasons_subst f hf]
  unfold InFragment lower
  rw [hr]
  cases lowerReason? (Clause.mk p args body) with
  | some e => simp
  | none =>
    simp only [Clause.args, Clause.body, Clause.pred, lowerGoals_subst f hf]
    cases args.mapM lowerTerm <;> cases lowerGoals body <;>
      simp [bind, Except.bind, pure, Except.pure, Except.map]
    rename_i a b
    exact orderedSafe_substP f ⟨p, a, b, h⟩


open Metastrudel.Query in
theorem inFragment_head (h p q : Id) (args : List Query.Term) (body : List Goal) :
    InFragment h (Clause.mk p args body) ↔ InFragment h (Clause.mk q args body) := by
  unfold InFragment lower lowerReason? clauseReasons
  simp only [Clause.args, Clause.body, Clause.pred]
  cases (lowerReasons.find? (termsReasons args ++ goalsReasons body).contains) with
  | some e => simp
  | none =>
    cases args.mapM lowerTerm <;> cases lowerGoals body <;>
      simp [bind, Except.bind, pure, Except.pure, OrderedSafe, walkBody, DClause.headVars]

end Metastrudel.Datalog

namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Clause)

theorem raw_ofNat (n : Nat) : (OfNat.ofNat n : Id).raw = n := rfl

theorem hashed_plain (p : Id) (hp : 2 ^ 127 ≤ p.raw) : Plain p := by
  have c1 : p ≠ Eval.Builtin.cut := fun e => by
    subst e; exact absurd hp (by decide)
  have c2 : p ∉ Eval.Builtin.arithmetic := fun hm => by
    simp only [Eval.Builtin.arithmetic, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e | e | e | e | e <;> (subst e; exact absurd hp (by decide))
  refine ⟨c1, c2, ?_⟩
  simp only [isCmpPred, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro e <;> subst e <;> exact absurd hp (by decide)


theorem hashToId_ge (b : Bytes) : 2 ^ 127 ≤ (hashToId b).raw := by
  simp only [hashToId, Id.kindBit]
  omega

theorem auxPred_ge (H : Bytes → Bytes) (h : Id) (d : AuxDef) (k : Nat) :
    2 ^ 127 ≤ (auxPred H h d k).raw := by
  unfold auxPred Query.localId contentId
  exact hashToId_ge _

theorem getD_mem_or (ids : Array Id) (i : Nat) (p : Id) : ids.getD i p = p ∨ ids.getD i p ∈ ids := by
  unfold Array.getD
  split
  · right; exact Array.getElem_mem _
  · left; rfl

theorem predSafe_sub (ids : Array Id) (hids : ∀ x ∈ ids, 2 ^ 127 ≤ x.raw) :
    PredSafe (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) := by
  intro p
  by_cases hp : phBase ≤ p.raw
  · simp only [hp, ite_true]
    have hpl : 2 ^ 127 ≤ p.raw := by
      have : 2 ^ 127 ≤ phBase := by unfold phBase; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases getD_mem_or ids (p.raw - phBase) p with h | h
    · left; exact h
    · right; exact ⟨hashed_plain p hpl, hashed_plain _ (hids _ h)⟩
  · simp [hp]


/-- One clause of a named definition is in the fragment when the unnamed clause was. -/
theorem canonPair_fragment (f : Id → Id) (hf : PredSafe f) (display : List (Nat × String)) (h pid : Id)
    (args : List Query.Term) (body : List Query.Goal)
    (hc : InFragment h (Clause.mk auxSelf args body)) :
    InFragment h (Clause.mk pid
      (match (Query.canonClause display (Clause.mk auxSelf args (substL f body))).1 with | .mk _ a b => (a, b)).1
      (match (Query.canonClause display (Clause.mk auxSelf args (substL f body))).1 with | .mk _ a b => (a, b)).2) := by
  have e : ∃ a b, (Query.canonClause display (Clause.mk auxSelf args (substL f body))).1 =
      Clause.mk auxSelf a b := ⟨_, _, rfl⟩
  obtain ⟨a, b, e⟩ := e
  rw [e]
  show InFragment h (Clause.mk pid a b)
  rw [inFragment_head h pid auxSelf]
  rw [← e, inFragment_canonClause, inFragment_subst f hf]
  exact hc


/-- The step of `nameDefs`, as a function. -/
def nameStep (H : Bytes → Bytes) (h : Id) (display : List (Nat × String))
    (st : List Clause × Array Id × List Query.Local) (d : PDef) :
    List Clause × Array Id × List Query.Local :=
  let (cls, ids, ls) := st
  let sub : Id → Id := fun p => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p
  let canon : AuxDef := (d.clauses.map fun (args, body) =>
    match (Metastrudel.Query.canonClause display (Clause.mk auxSelf args (substL sub body))).1 with
    | .mk _ a b => (a, b)).eraseDups
  let pid := auxPred H h canon d.arity
  if ids.contains pid then (cls, ids.push pid, ls)
  else (cls ++ auxClauses H h canon d.arity, ids.push pid, ls ++ [.pred (auxName H canon) d.arity])

theorem nameDefs_eq (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef) :
    nameDefs H h display defs = defs.toList.foldl (nameStep H h display) ([], #[], []) := by
  unfold nameDefs
  rw [← Array.foldl_toList]
  rfl

theorem nameStep_fragment (H : Bytes → Bytes) (h : Id) (display : List (Nat × String))
    (st : List Clause × Array Id × List Query.Local) (d : PDef)
    (hst : (∀ cl ∈ st.1, InFragment h cl) ∧ ∀ x ∈ st.2.1, 2 ^ 127 ≤ x.raw)
    (hd : ∀ c ∈ d.clauses, InFragment h (Clause.mk auxSelf c.1 c.2)) :
    (∀ cl ∈ (nameStep H h display st d).1, InFragment h cl) ∧
      ∀ x ∈ (nameStep H h display st d).2.1, 2 ^ 127 ≤ x.raw := by
  obtain ⟨cls, ids, ls⟩ := st
  obtain ⟨h1, h2⟩ := hst
  simp only at h1 h2
  have hf := predSafe_sub ids h2
  unfold nameStep
  simp only
  have hpid := auxPred_ge H h ((d.clauses.map fun (args, body) =>
    match (Metastrudel.Query.canonClause display (Clause.mk auxSelf args
      (substL (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) body))).1 with
    | .mk _ a b => (a, b)).eraseDups) d.arity
  have hids : ∀ x ∈ ids.push (auxPred H h ((d.clauses.map fun (args, body) =>
    match (Metastrudel.Query.canonClause display (Clause.mk auxSelf args
      (substL (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) body))).1 with
    | .mk _ a b => (a, b)).eraseDups) d.arity), 2 ^ 127 ≤ x.raw := by
    intro x hx
    rw [Array.mem_push] at hx
    rcases hx with hx | rfl
    · exact h2 x hx
    · exact hpid
  have hnew : ∀ cl ∈ auxClauses H h ((d.clauses.map fun (args, body) =>
    match (Metastrudel.Query.canonClause display (Clause.mk auxSelf args
      (substL (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) body))).1 with
    | .mk _ a b => (a, b)).eraseDups) d.arity, InFragment h cl := by
    intro cl hcl
    simp only [auxClauses, AuxDef.clauses, List.mem_map, List.mem_eraseDups] at hcl
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hcl
    obtain ⟨⟨args, body⟩, hc, e⟩ := hab
    rw [← e]
    exact canonPair_fragment _ hf display h _ args body (hd _ hc)
  split
  · exact ⟨h1, hids⟩
  · refine ⟨?_, hids⟩
    intro cl hcl
    simp only [List.mem_append] at hcl
    rcases hcl with hcl | hcl
    · exact h1 cl hcl
    · exact hnew cl hcl

-- @tg: implements:: [[openspec:frontends#Translations are safe Datalog]] {confidence: partial}
theorem nameDefs_fragment (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef)
    (hd : ∀ d ∈ defs.toList, ∀ c ∈ d.clauses, InFragment h (Clause.mk auxSelf c.1 c.2)) :
    ∀ cl ∈ (nameDefs H h display defs).1, InFragment h cl := by
  rw [nameDefs_eq]
  have key : ∀ (ds : List PDef) (st : List Clause × Array Id × List Query.Local),
      ((∀ cl ∈ st.1, InFragment h cl) ∧ ∀ x ∈ st.2.1, 2 ^ 127 ≤ x.raw) →
      (∀ d ∈ ds, ∀ c ∈ d.clauses, InFragment h (Clause.mk auxSelf c.1 c.2)) →
      (∀ cl ∈ (ds.foldl (nameStep H h display) st).1, InFragment h cl) := by
    intro ds
    induction ds with
    | nil => intro st hst _; exact hst.1
    | cons d ds ih =>
      intro st hst hds
      exact ih _ (nameStep_fragment H h display st d hst (hds d (by simp))) (fun d' hd' => hds d' (by simp [hd']))
  exact key _ _ ⟨by simp, by simp⟩ hd

end Metastrudel.Frontend.Sparql

