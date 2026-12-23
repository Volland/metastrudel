import Metastrudel.Datalog.Program
import Metastrudel.Frontend.Sparql.GuardName

/-!
# The meaning of the goals the translator writes

Task 4.1 (add-query-frontends-proofs). `GSat V D s ρ g`: the goal `g` holds in scope `s` of
the view `V` under the valuation `ρ`, where `D p s ts` says that the predicate `p` holds of
`ts` in `s`. It is the meaning of the lowered goal (`gsat_lower`), it follows a renaming of
the variables (`gsat_rename`) and a replacement of the predicate ids (`gsat_subst`): the two
things `nameDefs` does to a definition.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Query (Goal Clause Slot)

/-- What each predicate holds of, in each scope. -/
abbrev Den := Id → Scope → List Term → Prop

/-- The meaning of a literal without a body. -/
def LeafSat (V : List Element) (D : Den) (s : Scope) (τ : Eval.Subst) : Lit → Prop
  | .match_ m => ∃ e ∈ factsV V s m, MatchSat V s τ m e
  | .call p args => if p = Eval.Builtin.of then OfSat V s τ args else ∃ ts, D p s ts ∧ args.mapM (·.get s τ) = some ts
  | .cmp op x y => ∃ t u, x.get s τ = some t ∧ y.get s τ = some u ∧ Eval.cmp op t u = true
  | _ => False

mutual
def GSat (V : List Element) (D : Den) (s : Scope) (ρ : Nat → Term) : Goal → Prop
  | .match_ m => LeafSat V D s (tot ρ) (.match_ (lowerMatch m))
  | .call p args => ∃ l, lowerCall p args = .ok l ∧ LeafSat V D s (tot ρ) l
  | .or a b => GSatL V D s ρ a ∨ GSatL V D s ρ b
  | .not b => ¬ GSatL V D s ρ b
  | .within m b => ∃ s', scopeOf s (tot ρ) (lowerSlot m) = some s' ∧ isContextB V s' = true ∧ GSatL V D s' ρ b
  | _ => False
def GSatL (V : List Element) (D : Den) (s : Scope) (ρ : Nat → Term) : List Goal → Prop
  | [] => True
  | g :: gs => GSat V D s ρ g ∧ GSatL V D s ρ gs
end

section
variable {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term}

theorem gsatL_iff : ∀ {gs : List Goal}, GSatL V D s ρ gs ↔ ∀ g ∈ gs, GSat V D s ρ g
  | [] => by simp [GSatL]
  | g :: gs => by simp [GSatL, gsatL_iff (gs := gs)]

theorem gsatL_append (a b : List Goal) : GSatL V D s ρ (a ++ b) ↔ GSatL V D s ρ a ∧ GSatL V D s ρ b := by
  simp only [gsatL_iff, List.mem_append, or_imp, forall_and]

/-- The order of the goals does not matter. -/
theorem gsatL_order (gs : List Goal) : GSatL V D s ρ (orderGoals gs) ↔ GSatL V D s ρ gs := by
  simp only [gsatL_iff]
  refine forall_congr' fun g => ?_
  have : g ∈ orderGoals gs ↔ g ∈ gs := by
    simp only [orderGoals, List.mem_append, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro h
      have : goalRank g = 0 ∨ goalRank g = 1 ∨ goalRank g = 2 := by
        unfold goalRank; split <;> (try split) <;> simp
      rcases this with e | e | e <;> simp [h, e]
  rw [this]
end

/-! ## Lowering -/

/-- The environment that reads the interpretation of a fact set. -/
def denOf (I : FactSet) : Den := fun p s ts => (s, p, ts) ∈ I

theorem lowerCall_leaf {p : Id} {args : List QTerm} {l : Lit} (h : lowerCall p args = .ok l) :
    (∃ op x y, l = .cmp op x y) ∨ ∃ as, l = .call p as := by
  simp only [lowerCall, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i as _
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        repeat' split
        all_goals first
          | exact Or.inr ⟨_, rfl⟩
          | exact Or.inl ⟨_, _, _, rfl⟩

theorem leaf_sat {E : Datalog.Env} {I : FactSet} (h1 : E.pos = I) (h2 : E.neg = I) (b : Bool) (s : Scope) (τ : Eval.Subst) {l : Lit}
    (hl : (∃ m, l = .match_ m) ∨ (∃ op x y, l = .cmp op x y) ∨ ∃ p as, l = .call p as) :
    Lit.Sat E b s τ l ↔ LeafSat E.V (denOf I) s τ l := by
  rcases hl with ⟨m, rfl⟩ | ⟨op, x, y, rfl⟩ | ⟨p, as, rfl⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · simp only [Lit.Sat, LeafSat, denOf, h1, h2, ite_self]

mutual
theorem gsat_lower {E : Datalog.Env} {I : FactSet} (h1 : E.pos = I) (h2 : E.neg = I) {ρ : Nat → Term} :
    ∀ (g : Goal) (l : Lit) (b : Bool) (s : Scope), lowerGoal g = .ok l →
      (Lit.Sat E b s (tot ρ) l ↔ GSat E.V (denOf I) s ρ g)
  | .match_ m, l, b, s, h => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact leaf_sat h1 h2 b s _ (Or.inl ⟨_, rfl⟩)
  | .call p args, l, b, s, h => by
    simp only [lowerGoal] at h
    simp only [GSat, h, Except.ok.injEq, exists_eq_left']
    refine leaf_sat h1 h2 b s _ (Or.inr ?_)
    exact (lowerCall_leaf h).imp id fun ⟨as, e⟩ => ⟨p, as, e⟩
  | .or x y, l, b, s, h => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i lx hx
      split at h
      · cases h
      · rename_i ly hy
        cases h
        simp only [Lit.Sat, GSat, gsatL_lower h1 h2 x lx b s hx, gsatL_lower h1 h2 y ly b s hy]
  | .not x, l, b, s, h => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i lx hx
      cases h
      simp only [Lit.Sat, GSat, gsatL_lower h1 h2 x lx true s hx]
  | .within m x, l, b, s, h => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i lx hx
      cases h
      simp only [Lit.Sat, GSat]
      exact exists_congr fun s' => and_congr_right fun _ => and_congr_right fun _ => gsatL_lower h1 h2 x lx b s' hx
  | .pi _ _, l, _, _, h => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
  | .sigma _ _, l, _, _, h => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
  | .hyp _ _, l, _, _, h => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
theorem gsatL_lower {E : Datalog.Env} {I : FactSet} (h1 : E.pos = I) (h2 : E.neg = I) {ρ : Nat → Term} :
    ∀ (gs : List Goal) (ls : List Lit) (b : Bool) (s : Scope), lowerGoals gs = .ok ls →
      (Lit.SatL E b s (tot ρ) ls ↔ GSatL E.V (denOf I) s ρ gs)
  | [], ls, _, _, h => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at h; subst h; exact Iff.rfl
  | g :: gs, ls, b, s, h => by
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i l hl
      split at h
      · cases h
      · rename_i ls' hls
        cases h
        simp only [Lit.SatL, GSatL, gsat_lower h1 h2 g l b s hl, gsatL_lower h1 h2 gs ls' b s hls]
end

/-! ## Renaming the variables -/

theorem get_ren (r : Nat → Nat) (s : Scope) (ρ : Nat → Term) (x : DTerm) :
    (x.ren r).get s (tot ρ) = x.get s (tot (ρ ∘ r)) := by cases x <;> rfl

theorem optSat_ren (r : Nat → Nat) (s : Scope) (ρ : Nat → Term) (o : Option DTerm) (t : Term) :
    optSat s (tot ρ) (o.map (·.ren r)) t ↔ optSat s (tot (ρ ∘ r)) o t := by
  cases o with
  | none => simp [optSat]
  | some x => simp only [optSat, Option.map_some, Option.some.injEq, forall_eq', get_ren]

theorem mapM_ren (r : Nat → Nat) (s : Scope) (ρ : Nat → Term) : ∀ as : List DTerm,
    (as.map (·.ren r)).mapM (·.get s (tot ρ)) = as.mapM (·.get s (tot (ρ ∘ r)))
  | [] => rfl
  | a :: as => by simp only [List.map_cons, List.mapM_cons, get_ren, mapM_ren r s ρ as]

theorem ofSat_ren (r : Nat → Nat) (V : List Element) (s : Scope) (ρ : Nat → Term) (as : List DTerm) :
    OfSat V s (tot ρ) (as.map (·.ren r)) ↔ OfSat V s (tot (ρ ∘ r)) as := by
  match as with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact Iff.rfl
  | [sc, x, t] => cases sc <;> simp only [List.map_cons, List.map_nil, OfSat, get_ren] <;> exact Iff.rfl

theorem leaf_ren (r : Nat → Nat) {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} (l : Lit) :
    LeafSat V D s (tot ρ) (l.ren r) ↔ LeafSat V D s (tot (ρ ∘ r)) l := by
  cases l with
  | match_ m =>
    simp only [Lit.ren, LeafSat, MatchSat, DMatch.ren, optSat_ren, Option.map_eq_none_iff, Option.map_eq_some_iff,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, get_ren]
    exact Iff.rfl
  | call p as => simp only [Lit.ren, LeafSat, mapM_ren, ofSat_ren]
  | cmp op x y => simp only [Lit.ren, LeafSat, get_ren]
  | _ => simp only [Lit.ren, LeafSat]

theorem scopeOf_ren (r : Nat → Nat) (s : Scope) (ρ : Nat → Term) (x : DTerm) :
    scopeOf s (tot ρ) (x.ren r) = scopeOf s (tot (ρ ∘ r)) x := by cases x <;> rfl

mutual
theorem gsat_rename (r : Nat → Nat) {V : List Element} {D : Den} {ρ : Nat → Term} : ∀ (g : Goal) (s : Scope),
    GSat V D s ρ (Query.Goal.rename r g) ↔ GSat V D s (ρ ∘ r) g
  | .match_ m, s => by
    simp only [Query.Goal.rename, GSat, lowerMatch_rename]
    exact leaf_ren r (.match_ (lowerMatch m))
  | .call p args, s => by
    simp only [Query.Goal.rename, GSat, lowerCall_rename]
    cases lowerCall p args with
    | error e => simp [Except.map]
    | ok l => simp only [Except.map, Except.ok.injEq, exists_eq_left', leaf_ren]
  | .or a b, s => by simp only [Query.Goal.rename, GSat, gsatL_rename r a s, gsatL_rename r b s]
  | .not a, s => by simp only [Query.Goal.rename, GSat, gsatL_rename r a s]
  | .within m a, s => by
    simp only [Query.Goal.rename, GSat, lowerSlot_rename, scopeOf_ren]
    exact exists_congr fun s' => and_congr_right fun _ => and_congr_right fun _ => gsatL_rename r a s'
  | .pi _ _, _ => by simp only [Query.Goal.rename, GSat]
  | .sigma _ _, _ => by simp only [Query.Goal.rename, GSat]
  | .hyp _ _, _ => by simp only [Query.Goal.rename, GSat]
theorem gsatL_rename (r : Nat → Nat) {V : List Element} {D : Den} {ρ : Nat → Term} : ∀ (gs : List Goal) (s : Scope),
    GSatL V D s ρ (Query.Goal.renameL r gs) ↔ GSatL V D s (ρ ∘ r) gs
  | [], _ => Iff.rfl
  | g :: gs, s => by simp only [Query.Goal.renameL, GSatL, gsat_rename r g s, gsatL_rename r gs s]
end

/-! ## Replacing the predicates -/

/-- The predicates with a meaning of their own, which no interpretation changes. -/
def isBuiltin (p : Id) : Prop := p.raw < 2 ^ 127

theorem builtin_small {p : Id} (h : p = Eval.Builtin.eq ∨ p = Eval.Builtin.ne ∨ p = Eval.Builtin.lt ∨ p = Eval.Builtin.le ∨
    p = Eval.Builtin.gt ∨ p = Eval.Builtin.ge ∨ p = Eval.Builtin.cut ∨ p ∈ Eval.Builtin.arithmetic ∨ p = Eval.Builtin.of) :
    isBuiltin p := by
  simp only [Eval.Builtin.arithmetic, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold isBuiltin
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> decide

/-- A Call of a predicate that is no builtin holds as the interpretation says. -/
theorem call_sat {V : List Element} {D : Den} {s : Scope} {ρ : Nat → Term} {p : Id} (hp : ¬ isBuiltin p) {args : List QTerm} :
    GSat V D s ρ (.call p args) ↔ ∃ as ts, args.mapM lowerTerm = .ok as ∧ D p s ts ∧ as.mapM (·.get s (tot ρ)) = some ts := by
  have ne : ∀ q, isBuiltin q → p ≠ q := fun q hq e => hp (e ▸ hq)
  have hb := @builtin_small
  simp only [GSat]
  cases hm : args.mapM lowerTerm with
  | error e =>
    have : lowerCall p args = .error e := by simp [lowerCall, hm, bind, Except.bind]
    simp [this]
  | ok as =>
    rw [lowerCall_of_ok p args as hm, if_neg (ne _ (hb (by simp))), if_neg (fun h => hp (hb (by simp [h])))]
    have : callLit p as = .call p as := by
      simp only [callLit, ne _ (hb (p := Eval.Builtin.eq) (by simp)), ne _ (hb (p := Eval.Builtin.ne) (by simp)),
        ne _ (hb (p := Eval.Builtin.lt) (by simp)), ne _ (hb (p := Eval.Builtin.le) (by simp)),
        ne _ (hb (p := Eval.Builtin.gt) (by simp)), ne _ (hb (p := Eval.Builtin.ge) (by simp)), ite_false]
    simp only [this, Except.ok.injEq, exists_eq_left', LeafSat, ne _ (hb (p := Eval.Builtin.of) (by simp)), ite_false]
    constructor
    · rintro ⟨ts, h⟩; exact ⟨as, ts, rfl, h⟩
    · rintro ⟨_, ts, rfl, h⟩; exact ⟨ts, h⟩

/-- What a replacement of the ids must do for the calls it meets: keep the builtins, and give
every other predicate one that means the same and is no builtin. -/
def IdsOk (D D' : Den) (f : Id → Id) (ps : List Id) : Prop :=
  ∀ p ∈ ps, (isBuiltin p → f p = p) ∧ (¬ isBuiltin p → ¬ isBuiltin (f p) ∧ ∀ s ts, D p s ts ↔ D' (f p) s ts)

theorem leaf_builtin {V : List Element} {D D' : Den} {s : Scope} {ρ : Nat → Term} {p : Id} {args : List QTerm}
    (h : isBuiltin p) (hD : ∀ s ts, D p s ts ↔ D' p s ts) : GSat V D s ρ (.call p args) ↔ GSat V D' s ρ (.call p args) := by
  simp only [GSat]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  rcases lowerCall_leaf hl with ⟨_, _, _, rfl⟩ | ⟨as, rfl⟩
  · exact Iff.rfl
  · simp only [LeafSat, hD]

mutual
theorem gsat_subst {V : List Element} {D D' : Den} {f : Id → Id} {ρ : Nat → Term}
    (hB : ∀ p, isBuiltin p → ∀ s ts, D p s ts ↔ D' p s ts) : ∀ (g : Goal) (s : Scope),
    IdsOk D D' f (goalCalls g) → (GSat V D' s ρ (substG f g) ↔ GSat V D s ρ g)
  | .match_ m, s, _ => Iff.rfl
  | .call p args, s, h => by
    obtain ⟨h1, h2⟩ := h p (by simp [goalCalls])
    simp only [substG]
    by_cases hb : isBuiltin p
    · rw [h1 hb]; exact (leaf_builtin hb (hB p hb)).symm
    · obtain ⟨h3, h4⟩ := h2 hb
      rw [call_sat hb, call_sat h3]
      simp only [h4]
  | .or a b, s, h => by
    simp only [goalCalls] at h
    simp only [substG, GSat, gsatL_subst hB a s fun p hp => h p (List.mem_append_left _ hp),
      gsatL_subst hB b s fun p hp => h p (List.mem_append_right _ hp)]
  | .not a, s, h => by simp only [substG, GSat, gsatL_subst hB a s (by simpa [goalCalls] using h)]
  | .within m a, s, h => by
    simp only [substG, GSat]
    exact exists_congr fun s' => and_congr_right fun _ => and_congr_right fun _ => gsatL_subst hB a s' (by simpa [goalCalls] using h)
  | .pi _ _, _, _ => by simp only [substG, GSat]
  | .sigma _ _, _, _ => by simp only [substG, GSat]
  | .hyp _ _, _, _ => by simp only [substG, GSat]
theorem gsatL_subst {V : List Element} {D D' : Den} {f : Id → Id} {ρ : Nat → Term}
    (hB : ∀ p, isBuiltin p → ∀ s ts, D p s ts ↔ D' p s ts) : ∀ (gs : List Goal) (s : Scope),
    IdsOk D D' f (goalsCalls gs) → (GSatL V D' s ρ (substL f gs) ↔ GSatL V D s ρ gs)
  | [], _, _ => Iff.rfl
  | g :: gs, s, h => by
    simp only [goalsCalls] at h
    simp only [substL, GSatL, gsat_subst hB g s fun p hp => h p (List.mem_append_left _ hp),
      gsatL_subst hB gs s fun p hp => h p (List.mem_append_right _ hp)]
end

end Metastrudel.Frontend.Sparql
