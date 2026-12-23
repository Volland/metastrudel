import Metastrudel.Frontend.Sparql.SemName
import Metastrudel.Frontend.Sparql.GuardQuery
import Metastrudel.Frontend.Sparql.NonRec

/-!
# A translated program has a model that means its definitions

Task 4.1. The conditions of `perfect_eq` and `named_defEq` hold for the program of a list of
definitions that pass the coverage check (`ClauseOk`), whose clauses agree on their arity and
which call only earlier ones: it lowers, every clause runs, it is stratified, so it has a
perfect model, and that model satisfies the equation of every definition (`program_model`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Query (Goal Clause)

/-! ## The binding check under renaming and replacement -/

theorem all_contains_map {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y) (vs B : List Nat) :
    (vs.map r).all (B.map r).contains = vs.all B.contains := by
  rw [List.all_map]
  exact congrArg vs.all (funext fun x => contains_map hr B x)

theorem all_isPos_ren (r : Nat → Nat) : ∀ ls : List Lit, (Lit.renL r ls).all Lit.isPos = ls.all Lit.isPos
  | [] => rfl
  | l :: ls => by cases l <;> simp [Lit.renL, Lit.ren, Lit.isPos, all_isPos_ren r ls]

theorem all_isPos_subst (f : Id → Id) : ∀ ls : List Lit, (Lit.substPL f ls).all Lit.isPos = ls.all Lit.isPos
  | [] => rfl
  | l :: ls => by cases l <;> simp [Lit.substPL, Lit.substP, Lit.isPos, all_isPos_subst f ls]

mutual
theorem okAfter_ren {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y) : ∀ (l : Lit) (B : List Nat),
    Lit.okAfter (B.map r) (l.ren r) = (Lit.okAfter B l).map (List.map r)
  | .match_ m, B => by simp only [Lit.ren, Lit.okAfter, DMatch.vars_ren, Option.map_some, List.map_append]
  | .call p as, B => by
    have hv : (as.map (·.ren r)).flatMap DTerm.vars = (as.flatMap DTerm.vars).map r := by simp [flatMap_vars_ren]
    simp only [Lit.ren, Lit.okAfter, hv, all_contains_map hr]
    split
    · rfl
    · simp only [Option.map_some, List.map_append]
  | .cmp op x y, B => by
    simp only [Lit.ren, Lit.okAfter, DTerm.vars_ren, ← List.map_append, all_contains_map hr]
    split <;> rfl
  | .neg body, B => by
    simp only [Lit.ren, Lit.okAfter, Lit.varsL_ren, all_contains_map hr, all_isPos_ren]
    split <;> rfl
  | .or _ _, B => rfl
  | .scoped m body, B => by
    simp only [Lit.ren, Lit.okAfter, DTerm.vars_ren, all_contains_map hr]
    split
    · exact okAfterL_ren hr body B
    · rfl
theorem okAfterL_ren {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y) : ∀ (ls : List Lit) (B : List Nat),
    Lit.okAfterL (B.map r) (Lit.renL r ls) = (Lit.okAfterL B ls).map (List.map r)
  | [], B => rfl
  | l :: ls, B => by
    simp only [Lit.renL, Lit.okAfterL, okAfter_ren hr l B]
    cases Lit.okAfter B l with
    | none => rfl
    | some B1 => exact okAfterL_ren hr ls B1
end

mutual
theorem okAfter_subst {f : Id → Id} (hf : ∀ p, f p = Eval.Builtin.of ↔ p = Eval.Builtin.of) : ∀ (l : Lit) (B : List Nat),
    Lit.okAfter B (l.substP f) = Lit.okAfter B l
  | .match_ _, _ => rfl
  | .call p as, B => by simp only [Lit.substP, Lit.okAfter, hf]
  | .cmp .., _ => rfl
  | .neg body, B => by simp only [Lit.substP, Lit.okAfter, Lit.varsL_substP, all_isPos_subst]
  | .or _ _, _ => rfl
  | .scoped m body, B => by simp only [Lit.substP, Lit.okAfter, okAfterL_subst hf body B]
theorem okAfterL_subst {f : Id → Id} (hf : ∀ p, f p = Eval.Builtin.of ↔ p = Eval.Builtin.of) : ∀ (ls : List Lit) (B : List Nat),
    Lit.okAfterL B (Lit.substPL f ls) = Lit.okAfterL B ls
  | [], _ => rfl
  | l :: ls, B => by
    simp only [Lit.substPL, Lit.okAfterL, okAfter_subst hf l B]
    cases Lit.okAfter B l with
    | none => rfl
    | some B1 => exact okAfterL_subst hf ls B1
end

theorem subId_of {ids : Array Id} (hids : ∀ x ∈ ids, 2 ^ 127 ≤ x.raw) (p : Id) :
    subId ids p = Eval.Builtin.of ↔ p = Eval.Builtin.of := by
  have small : Eval.Builtin.of.raw < 2 ^ 127 := by decide
  constructor
  · intro h
    unfold subId at h
    split at h
    · rename_i hp
      rcases getD_mem_or ids (p.raw - phBase) p with e | e
      · rw [e] at h; exact h
      · have := hids _ e; rw [h] at this; omega
    · exact h
  · rintro rfl; exact subId_small ids small

/-- A canonical clause runs when the clause it was made from passes the check. -/
theorem canon_runs {ids : Array Id} (hids : ∀ x ∈ ids, 2 ^ 127 ≤ x.raw) {c : List QTerm × List Goal} (hc : ClauseOk c)
    {args : List QTerm} {body : List Goal}
    (e : (Metastrudel.Query.canonClause [] (Clause.mk auxSelf c.1 (substL (subId ids) c.2))).1 = .mk auxSelf args body)
    {home pid : Id} {dc : DClause} (hl : lower home (.mk pid args body) = .ok dc) : dc.Runs := by
  obtain ⟨as, B, h1, ⟨ls, h2, h3, _⟩, h4⟩ := hc
  obtain ⟨_, l2, l3⟩ := lower_parts hl
  rw [canonClause_rename_eq] at e
  generalize hrr : renumInj _ = r at e
  have hr : ∀ x y, r x = r y → x = y := by rw [← hrr]; exact renumInj_injective _
  simp only [Clause.rename, Clause.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  have l2 : (Query.Term.renameL r c.1).mapM lowerTerm = .ok dc.args := l2
  have l3 : lowerGoals (Query.Goal.renameL r (substL (subId ids) c.2)) = .ok dc.body := l3
  rw [mapM_lowerTerm_rename, h1] at l2
  have hs : lowerGoals (substL (subId ids) c.2) = (lowerGoals c.2).map (Lit.substPL (subId ids)) :=
    lowerGoals_subst _ (predSafe_sub ids hids) c.2
  rw [lowerGoals_rename, hs, h2] at l3
  simp only [Except.map, Except.ok.injEq] at l2 l3
  refine ⟨B.map r, ?_, ?_⟩
  · rw [← l3]
    have := okAfterL_ren hr (Lit.substPL (subId ids) ls) []
    rw [okAfterL_subst (subId_of hids), h3] at this
    exact this
  · rw [← l2, flatMap_vars_ren]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact List.mem_map.2 ⟨j, h4 j hj, rfl⟩

/-! ## The program is stratified -/

mutual
theorem deps_calls : ∀ (g : Goal) (l : Lit) (b : Bool), lowerGoal g = .ok l → ∀ q n, (q, n) ∈ Lit.deps b l → q ∈ goalCalls g
  | .match_ m, l, b, h, q, n, hq => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at h; subst h; simp [Lit.deps] at hq
  | .call p args, l, b, h, q, n, hq => by
    simp only [lowerGoal] at h
    rcases lowerCall_leaf h with ⟨_, _, _, rfl⟩ | ⟨as, rfl⟩
    · simp [Lit.deps] at hq
    · simp only [Lit.deps, List.mem_singleton, Prod.mk.injEq] at hq; simp [goalCalls, hq.1]
  | .or x y, l, b, h, q, n, hq => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i lx hx
      split at h
      · cases h
      · rename_i ly hy
        cases h
        simp only [Lit.deps, List.mem_append] at hq
        simp only [goalCalls, List.mem_append]
        exact hq.imp (depsL_calls x lx b hx q n) (depsL_calls y ly b hy q n)
  | .not x, l, b, h, q, n, hq => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i lx hx
      cases h
      simpa only [goalCalls] using depsL_calls x lx true hx q n (by simpa only [Lit.deps] using hq)
  | .within m x, l, b, h, q, n, hq => by
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i lx hx
      cases h
      simpa only [goalCalls] using depsL_calls x lx b hx q n (by simpa only [Lit.deps] using hq)
  | .pi _ _, l, _, h, _, _, _ => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
  | .sigma _ _, l, _, h, _, _, _ => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
  | .hyp _ _, l, _, h, _, _, _ => by simp [lowerGoal, throw, throwThe, MonadExceptOf.throw] at h
theorem depsL_calls : ∀ (gs : List Goal) (ls : List Lit) (b : Bool), lowerGoals gs = .ok ls →
    ∀ q n, (q, n) ∈ Lit.depsL b ls → q ∈ goalsCalls gs
  | [], ls, b, h, q, n, hq => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at h; subst h; simp [Lit.depsL] at hq
  | g :: gs, ls, b, h, q, n, hq => by
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i l hl
      split at h
      · cases h
      · rename_i ls' hls
        cases h
        simp only [Lit.depsL, List.mem_append] at hq
        simp only [goalsCalls, List.mem_append]
        exact hq.imp (deps_calls g l b hl q n) (depsL_calls gs ls' b hls q n)
end

theorem nonRec_stratified {cs : List Clause} (h : NonRecursive cs) {home : Id} {P : List DClause}
    (hP : ∀ dc ∈ P, ∃ c ∈ cs, lower home c = .ok dc) : Stratified P := by
  obtain ⟨rank, hr⟩ := h
  have dep : ∀ p q n, (p, q, n) ∈ edges P → (∃ c ∈ cs, c.pred = p) ∧ ((∃ d ∈ cs, d.pred = q) → rank q < rank p) := by
    intro p q n he
    simp only [edges, List.mem_flatMap] at he
    obtain ⟨dc, hdc, he⟩ := he
    split at he
    · simp at he
    · simp only [List.mem_map, Prod.mk.injEq, Prod.exists] at he
      obtain ⟨q', n', hq, rfl, rfl, rfl⟩ := he
      obtain ⟨c, hc, hl⟩ := hP dc hdc
      obtain ⟨l1, _, l3⟩ := lower_parts hl
      refine ⟨⟨c, hc, l1.symm⟩, fun hd => ?_⟩
      rw [l1]
      refine hr c hc q' ?_ hd
      have := depsL_calls c.body dc.body false l3 q' n' hq
      cases c; simpa only [clauseCalls] using this
  have star : ∀ q p, DependsStar P q p → (∃ d ∈ cs, d.pred = p) → rank p ≤ rank q ∧ ∃ d ∈ cs, d.pred = q := by
    intro q p hs
    induction hs with
    | refl => intro h; exact ⟨Nat.le_refl _, h⟩
    | step h1 _ ih =>
      intro h
      obtain ⟨n, he⟩ := h1
      obtain ⟨i1, i2⟩ := ih h
      obtain ⟨d1, d2⟩ := dep _ _ _ he
      exact ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt i1 (d2 i2)), d1⟩
  intro p q hn hs
  obtain ⟨d1, d2⟩ := dep p q true hn
  obtain ⟨s1, s2⟩ := star q p hs d1
  exact absurd (d2 s2) (by omega)

/-! ## The model -/

/-- What the translator guarantees of the definitions it writes. -/
structure DefsFine (defs : List PDef) : Prop where
  ok : ∀ d ∈ defs, ∀ c ∈ d.clauses, ClauseOk c
  arity : ∀ d ∈ defs, ∃ n, ∀ c ∈ d.clauses, c.1.length = n
  back : CallsBack defs

/-- The program of fine definitions, lowered. -/
def lowered (home : Id) (cs : List Clause) : List DClause := cs.filterMap fun c => (lower home c).toOption

theorem mem_lowered {home : Id} {cs : List Clause} {dc : DClause} : dc ∈ lowered home cs ↔ ∃ c ∈ cs, lower home c = .ok dc := by
  simp only [lowered, List.mem_filterMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  cases lower home c <;> simp [Except.toOption]

theorem renameL_length (r : Nat → Nat) (ts : List QTerm) : (Query.Term.renameL r ts).length = ts.length := by
  rw [Term.renameL_map, List.length_map]

theorem mapM_lower_length : ∀ {ts : List QTerm} {as : List DTerm}, ts.mapM lowerTerm = .ok as → as.length = ts.length
  | [], as, h => by simp [pure, Except.pure] at h; subst h; rfl
  | t :: ts, as, h => by
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i as' h'
        cases h; simp [mapM_lower_length h']

theorem program_runs (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef)
    (hn : NoClash H h defs.toList) (hd : DefsFine defs.toList) (home : Id) :
    Runs (lowered home (nameDefs H h display defs).1) := by
  -- a clause of the program with the definition's clause it is the canonical form of
  have src : ∀ dc ∈ lowered home (nameDefs H h display defs).1, ∃ x ∈ namedFrom H h #[] defs.toList, ∃ ab ∈ x.2,
      lower home (.mk x.1 ab.1 ab.2) = .ok dc := by
    intro dc hdc
    obtain ⟨c, hc, hl⟩ := mem_lowered.1 hdc
    obtain ⟨x, hx, ab, hab, rfl⟩ := (mem_program H h display defs hn c).1 hc
    exact ⟨x, hx, ab, hab, hl⟩
  have near : ∀ x ∈ namedFrom H h #[] defs.toList, Near x.1 := fun x hx => by
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨d, ids', _, e, _⟩ := named_get H h _ _ j x hj
    rw [e]; exact auxPred_near _ _ _ _
  have orig : ∀ x ∈ namedFrom H h #[] defs.toList, ∃ d ∈ defs.toList, ∃ ids' : Array Id, (∀ y ∈ ids', 2 ^ 127 ≤ y.raw) ∧
      ∀ ab ∈ x.2, ∃ c0 ∈ d.clauses,
        (Metastrudel.Query.canonClause [] (Clause.mk auxSelf c0.1 (substL (subId ids') c0.2))).1 = .mk auxSelf ab.1 ab.2 := by
    intro x hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨d, ids', hd', e, eids⟩ := named_get H h _ _ j x hj
    refine ⟨d, List.mem_of_getElem? hd', ids', fun y hy => ?_, fun ab hab => ?_⟩
    · have : y ∈ ids'.toList := by simpa using hy
      rw [eids] at this
      have := List.mem_of_mem_take (by simpa using this)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 this
      exact (near z hz).1
    · rw [e] at hab
      simp only [canonDef, List.mem_eraseDups, List.mem_map] at hab
      obtain ⟨c0, hc0, e⟩ := hab
      refine ⟨c0, hc0, ?_⟩
      rw [canonClause_rename_eq] at e ⊢
      simp only [Clause.rename] at e ⊢
      rw [← e]
  refine ⟨?_, ?_, ?_⟩
  · intro dc hdc dc' hdc' hh
    obtain ⟨x, hx, ab, hab, hl⟩ := src dc hdc
    obtain ⟨x', hx', ab', hab', hl'⟩ := src dc' hdc'
    obtain ⟨l1, l2, _⟩ := lower_parts hl
    obtain ⟨l1', l2', _⟩ := lower_parts hl'
    have hxx : x.2 = x'.2 := hn x hx x' hx' (by rw [l1, l1'] at hh; exact hh)
    rw [← hxx] at hab'
    obtain ⟨d, hdm, ids', _, ho⟩ := orig x hx
    obtain ⟨n, har⟩ := hd.arity d hdm
    have len : ∀ {ab : List QTerm × List Goal}, ab ∈ x.2 → ab.1.length = n := by
      intro ab hab
      obtain ⟨c0, hc0, e⟩ := ho ab hab
      rw [canonClause_rename_eq] at e
      simp only [Clause.rename, Clause.mk.injEq, true_and] at e
      rw [← e.1, renameL_length]; exact har c0 hc0
    rw [mapM_lower_length l2, mapM_lower_length l2']
    exact (len hab).trans (len hab').symm
  · intro dc hdc e
    obtain ⟨x, hx, ab, _, hl⟩ := src dc hdc
    have := (near x hx).1
    have e' : x.1 = Eval.Builtin.of := (lower_parts hl).1.symm.trans e
    rw [e'] at this; exact absurd this (by decide)
  · intro dc hdc
    obtain ⟨x, hx, ab, hab, hl⟩ := src dc hdc
    obtain ⟨d, hdm, ids', hids, ho⟩ := orig x hx
    obtain ⟨c0, hc0, e⟩ := ho ab hab
    exact canon_runs hids (hd.ok d hdm c0 hc0) e hl

/-- The program made from fine definitions has a perfect model, in every graph and view, and
the model satisfies the equation of each definition. -/
theorem program_model (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef)
    (hn : NoClash H h defs.toList) (hd : DefsFine defs.toList) (g : Graph) (a : AsOf) :
    ∃ I, IsPerfect (lowered h (nameDefs H h display defs).1) g a I ∧
      DefEq (view g a) (denIds (nameDefs H h display defs).2.1 I) defs.toList := by
  have hR := program_runs H h display defs hn hd h
  have hS : Stratified (lowered h (nameDefs H h display defs).1) :=
    nonRec_stratified (nameDefs_nonrecursive H h display defs fun d hdm c hc => by
      obtain ⟨_, _, _, ⟨_, _, _, hk⟩, _⟩ := hd.ok d hdm c hc; exact hk) fun dc hdc => mem_lowered.1 hdc
  refine ⟨_, naive_isPerfect _ g a hR.arity hS, ?_⟩
  refine named_defEq H h display defs hn hd.back h (fun dc => mem_lowered) (fun c hc => ?_) hR (naive_isPerfect _ g a hR.arity hS)
  obtain ⟨dc, hl, _⟩ := nameDefs_fragment H h display defs (fun d hdm c hc => ClauseOk.inFragment (hd.ok d hdm c hc) h auxSelf) c hc
  exact ⟨dc, hl⟩

end Metastrudel.Frontend.Sparql
