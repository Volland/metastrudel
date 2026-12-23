import Metastrudel.Frontend.Sparql.TrPathOk

/-!
# Coverage: what a group's goals need and bind

Task 3.3, stage 5c (add-query-frontends). `Cover P gs` says the goals `gs` are fine wherever
the variables `P` are bound: their positive goals pass the check left to right, and each
comparison or negation is inert once the variables of `P` and of the positive goals are bound.
It composes along `++`, survives `orderGoals`, and gives `ClauseOk` for a definition built with
`closeWith`, which is how every definition of the translator is built.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal Slot)

def posOf (gs : List Goal) : List Goal := gs.filter (goalRank · == 0)

structure Cover (P : List Nat) (gs : List Goal) : Prop where
  pos : ∀ B, P ⊆ B → ∃ B', GOk B (posOf gs) B' ∧ B ⊆ B' ∧ goalsBinds gs ⊆ B'
  inert : ∀ g ∈ gs, goalRank g ≠ 0 → ∀ B, P ⊆ B → goalsBinds gs ⊆ B → GOk B [g] B

theorem goalsBinds_append : ∀ a b : List Goal, goalsBinds (a ++ b) = goalsBinds a ++ goalsBinds b
  | [], b => by simp [goalsBinds]
  | g :: a, b => by simp [goalsBinds, goalsBinds_append a b]

theorem mem_goalsBinds : ∀ (gs : List Goal) (v : Nat), v ∈ goalsBinds gs ↔ ∃ g ∈ gs, v ∈ goalBinds g
  | [], v => by simp [goalsBinds]
  | g :: gs, v => by simp [goalsBinds, mem_goalsBinds gs v]

theorem posOf_append (a b : List Goal) : posOf (a ++ b) = posOf a ++ posOf b := by simp [posOf]

theorem orderGoals_mem (gs : List Goal) (g : Goal) : g ∈ orderGoals gs ↔ g ∈ gs := by
  have : goalRank g = 0 ∨ goalRank g = 1 ∨ goalRank g = 2 := by
    cases g <;> simp [goalRank]
    split <;> simp
  simp only [orderGoals, List.mem_append, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro h; rcases this with e | e | e <;> simp [h, e]

theorem goalsBinds_order (gs : List Goal) (v : Nat) : v ∈ goalsBinds (orderGoals gs) ↔ v ∈ goalsBinds gs := by
  simp only [mem_goalsBinds, orderGoals_mem]

theorem posOf_order (gs : List Goal) : posOf (orderGoals gs) = posOf gs := by
  simp only [posOf, orderGoals, List.filter_append, List.filter_filter]
  have h1 : gs.filter (fun g => (goalRank g == 0) && (goalRank g == 1)) = [] := by
    rw [List.filter_eq_nil_iff]; intro g _; simp; omega
  have h2 : gs.filter (fun g => (goalRank g == 0) && (goalRank g == 2)) = [] := by
    rw [List.filter_eq_nil_iff]; intro g _; simp; omega
  rw [h1, h2]; simp

theorem Cover.nil (P : List Nat) : Cover P [] :=
  ⟨fun B _ => ⟨B, GOk_nil B, fun _ h => h, by simp [goalsBinds]⟩, by simp⟩

theorem Cover.mono {P Q : List Nat} {gs : List Goal} (h : Cover P gs) (hs : P ⊆ Q) : Cover Q gs :=
  ⟨fun B hB => h.pos B (fun _ hv => hB (hs hv)), fun g hg hr B hB => h.inert g hg hr B (fun _ hv => hB (hs hv))⟩

theorem Cover.append {P : List Nat} {a b : List Goal} (ha : Cover P a) (hb : Cover (P ++ goalsBinds a) b) :
    Cover P (a ++ b) := by
  constructor
  · intro B hB
    obtain ⟨B1, h1, m1, c1⟩ := ha.pos B hB
    obtain ⟨B2, h2, m2, c2⟩ := hb.pos B1 (fun v hv => by
      rcases List.mem_append.mp hv with hv | hv
      · exact m1 (hB hv)
      · exact c1 hv)
    refine ⟨B2, by rw [posOf_append]; exact GOk_append h1 h2, fun v hv => m2 (m1 hv), fun v hv => ?_⟩
    rw [goalsBinds_append] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact m2 (c1 hv)
    · exact c2 hv
  · intro g hg hr B hB hbB
    rw [goalsBinds_append] at hbB
    have l : goalsBinds a ⊆ B := fun v hv => hbB (List.mem_append_left _ hv)
    have r : goalsBinds b ⊆ B := fun v hv => hbB (List.mem_append_right _ hv)
    rcases List.mem_append.mp hg with hg | hg
    · exact ha.inert g hg hr B hB l
    · refine hb.inert g hg hr B (fun v hv => ?_) r
      rcases List.mem_append.mp hv with hv | hv
      · exact hB hv
      · exact l hv

theorem Cover.order {P : List Nat} {gs : List Goal} (h : Cover P gs) : Cover P (orderGoals gs) := by
  constructor
  · intro B hB
    obtain ⟨B', h1, h2, h3⟩ := h.pos B hB
    exact ⟨B', by rwa [posOf_order], h2, fun v hv => h3 ((goalsBinds_order gs v).mp hv)⟩
  · intro g hg hr B hB hb
    exact h.inert g ((orderGoals_mem gs g).mp hg) hr B hB fun v hv => hb ((goalsBinds_order gs v).mpr hv)

/-- The ordered goals pass the check wherever `P` is bound. -/
theorem Cover.gok {P : List Nat} {gs : List Goal} (h : Cover P gs) (B : List Nat) (hB : P ⊆ B) :
    ∃ B', GOk B (orderGoals gs) B' ∧ B ⊆ B' ∧ goalsBinds gs ⊆ B' := by
  obtain ⟨B', h1, h2, h3⟩ := h.pos B hB
  refine ⟨B', ?_, h2, h3⟩
  unfold orderGoals
  refine GOk_append (GOk_append h1 (GOk_inert B' _ ?_)) (GOk_inert B' _ ?_) <;>
  · intro g hg
    simp only [List.mem_filter, beq_iff_eq] at hg
    exact h.inert g hg.1 (by omega) B' (fun v hv => h2 (hB hv)) h3

/-! ## Single goals -/

theorem Cover.pos1 {P : List Nat} {g : Goal} (hr : goalRank g = 0)
    (h : ∀ B, P ⊆ B → ∃ B', GOk B [g] B' ∧ B ⊆ B' ∧ goalBinds g ⊆ B') : Cover P [g] := by
  constructor
  · intro B hB
    simpa [posOf, hr, goalsBinds] using h B hB
  · intro g' hg hr'; simp at hg; subst hg; exact absurd hr hr'

theorem Cover.inert1 {P : List Nat} {g : Goal} (hr : goalRank g ≠ 0) (hb : goalBinds g = [])
    (h : ∀ B, P ⊆ B → GOk B [g] B) : Cover P [g] := by
  constructor
  · intro B _
    exact ⟨B, by simpa [posOf, hr] using GOk_nil B, fun _ h => h, by simp [goalsBinds, hb]⟩
  · intro g' hg _ B hB _; simp at hg; subst hg; exact h B hB

theorem Cover.callDef (P : List Nat) (j : Nat) (args : List QTerm) (h : ∀ t ∈ args, NoFn t) :
    Cover P [callDef j args] := by
  have hp : isCmpPred (ph j) = false := (ph_plain j).2.2
  refine Cover.pos1 (by simp [Sparql.callDef, goalRank, hp]) fun B _ =>
    ⟨B ++ tvars args, GOk_callDef B j args h, fun v hv => by simp [hv], fun v hv => ?_⟩
  have : v ∈ tvars args := by simpa [Sparql.callDef, goalBinds, hp, tvars] using hv
  simp [this]

theorem binds_callDef (j : Nat) (args : List QTerm) : goalsBinds [callDef j args] = tvars args := by
  simp [goalsBinds, Sparql.callDef, goalBinds, (ph_plain j).2.2, tvars]

theorem Cover.failG (P : List Nat) : Cover P [failG] := by
  refine Cover.pos1 (by decide) fun B _ => ⟨B, GOk_failG B, fun _ h => h, by
    simp [Sparql.failG, goalBinds]⟩

theorem Cover.not_callDef {P : List Nat} (j : Nat) (args : List QTerm) (h : ∀ t ∈ args, NoFn t)
    (hv : tvars args ⊆ P) : Cover P [.not [Sparql.callDef j args]] := by
  refine Cover.inert1 (by simp [goalRank]) (by simp [goalBinds]) fun B hB => ?_
  obtain ⟨as, h1, h2⟩ := mapM_lowerTerm_ok args h
  have hc : ¬ (ph j = Eval.Builtin.cut) := (ph_plain j).1
  have ha : ¬ (ph j ∈ Eval.Builtin.arithmetic) := (ph_plain j).2.1
  have hl := lowerCall_of_ok (ph j) args as h1
  refine ⟨[.neg [.call (ph j) as]], ?_, ?_, by simpa [CallsOk, goalsCalls, goalCalls, Sparql.callDef] using ph_callOk j⟩
  · simp only [lowerGoals, lowerGoal, Sparql.callDef, hl, hc, ha, ite_false,
      callLit_plain (ph j) as (ph_plain j).2.2, bind, Except.bind, pure, Except.pure]
  · have : (Lit.varsL [.call (ph j) as]).all B.contains = true := by
      rw [List.all_eq_true]; intro v hm
      have : v ∈ tvars args := by rw [← h2]; simpa [Lit.varsL, Lit.vars] using hm
      simpa using hB (hv this)
    simp [Lit.okAfterL, Lit.okAfter, Lit.isPos, this]

/-- A comparison is inert once its variables are bound. -/
theorem Cover.cmp {P : List Nat} (p : Id) (hp : isCmpPred p = true) (a b : QTerm) (ha : NoFn a) (hb : NoFn b)
    (hv : termVars a ++ termVars b ⊆ P) : Cover P [.call p [a, b]] := by
  refine Cover.inert1 (by simp [goalRank, hp]) (by simp [goalBinds, hp]) fun B hB => ?_
  obtain ⟨x, h1, h2⟩ := lowerTerm_ok a ha
  obtain ⟨y, h3, h4⟩ := lowerTerm_ok b hb
  have hm : [a, b].mapM lowerTerm = .ok [x, y] := by
    simp [List.mapM_cons, h1, h3, bind, Except.bind, pure, Except.pure]
  have hx : ∀ v ∈ x.vars, v ∈ B := fun v hm => hB (hv (by rw [← h2]; simp [hm]))
  have hy : ∀ v ∈ y.vars, v ∈ B := fun v hm => hB (hv (by rw [← h4]; simp [hm]))
  have hl := lowerCall_of_ok p [a, b] [x, y] hm
  have hk : CallOk p := by
    have hp' := hp
    simp only [isCmpPred, Bool.or_eq_true, beq_iff_eq] at hp'
    rcases hp' with ((((hp' | hp') | hp') | hp') | hp') | hp' <;> subst hp' <;> exact Or.inr (by decide)
  obtain ⟨hc, har, op, u, w, he, hu, hw⟩ : p ≠ Eval.Builtin.cut ∧ p ∉ Eval.Builtin.arithmetic ∧
      ∃ op u w, callLit p [x, y] = .cmp op u w ∧ (∀ v ∈ u.vars, v ∈ B) ∧ ∀ v ∈ w.vars, v ∈ B := by
    simp only [isCmpPred, Bool.or_eq_true, beq_iff_eq] at hp
    rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp <;> subst hp <;>
      refine ⟨by decide, by decide, ?_⟩
    · exact ⟨_, _, _, rfl, hx, hy⟩
    · exact ⟨_, _, _, rfl, hx, hy⟩
    · exact ⟨_, _, _, rfl, hx, hy⟩
    · exact ⟨_, _, _, rfl, hx, hy⟩
    · exact ⟨_, _, _, rfl, hy, hx⟩
    · exact ⟨_, _, _, rfl, hy, hx⟩
  refine ⟨[.cmp op u w], ?_, ?_, by simpa [CallsOk, goalsCalls, goalCalls] using hk⟩
  · simp only [lowerGoals, lowerGoal, hl, hc, har, ite_false, he, bind, Except.bind, pure, Except.pure]
  · have : (u.vars ++ w.vars).all B.contains = true := by
      rw [List.all_eq_true]; intro v hm
      rcases List.mem_append.mp hm with hm | hm
      · simpa using hu v hm
      · simpa using hw v hm
    simp only [Lit.okAfterL, Lit.okAfter, this, ite_true]

/-- A scope whose term is bound and whose goals are covered by what is bound before it. -/
theorem Cover.within {P : List Nat} (sl : Slot) (gs : List Goal) (hs : slotVars sl ⊆ P) (h : Cover P gs) :
    Cover P [.within sl (orderGoals gs)] := by
  refine Cover.pos1 (by simp [goalRank]) fun B hB => ?_
  obtain ⟨B', h1, h2, h3⟩ := h.gok B hB
  refine ⟨B', GOk_within sl _ (fun v hv => ?_) h1, h2, fun v hv => ?_⟩
  · rw [lowerSlot_vars] at hv; exact hB (hs hv)
  · simp only [goalBinds, List.mem_append] at hv
    rcases hv with hv | hv
    · exact h2 (hB (hs hv))
    · exact h3 ((goalsBinds_order gs v).mp hv)

/-! ## Definitions -/

theorem ClauseOk.of_cover {args : List QTerm} {gs : List Goal} (ha : ∀ t ∈ args, NoFn t)
    (h : Cover [] gs) (hv : tvars args ⊆ goalsBinds gs) : ClauseOk (args, orderGoals gs) := by
  obtain ⟨as, h1, h2⟩ := mapM_lowerTerm_ok args ha
  obtain ⟨B', h3, _, h5⟩ := h.gok [] (by simp)
  exact ⟨as, B', h1, h3, fun v hm => h5 (hv (h2 ▸ hm))⟩

/-- A definition whose goals need nothing from outside. -/
theorem ClauseOk.alone {gs : List Goal} {args : List QTerm} (ha : ∀ t ∈ args, NoFn t) (h : Cover (goalsBinds []) gs)
    (hv : tvars args ⊆ goalsBinds [] ++ goalsBinds gs) : ClauseOk (args, orderGoals gs) :=
  ClauseOk.of_cover ha h hv

/-- Every definition the translator closes is fine: its goals stand alone, or `pre` binds
what they need from outside. -/
theorem ClauseOk.closeWith {pre gs : List Goal} {args : List QTerm} (ha : ∀ t ∈ args, NoFn t)
    (hp : Cover [] pre) (h : Cover (goalsBinds pre) gs)
    (hv : tvars args ⊆ goalsBinds pre ++ goalsBinds gs) :
    ClauseOk (args, orderGoals (closeWith pre args gs)) := by
  unfold Sparql.closeWith
  split
  · rename_i hs
    obtain ⟨as, h1, h2⟩ := mapM_lowerTerm_ok args ha
    unfold standsAlone at hs
    split at hs
    · rename_i ls hl
      split at hs
      · rename_i B hB
        obtain ⟨_, ⟨_, _, _, hk⟩, _, _⟩ := h.gok (goalsBinds pre) (fun _ h => h)
        refine ⟨as, B, h1, ⟨ls, hl, hB, hk⟩, fun v hm => ?_⟩
        rw [h2] at hm
        simpa using List.all_eq_true.mp hs v hm
      · cases hs
    · cases hs
  · exact ClauseOk.of_cover ha (hp.append (h.mono (by simp))) (by rwa [goalsBinds_append])

end Metastrudel.Frontend.Sparql
