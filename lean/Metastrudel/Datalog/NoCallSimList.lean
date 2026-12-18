import Metastrudel.Datalog.NoCallList

/-!
# `answers_noCall_eq_eval`: a conjunction of Matches, comparisons and `M |- G`

Task 2.4 of `add-reasoning-proofs`. The simulation, by recursion on the one `Query.Goal` list that
`lowerGoals` and `ofGoals` both read: the substitutions `evalLits` reaches are exactly those that
satisfy the goals, as far as the ordered walk has bound variables.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

mutual
/-- No negation, disjunction, `pi`, `sigma` or `=>`: the goals this simulation covers. -/
def QNF : Query.Goal → Bool
  | .match_ _ => true
  | .call _ _ => true
  | .within _ b => QNFL b
  | _ => false
def QNFL : List Query.Goal → Bool
  | [] => true
  | g :: gs => QNF g && QNFL gs
end

theorem boundIn_vars {x : DTerm} {b : List Nat} (h : x.boundIn b = true) : ∀ v ∈ x.vars, v ∈ b := by
  cases x with
  | var i =>
    intro v hv
    simp only [DTerm.vars, List.mem_singleton] at hv
    subst hv
    simpa [DTerm.boundIn, List.contains_iff_mem] using h
  | _ => intro v hv; simp [DTerm.vars] at hv

theorem eq_vars {b : List Nat} {x y : DTerm} (h : (eqStep b x y).2 = []) :
    ∀ v ∈ x.vars ++ y.vars, v ∈ (eqStep b x y).1 := by
  intro v hv
  rcases eqStep_cases b x y h with ⟨hx, hy, h1⟩ | ⟨hx, hy, j, rfl, h1⟩ | ⟨hx, hy, i, rfl, h1⟩
  · rw [h1]
    rcases List.mem_append.1 hv with h' | h'
    · exact boundIn_vars hx v h'
    · exact boundIn_vars hy v h'
  · rw [h1]
    rcases List.mem_append.1 hv with h' | h'
    · exact List.mem_append.2 (Or.inl (boundIn_vars hx v h'))
    · simp only [DTerm.vars, List.mem_singleton] at h'
      subst h'
      simp
  · rw [h1]
    rcases List.mem_append.1 hv with h' | h'
    · simp only [DTerm.vars, List.mem_singleton] at h'
      subst h'
      simp
    · exact List.mem_append.2 (Or.inl (boundIn_vars hy v h'))

theorem hasCallL_append {l l' : List Eval.Goal} :
    Eval.Goal.hasCallL (l ++ l') = (Eval.Goal.hasCallL l || Eval.Goal.hasCallL l') := by
  induction l with
  | nil => simp [Eval.Goal.hasCallL]
  | cons g gs ih => simp [Eval.Goal.hasCallL, ih, Bool.or_assoc]

/-- A comparison literal against the comparison goal, whatever the operator. -/
theorem cmp_lit {sD : Scope} {a b : DTerm} {a' b' : Eval.Slot} (ha : SlotMatch sD a a') (hb : SlotMatch sD b b')
    (op : CmpOp) (outer : List Nat) {bnd : List Nat} {σ : Subst} (hBd : Bd σ bnd)
    (hsafe : (Lit.walk outer bnd (.cmp op a b)).2 = []) :
    (∀ v ∈ a'.vars ++ b'.vars, v ∈ (Lit.walk outer bnd (.cmp op a b)).1) ∧
    (∀ σ', σ' ∈ cmpLit sD σ op a b →
      Sle σ σ' ∧ Bd σ' (Lit.walk outer bnd (.cmp op a b)).1 ∧
        ∃ x y, a'.get σ' = some x ∧ b'.get σ' = some y ∧ Eval.cmp op x y = true) ∧
    (∀ τ, Sle σ τ → (∃ x y, a'.get τ = some x ∧ b'.get τ = some y ∧ Eval.cmp op x y = true) →
      ∃ σ', σ' ∈ cmpLit sD σ op a b ∧ Sle σ' τ ∧ Bd σ' (Lit.walk outer bnd (.cmp op a b)).1) := by
  rw [ha.vars_eq, hb.vars_eq]
  cases op with
  | eq =>
    simp only [Lit.walk] at hsafe ⊢
    exact ⟨eq_vars hsafe, cmp_goal_eq ha hb hBd hsafe⟩
  | ne =>
    simp only [Lit.walk] at hsafe ⊢
    exact ⟨unbound_nil hsafe, cmp_goal_ne ha hb (by simp) hBd hsafe⟩
  | lt =>
    simp only [Lit.walk] at hsafe ⊢
    exact ⟨unbound_nil hsafe, cmp_goal_ne ha hb (by simp) hBd hsafe⟩
  | le =>
    simp only [Lit.walk] at hsafe ⊢
    exact ⟨unbound_nil hsafe, cmp_goal_ne ha hb (by simp) hBd hsafe⟩

/-- What the simulation says about one literal and the goals `ofGoal` gives for it. -/
def SimG (V : List Element) (dom : List Term) (pos neg : FactSet) (sD : Scope) (outer bnd : List Nat)
    (σ : Subst) (l : Lit) (gl : List Eval.Goal) : Prop :=
  (∀ v ∈ Eval.Goal.varsL gl, v ∈ (Lit.walk outer bnd l).1) ∧
  (∀ σ', σ' ∈ evalLit ⟨V, dom, pos, neg⟩ false sD σ l →
    Sle σ σ' ∧ Bd σ' (Lit.walk outer bnd l).1 ∧
      Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) σ' gl) ∧
  (∀ τ, Sle σ τ → Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) τ gl →
    ∃ σ', σ' ∈ evalLit ⟨V, dom, pos, neg⟩ false sD σ l ∧ Sle σ' τ ∧ Bd σ' (Lit.walk outer bnd l).1)

/-- The same for a conjunction. -/
def SimL (V : List Element) (dom : List Term) (pos neg : FactSet) (sD : Scope) (outer pre bnd : List Nat)
    (σ : Subst) (ls : List Lit) (hs : List Eval.Goal) : Prop :=
  (∀ v ∈ Eval.Goal.varsL hs, v ∈ (Lit.walkL outer pre bnd ls).1) ∧
  (∀ σ', σ' ∈ evalLits ⟨V, dom, pos, neg⟩ false sD σ ls →
    Sle σ σ' ∧ Bd σ' (Lit.walkL outer pre bnd ls).1 ∧
      Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) σ' hs) ∧
  (∀ τ, Sle σ τ → Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) τ hs →
    ∃ σ', σ' ∈ evalLits ⟨V, dom, pos, neg⟩ false sD σ ls ∧ Sle σ' τ ∧ Bd σ' (Lit.walkL outer pre bnd ls).1)

theorem simG_match {V : List Element} {dom : List Term} {pos neg : FactSet} {sD s : Scope} {outer bnd : List Nat}
    {σ : Subst} {mp : Query.MatchPat} {gl : List Eval.Goal}
    (hg : Eval.ofGoal s (.match_ mp) = .ok gl)
    (hh : sD = s ∨ Lit.hasHere (.match_ (lowerMatch mp)) = false) (hBd : Bd σ bnd) :
    SimG V dom pos neg sD outer bnd σ (.match_ (lowerMatch mp)) gl := by
  simp only [Eval.ofGoal, bind, Except.bind] at hg
  cases hm : Eval.ofMatch s mp with
  | error e => simp [hm] at hg
  | ok mm =>
    simp only [hm, pure, Except.pure, Except.ok.injEq] at hg
    subst hg
    have hr := match_rel hm (match_hh hh)
    obtain ⟨hs, hc⟩ := match_goal (V := V) hr hBd
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [Eval.Goal.varsL, Eval.Goal.vars, List.append_nil] at hv
      simp only [Lit.walk]
      exact List.mem_append.2 (Or.inr (hr.vars_sub v hv))
    · intro σ' hm'
      simp only [evalLit] at hm'
      obtain ⟨h1, h2, h3⟩ := hs σ' hm'
      exact ⟨h1, by simpa [Lit.walk] using h2, h3, trivial⟩
    · intro τ hle hsat
      obtain ⟨σ', h1, h2, h3⟩ := hc τ hle hsat.1
      exact ⟨σ', by simpa [evalLit] using h1, h2, by simpa [Lit.walk] using h3⟩

theorem simG_call {V : List Element} {dom : List Term} {pos neg : FactSet} {sD s : Scope} {outer bnd : List Nat}
    {σ : Subst} {p : Id} {args : List Query.Term} {l : Lit} {gl : List Eval.Goal}
    (hl : lowerGoal (.call p args) = .ok l) (hg : Eval.ofGoal s (.call p args) = .ok gl)
    (hnc : Eval.Goal.hasCallL gl = false) (hh : sD = s ∨ Lit.hasHere l = false) (hBd : Bd σ bnd)
    (hsafe : (Lit.walk outer bnd l).2 = []) :
    SimG V dom pos neg sD outer bnd σ l gl := by
  simp only [lowerGoal] at hl
  simp only [Eval.ofGoal, bind, Except.bind] at hg
  cases hc : Eval.ofCall s p args with
  | error e => simp [hc] at hg
  | ok g =>
    simp only [hc, pure, Except.pure, Except.ok.injEq] at hg
    subst hg
    have hnc' : Eval.Goal.hasCall g = false := by simpa [Eval.Goal.hasCallL] using hnc
    obtain ⟨op, a, b, a', b', rfl, rfl, ha, hb⟩ := call_rel hl hc hnc' (call_hh hl hh)
    obtain ⟨hv, hs, hcm⟩ := cmp_lit ha hb op outer hBd hsafe
    refine ⟨?_, ?_, ?_⟩
    · intro v hv'
      simp only [Eval.Goal.varsL, Eval.Goal.vars, List.append_nil] at hv'
      exact hv v hv'
    · intro σ' hm
      simp only [evalLit] at hm
      obtain ⟨h1, h2, x, y, hx, hy, hcc⟩ := hs σ' hm
      exact ⟨h1, h2, ⟨x, y, hx, hy, hcc⟩, trivial⟩
    · intro τ hle hsat
      obtain ⟨σ', h1, h2, h3⟩ := hcm τ hle hsat.1
      exact ⟨σ', by simpa [evalLit] using h1, h2, h3⟩

theorem exists_bd (b : List Nat) : ∃ σ : Subst, Bd σ b := by
  classical
  refine ⟨fun v => if v ∈ b then some (Term.ref ⟨0⟩) else none, fun v => ?_⟩
  by_cases h : v ∈ b <;> simp [h]

theorem sle_bd_get {σ σ' : Subst} {b : List Nat} (hBd : Bd σ b) (hle : Sle σ σ') {v : Nat} (hv : v ∈ b) :
    σ' v = σ v := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((hBd v).2 hv)
  rw [ht, hle v t ht]

/-- One literal, then the rest of the conjunction. -/
theorem simL_cons {V : List Element} {dom : List Term} {pos neg : FactSet} {sD : Scope}
    {outer pre bnd : List Nat} {σ : Subst} {l : Lit} {ls : List Lit} {gl hs : List Eval.Goal}
    (hG : SimG V dom pos neg sD (outer ++ pre ++ Lit.varsL ls) bnd σ l gl)
    (hL : ∀ σ1, Bd σ1 (Lit.walk (outer ++ pre ++ Lit.varsL ls) bnd l).1 →
      SimL V dom pos neg sD outer (pre ++ Lit.vars l) (Lit.walk (outer ++ pre ++ Lit.varsL ls) bnd l).1 σ1 ls hs) :
    SimL V dom pos neg sD outer pre bnd σ (l :: ls) (gl ++ hs) := by
  obtain ⟨hvG, hsG, hcG⟩ := hG
  obtain ⟨σ0, hσ0⟩ := exists_bd (Lit.walk (outer ++ pre ++ Lit.varsL ls) bnd l).1
  obtain ⟨hvL0, _, _⟩ := hL σ0 hσ0
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [Lit.walkL]
    rw [varsL_append] at hv
    rcases List.mem_append.1 hv with h | h
    · exact walkL_mono outer _ _ ls v (hvG v h)
    · exact hvL0 v h
  · intro σ' hm
    simp only [evalLits, List.mem_flatMap] at hm
    obtain ⟨σ1, h1, h2⟩ := hm
    obtain ⟨hle1, hb1, hsat1⟩ := hsG σ1 h1
    obtain ⟨_, hsL, _⟩ := hL σ1 hb1
    obtain ⟨hle2, hb2, hsat2⟩ := hsL σ' h2
    refine ⟨hle1.trans hle2, by simpa [Lit.walkL] using hb2, ?_⟩
    rw [Eval.SatAll_append]
    refine ⟨?_, hsat2⟩
    refine (Eval.SatAll_congr gl (fun v hv => ?_)).1 hsat1
    exact (sle_bd_get hb1 hle2 (hvG v hv)).symm
  · intro τ hle hsat
    rw [Eval.SatAll_append] at hsat
    obtain ⟨σ1, h1, hle1, hb1⟩ := hcG τ hle hsat.1
    obtain ⟨_, _, hcL⟩ := hL σ1 hb1
    obtain ⟨σ', h2, hle2, hb2⟩ := hcL τ hle1 hsat.2
    exact ⟨σ', by simp only [evalLits, List.mem_flatMap]; exact ⟨σ1, h1, h2⟩, hle2, by simpa [Lit.walkL] using hb2⟩

theorem scope_mono {sD : Scope} {x : DTerm} {y : Eval.Slot} (h : SlotMatch sD x y) {σ τ : Subst} (hle : Sle σ τ)
    (hb : (y.get σ).isSome = true) : y.scope? τ = y.scope? σ := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hb
  simp only [Eval.Slot.scope?, ht, get_mono hle ht]

/-- A scope with no scope at all has no members either. -/
theorem sat_none {V : List Element} {gs : List Eval.Goal} (hun : Eval.Goal.unscopedL gs = true)
    (hm : ∃ mm, Eval.Goal.match_ mm ∈ gs) (σ : Subst) :
    ¬ Eval.SatAll Eval.noCalls (V.map Eval.observe) none σ gs := by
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
  cases hin

/-- `M |- G` with `M` a lowered slot: the body is evaluated in the scope `M` names, if that is a Context. -/
theorem simG_scoped {V : List Element} {dom : List Term} {pos neg : FactSet} {sD : Scope}
    (hVO : Eval.ViewOk (V.map Eval.observe)) {x : DTerm} {y : Eval.Slot} (hxy : SlotMatch sD x y)
    {ls : List Lit} {hs : List Eval.Goal}
    (hbody : ∀ sD', isContextB V sD' = true → ∀ (outer pre bnd : List Nat) (σ' : Subst), Bd σ' bnd →
      (Lit.walkL outer pre bnd ls).2 = [] → SimL V dom pos neg sD' outer pre bnd σ' ls hs)
    (hun : Eval.Goal.unscopedL hs = true) (hmatch : ∃ mm, Eval.Goal.match_ mm ∈ hs)
    (hD : isContextB V sD = true) {outer bnd : List Nat} {σ : Subst} (hBd : Bd σ bnd)
    (hsafe : (Lit.walk outer bnd (.scoped x ls)).2 = []) :
    SimG V dom pos neg sD outer bnd σ (.scoped x ls) [.scoped y hs] := by
  simp only [Lit.walk] at hsafe ⊢
  have hsafe1 : unbound bnd x.vars = [] := (List.append_eq_nil_iff.1 hsafe).1
  have hsafe2 : (Lit.walkL outer [] bnd ls).2 = [] := (List.append_eq_nil_iff.1 hsafe).2
  have hbx : (y.get σ).isSome = true := by
    rw [← hxy.get σ]
    exact (bd_bound hxy hBd).1 (boundIn_of_vars (unbound_nil hsafe1))
  have hscope := scopeOf_eq hxy σ
  obtain ⟨hv0, _, _⟩ := hbody sD hD outer [] bnd σ hBd hsafe2
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [Eval.Goal.varsL, Eval.Goal.vars, List.append_nil, List.mem_append] at hv
    rcases hv with hv | hv
    · rw [hxy.vars_eq] at hv
      exact walkL_mono outer [] bnd ls v (unbound_nil hsafe1 v hv)
    · exact hv0 v hv
  · intro σ' hm
    simp only [evalLit, hscope] at hm
    cases hs' : y.scope? σ with
    | none => simp [hs'] at hm
    | some s' =>
      simp only [hs'] at hm
      by_cases hc : isContextB V s' = true
      · simp only [hc, ite_true] at hm
        obtain ⟨_, hsL, _⟩ := hbody s' hc outer [] bnd σ hBd hsafe2
        obtain ⟨h1, h2, h3⟩ := hsL σ' hm
        refine ⟨h1, h2, ?_, trivial⟩
        simp only [Eval.SatGoal]
        rw [scope_mono hxy h1 hbx, hs']
        exact h3
      · simp [hc] at hm
  · intro τ hle hsat
    have hsat' : Eval.SatAll Eval.noCalls (V.map Eval.observe) (y.scope? τ) τ hs := hsat.1
    rw [scope_mono hxy hle hbx] at hsat'
    simp only [evalLit, hscope]
    cases hs' : y.scope? σ with
    | none =>
      rw [hs'] at hsat'
      exact absurd hsat' (sat_none hun hmatch τ)
    | some s' =>
      rw [hs'] at hsat'
      by_cases hc : isContextB V s' = true
      · simp only [hc, ite_true]
        obtain ⟨_, _, hcL⟩ := hbody s' hc outer [] bnd σ hBd hsafe2
        exact hcL τ hle hsat'
      · exfalso
        have hc' : isContextB V s' = false := by simpa using hc
        exact sat_nonctx hVO hc' hun hmatch τ hsat'

theorem simG_flat {V : List Element} {dom : List Term} {pos neg : FactSet} {sD : Scope}
    {ls : List Lit} {hs : List Eval.Goal}
    (hbody : ∀ sD', isContextB V sD' = true → ∀ (outer pre bnd : List Nat) (σ' : Subst), Bd σ' bnd →
      (Lit.walkL outer pre bnd ls).2 = [] → SimL V dom pos neg sD' outer pre bnd σ' ls hs)
    (hD : isContextB V sD = true) {outer bnd : List Nat} {σ : Subst} (hBd : Bd σ bnd)
    (hsafe : (Lit.walk outer bnd (.scoped .here ls)).2 = []) :
    SimG V dom pos neg sD outer bnd σ (.scoped .here ls) hs := by
  simp only [Lit.walk, DTerm.vars, List.nil_append, unbound] at hsafe ⊢
  have hsafe2 : (Lit.walkL outer [] bnd ls).2 = [] := by simpa using hsafe
  obtain ⟨hv0, hsL, hcL⟩ := hbody sD hD outer [] bnd σ hBd hsafe2
  have hev : evalLit ⟨V, dom, pos, neg⟩ false sD σ (.scoped .here ls) = evalLits ⟨V, dom, pos, neg⟩ false sD σ ls := by
    simp [evalLit, scopeOf, hD]
  refine ⟨hv0, ?_, ?_⟩
  · intro σ' hm
    rw [hev] at hm
    exact hsL σ' hm
  · intro τ hle hsat
    rw [hev]
    exact hcL τ hle hsat

theorem list_match {s : Scope} : ∀ (gs : List Query.Goal) {ls : List Lit} {hs : List Eval.Goal},
    lowerGoals gs = .ok ls → Eval.ofGoals s gs = .ok hs →
    ls.any (fun l => match l with | .match_ _ => true | _ => false) = true → ∃ mm, Eval.Goal.match_ mm ∈ hs
  | [], ls, hs, hl, hg, h => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    simp at h
  | g :: gs, ls, hs, hl, hg, h => by
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at hl
    simp only [Eval.ofGoals, bind, Except.bind, pure, Except.pure] at hg
    cases h1 : lowerGoal g with
    | error e => simp [h1] at hl
    | ok l =>
      cases h2 : lowerGoals gs with
      | error e => simp [h1, h2] at hl
      | ok ls' =>
        simp only [h1, h2, Except.ok.injEq] at hl
        subst hl
        cases h3 : Eval.ofGoal s g with
        | error e => simp [h3] at hg
        | ok gl =>
          cases h4 : Eval.ofGoals s gs with
          | error e => simp [h3, h4] at hg
          | ok hs' =>
            simp only [h3, h4, Except.ok.injEq] at hg
            subst hg
            simp only [List.any_cons, Bool.or_eq_true] at h
            rcases h with h | h
            · cases l with
              | match_ dm =>
                obtain ⟨mm, rfl⟩ := match_of_lit h1 h3
                exact ⟨mm, by simp⟩
              | _ => simp at h
            · obtain ⟨mm, hmm⟩ := list_match gs h2 h4 h
              exact ⟨mm, List.mem_append.2 (Or.inr hmm)⟩

mutual
theorem hereOk_of_no_here : ∀ l : Lit, Lit.hasHere l = false → Lit.hereOk l = true
  | .match_ _, _ => rfl
  | .call _ _, _ => rfl
  | .cmp _ _ _, _ => rfl
  | .neg b, h => by simpa [Lit.hereOk, Lit.hasHere] using hereOkL_of_no_here b (by simpa [Lit.hasHere] using h)
  | .or l r, h => by
    simp only [Lit.hasHere, Bool.or_eq_false_iff] at h
    simp [Lit.hereOk, hereOkL_of_no_here l h.1, hereOkL_of_no_here r h.2]
  | .scoped m b, h => by
    simp only [Lit.hasHere, Bool.or_eq_false_iff] at h
    simp [Lit.hereOk, h.2]
theorem hereOkL_of_no_here : ∀ ls : List Lit, Lit.hasHereL ls = false → Lit.hereOkL ls = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [Lit.hasHereL, Bool.or_eq_false_iff] at h
    simp [Lit.hereOkL, hereOk_of_no_here l h.1, hereOkL_of_no_here ls h.2]
end

section Main
variable {V : List Element} {dom : List Term} {pos neg : FactSet} (hVO : Eval.ViewOk (V.map Eval.observe))
include hVO

mutual
theorem sim_goal : ∀ (q : Query.Goal) (l : Lit) (gl : List Eval.Goal) (sD s : Scope) (outer bnd : List Nat)
    (σ : Subst), QNF q = true → lowerGoal q = .ok l → Eval.ofGoal s q = .ok gl →
    Eval.Goal.hasCallL gl = false → (sD = s ∨ Lit.hasHere l = false) → Lit.hereOk l = true →
    Lit.scopedOk l = true → isContextB V sD = true → Bd σ bnd → (Lit.walk outer bnd l).2 = [] →
    SimG V dom pos neg sD outer bnd σ l gl
  | .match_ mp, l, gl, sD, s, outer, bnd, σ, _, hl, hg, _, hh, _, _, _, hBd, _ => by
    simp only [lowerGoal, pure, Except.pure, Except.ok.injEq] at hl
    subst hl
    exact simG_match hg hh hBd
  | .call p args, l, gl, sD, s, outer, bnd, σ, _, hl, hg, hnc, hh, _, _, _, hBd, hsafe =>
    simG_call hl hg hnc hh hBd hsafe
  | .or _ _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _ => by simp [QNF] at hq
  | .not _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _ => by simp [QNF] at hq
  | .pi _ _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _ => by simp [QNF] at hq
  | .sigma _ _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _ => by simp [QNF] at hq
  | .hyp _ _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _, _, _ => by simp [QNF] at hq
  | .within sc b, l, gl, sD, s, outer, bnd, σ, hq, hl, hg, hnc, hh, hhere, hsc, hD, hBd, hsafe => by
    simp only [QNF] at hq
    simp only [lowerGoal, bind, Except.bind, pure, Except.pure] at hl
    cases hlb : lowerGoals b with
    | error e => simp [hlb] at hl
    | ok lb =>
      simp only [hlb, Except.ok.injEq] at hl
      subst hl
      simp only [Eval.ofGoal, bind, Except.bind] at hg
      cases hgb : Eval.ofGoals s b with
      | error e => simp [hgb] at hg
      | ok hb =>
        simp only [hgb] at hg
        simp only [Lit.hereOk, Bool.not_eq_true'] at hhere
        simp only [Lit.scopedOk, Bool.and_eq_true] at hsc
        have hun := NoCallProof.ofGoals_unscoped s b hb hgb
        have hmatch := list_match b hlb hgb hsc.1
        have hhx : sc = .const Eval.Builtin.here → sD = s := by
          intro h
          subst h
          rcases hh with h | h
          · exact h
          · simp [Lit.hasHere, lowerSlot, lowerConst] at h
        have hbodyOf : Eval.Goal.hasCallL hb = false → ∀ sD', isContextB V sD' = true →
            ∀ (outer pre bnd : List Nat) (σ' : Subst), Bd σ' bnd → (Lit.walkL outer pre bnd lb).2 = [] →
              SimL V dom pos neg sD' outer pre bnd σ' lb hb :=
          fun hnc' sD' hD' outer' pre' bnd' σ' hBd' hsafe' =>
            sim_list b lb hb sD' s outer' pre' bnd' σ' hq hlb hgb hnc' (Or.inr hhere)
              (hereOkL_of_no_here lb hhere) hsc.2 hD' hBd' hsafe'
        split at hg
        · rename_i x
          by_cases hx : x = Eval.Builtin.here
          · simp only [hx, ite_true, pure, Except.pure, Except.ok.injEq] at hg
            subst hg
            subst hx
            have e : lowerSlot (Query.Slot.const Eval.Builtin.here) = DTerm.here := by simp [lowerSlot, lowerConst]
            rw [e] at hsafe ⊢
            exact simG_flat (hbodyOf hnc) hD hBd hsafe
          · simp only [hx, ite_false, pure, Except.pure, Except.ok.injEq] at hg
            subst hg
            have hnc' : Eval.Goal.hasCallL hb = false := by simpa [Eval.Goal.hasCallL, Eval.Goal.hasCall] using hnc
            exact simG_scoped hVO (slot_rel (sD := sD) (s := Scope.all) (Query.Slot.const x) (y := .term (.ref x))
              (by simp only [Eval.ofSlot, Eval.ofConst, hx, ite_false]; rfl) (fun e => absurd (Query.Slot.const.inj e) hx))
              (hbodyOf hnc') hun hmatch hD hBd hsafe
        · cases hy : Eval.ofSlot s sc with
          | error e => simp [hy] at hg
          | ok y =>
            simp only [hy, pure, Except.pure, Except.ok.injEq] at hg
            subst hg
            have hnc' : Eval.Goal.hasCallL hb = false := by simpa [Eval.Goal.hasCallL, Eval.Goal.hasCall] using hnc
            exact simG_scoped hVO (slot_rel sc hy hhx) (hbodyOf hnc') hun hmatch hD hBd hsafe
theorem sim_list : ∀ (gs : List Query.Goal) (ls : List Lit) (hs : List Eval.Goal) (sD s : Scope)
    (outer pre bnd : List Nat) (σ : Subst), QNFL gs = true → lowerGoals gs = .ok ls →
    Eval.ofGoals s gs = .ok hs → Eval.Goal.hasCallL hs = false → (sD = s ∨ Lit.hasHereL ls = false) →
    Lit.hereOkL ls = true → Lit.scopedOkL ls = true → isContextB V sD = true → Bd σ bnd →
    (Lit.walkL outer pre bnd ls).2 = [] → SimL V dom pos neg sD outer pre bnd σ ls hs
  | [], ls, hs, sD, s, outer, pre, bnd, σ, _, hl, hg, _, _, _, _, _, hBd, _ => by
    simp only [lowerGoals, pure, Except.pure, Except.ok.injEq] at hl
    simp only [Eval.ofGoals, pure, Except.pure, Except.ok.injEq] at hg
    subst hl; subst hg
    refine ⟨by simp [Eval.Goal.varsL], ?_, ?_⟩
    · intro σ' hm
      simp only [evalLits, List.mem_singleton] at hm
      subst hm
      exact ⟨Sle.refl _, by simpa [Lit.walkL] using hBd, trivial⟩
    · intro τ hle _
      exact ⟨σ, by simp [evalLits], hle, by simpa [Lit.walkL] using hBd⟩
  | g :: gs, ls, hs, sD, s, outer, pre, bnd, σ, hq, hl, hg, hnc, hh, hhere, hsc, hD, hBd, hsafe => by
    simp only [QNFL, Bool.and_eq_true] at hq
    simp only [lowerGoals, bind, Except.bind, pure, Except.pure] at hl
    simp only [Eval.ofGoals, bind, Except.bind, pure, Except.pure] at hg
    cases h1 : lowerGoal g with
    | error e => simp [h1] at hl
    | ok l =>
      cases h2 : lowerGoals gs with
      | error e => simp [h1, h2] at hl
      | ok ls' =>
        simp only [h1, h2, Except.ok.injEq] at hl
        subst hl
        cases h3 : Eval.ofGoal s g with
        | error e => simp [h3] at hg
        | ok gl =>
          cases h4 : Eval.ofGoals s gs with
          | error e => simp [h3, h4] at hg
          | ok hs' =>
            simp only [h3, h4, Except.ok.injEq] at hg
            subst hg
            rw [hasCallL_append, Bool.or_eq_false_iff] at hnc
            simp only [Lit.hereOkL, Bool.and_eq_true] at hhere
            simp only [Lit.scopedOkL, Bool.and_eq_true] at hsc
            have hh1 : sD = s ∨ Lit.hasHere l = false := by
              rcases hh with h | h
              · exact Or.inl h
              · right; simp only [Lit.hasHereL, Bool.or_eq_false_iff] at h; exact h.1
            have hh2 : sD = s ∨ Lit.hasHereL ls' = false := by
              rcases hh with h | h
              · exact Or.inl h
              · right; simp only [Lit.hasHereL, Bool.or_eq_false_iff] at h; exact h.2
            have hsafe' := hsafe
            simp only [Lit.walkL, List.append_eq_nil_iff] at hsafe'
            exact simL_cons
              (sim_goal g l gl sD s _ bnd σ hq.1 h1 h3 hnc.1 hh1 hhere.1 hsc.1 hD hBd hsafe'.1)
              (fun σ1 hb1 => sim_list gs ls' hs' sD s outer _ _ σ1 hq.2 h2 h4 hnc.2 hh2 hhere.2 hsc.2 hD
                hb1 hsafe'.2)
end

end Main

end SimProof

end Metastrudel.Datalog
