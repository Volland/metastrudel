import Metastrudel.Datalog.NoCallFinal

/-!
# `answers_noCall_eq_eval`: negation

Task 2.5 of `add-reasoning-proofs`. The pieces `not` needs, before the simulation takes it in: the
`inNeg` flag changes nothing on Call-free literals, the free variables of a goal, and the case of
one `not` given the simulation of its body.
-/
namespace Metastrudel.Datalog

open Metastrudel.Eval (Subst CmpOp)

namespace SimProof

mutual
theorem evalLit_flag (E : Env) (b b' : Bool) (s : Scope) :
    ∀ (σ : Subst) (l : Lit), Lit.hasCall l = false → evalLit E b s σ l = evalLit E b' s σ l
  | σ, .match_ _, _ => rfl
  | σ, .cmp _ _ _, _ => rfl
  | σ, .call _ _, h => by simp [Lit.hasCall] at h
  | σ, .neg _, _ => rfl
  | σ, .or l r, h => by
    simp only [Lit.hasCall, Bool.or_eq_false_iff] at h
    simp only [evalLit, evalLits_flag E b b' s σ l h.1, evalLits_flag E b b' s σ r h.2]
  | σ, .scoped m body, h => by
    simp only [Lit.hasCall] at h
    simp only [evalLit]
    cases scopeOf s σ m with
    | none => rfl
    | some s' => simp only; rw [evalLits_flag E b b' s' σ body h]
theorem evalLits_flag (E : Env) (b b' : Bool) (s : Scope) :
    ∀ (σ : Subst) (ls : List Lit), Lit.hasCallL ls = false → evalLits E b s σ ls = evalLits E b' s σ ls
  | σ, [], _ => rfl
  | σ, l :: ls, h => by
    simp only [Lit.hasCallL, Bool.or_eq_false_iff] at h
    simp only [evalLits, evalLit_flag E b b' s σ l h.1]
    congr 1
    funext τ
    exact evalLits_flag E b b' s τ ls h.2
end

mutual
/-- The variables a goal reads from outside: those of a `not` body that are not its locals. -/
def fvG : Eval.Goal → List Eval.Var
  | .match_ m => m.vars
  | .cmp _ a b => a.vars ++ b.vars
  | .call _ as sc => as.flatMap Eval.Slot.vars ++ sc.vars
  | .not ls b => (Eval.Goal.varsL b).filter (fun v => !ls.contains v)
  | .scoped s b => s.vars ++ fvL b
def fvL : List Eval.Goal → List Eval.Var
  | [] => []
  | g :: gs => fvG g ++ fvL gs
end

theorem fvL_append (l l' : List Eval.Goal) : fvL (l ++ l') = fvL l ++ fvL l' := by
  induction l with
  | nil => rfl
  | cons g gs ih => simp [fvL, ih, List.append_assoc]

mutual
theorem SatGoal_fvcongr {I : Eval.Interp} {V : List Element} : ∀ (g : Eval.Goal) {s : Option Scope}
    {σ₁ σ₂ : Subst}, (∀ v ∈ fvG g, σ₁ v = σ₂ v) → (Eval.SatGoal I V s σ₁ g ↔ Eval.SatGoal I V s σ₂ g)
  | .match_ m, s, σ₁, σ₂, h => by
    simp only [Eval.SatGoal, Eval.SatMatch]
    exact exists_congr fun e => and_congr_right fun _ => by
      rw [Eval.matchesEl_congr (by simpa [fvG] using h)]
  | .cmp op a b, s, σ₁, σ₂, h => by
    simp only [fvG, List.mem_append] at h
    simp only [Eval.SatGoal]
    rw [Eval.Slot.get_congr (x := a) (fun v hv => h v (.inl hv)),
      Eval.Slot.get_congr (x := b) (fun v hv => h v (.inr hv))]
  | .not ls b, s, σ₁, σ₂, h => by
    refine Eval.SatGoal_not_congr (fun v hv hl => h v ?_)
    simp [fvG, hv, hl]
  | .scoped sl b, s, σ₁, σ₂, h => by
    simp only [fvG, List.mem_append] at h
    simp only [Eval.SatGoal]
    rw [Eval.Slot.scope?_congr (fun v hv => h v (.inl hv))]
    exact SatAll_fvcongr b (fun v hv => h v (.inr hv))
  | .call p as sc, s, σ₁, σ₂, h => by
    simp only [fvG, List.mem_append] at h
    simp only [Eval.SatGoal]
    rw [Eval.ScopeRef.resolve_congr' (fun v hv => h v (.inr hv)), Eval.mapM_get_congr as (fun v hv => h v (.inl hv))]
theorem SatAll_fvcongr {I : Eval.Interp} {V : List Element} : ∀ (gs : List Eval.Goal) {s : Option Scope}
    {σ₁ σ₂ : Subst}, (∀ v ∈ fvL gs, σ₁ v = σ₂ v) → (Eval.SatAll I V s σ₁ gs ↔ Eval.SatAll I V s σ₂ gs)
  | [], _, _, _, _ => by simp only [Eval.SatAll]
  | g :: gs, s, σ₁, σ₂, h => by
    simp only [fvL, List.mem_append] at h
    simp only [Eval.SatAll]
    exact and_congr (SatGoal_fvcongr g (fun v hv => h v (.inl hv))) (SatAll_fvcongr gs (fun v hv => h v (.inr hv)))
end

/-- `SimG` and `SimL` with free variables in place of every variable. -/
def SimG' (V : List Element) (dom : List Term) (pos neg : FactSet) (sD : Scope) (outer bnd : List Nat)
    (σ : Subst) (l : Lit) (gl : List Eval.Goal) : Prop :=
  (∀ v ∈ fvL gl, v ∈ (Lit.walk outer bnd l).1) ∧
  (∀ σ', σ' ∈ evalLit ⟨V, dom, pos, neg⟩ false sD σ l →
    Sle σ σ' ∧ Bd σ' (Lit.walk outer bnd l).1 ∧
      Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) σ' gl) ∧
  (∀ τ, Sle σ τ → Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) τ gl →
    ∃ σ', σ' ∈ evalLit ⟨V, dom, pos, neg⟩ false sD σ l ∧ Sle σ' τ ∧ Bd σ' (Lit.walk outer bnd l).1)

def SimL' (V : List Element) (dom : List Term) (pos neg : FactSet) (sD : Scope) (outer pre bnd : List Nat)
    (σ : Subst) (ls : List Lit) (hs : List Eval.Goal) : Prop :=
  (∀ v ∈ fvL hs, v ∈ (Lit.walkL outer pre bnd ls).1) ∧
  (∀ σ', σ' ∈ evalLits ⟨V, dom, pos, neg⟩ false sD σ ls →
    Sle σ σ' ∧ Bd σ' (Lit.walkL outer pre bnd ls).1 ∧
      Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) σ' hs) ∧
  (∀ τ, Sle σ τ → Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) τ hs →
    ∃ σ', σ' ∈ evalLits ⟨V, dom, pos, neg⟩ false sD σ ls ∧ Sle σ' τ ∧ Bd σ' (Lit.walkL outer pre bnd ls).1)

/-- One `not`, given the simulation of its body. -/
theorem simG_neg {V : List Element} {dom : List Term} {pos neg : FactSet} {sD : Scope} {outer bnd : List Nat}
    {σ : Subst} {lb : List Lit} {L : List Eval.Var} {hb : List Eval.Goal}
    (hbody : SimL' V dom pos neg sD outer [] bnd σ lb hb) (hnc : Lit.hasCallL lb = false)
    (hL : ∀ v ∈ Eval.Goal.varsL hb, v ∉ L → v ∈ bnd) (hloc : ∀ v ∈ L, v ∉ bnd) (hBd : Bd σ bnd) :
    SimG' V dom pos neg sD outer bnd σ (.neg lb) [.not L hb] := by
  obtain ⟨_, hsL, hcL⟩ := hbody
  have hw : (Lit.walk outer bnd (.neg lb)).1 = bnd := rfl
  unfold SimG'
  simp only [hw]
  have hev : evalLit ⟨V, dom, pos, neg⟩ false sD σ (.neg lb) =
      if (evalLits ⟨V, dom, pos, neg⟩ false sD σ lb).isEmpty then [σ] else [] := by
    simp only [evalLit]
    rw [evalLits_flag _ true false _ _ _ hnc]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [fvL, fvG, List.append_nil, List.mem_filter, Bool.not_eq_true'] at hv
    exact hL v hv.1 (by simpa [List.contains_iff_mem] using hv.2)
  · intro σ' hm
    rw [hev] at hm
    cases hemp : (evalLits ⟨V, dom, pos, neg⟩ false sD σ lb).isEmpty with
    | false => simp [hemp] at hm
    | true =>
      simp only [hemp, ite_true, List.mem_singleton] at hm
      subst hm
      refine ⟨Sle.refl _, hBd, ?_, trivial⟩
      simp only [Eval.SatGoal]
      rintro ⟨σ'', hag, hsat⟩
      have hle : Sle σ' σ'' := by
        intro v t hv
        by_cases hvL : v ∈ L
        · exact absurd ((hBd v).1 (by simp [hv])) (hloc v hvL)
        · rw [hag v hvL]; exact hv
      obtain ⟨σ1, hm1, _⟩ := hcL σ'' hle hsat
      rw [List.isEmpty_iff] at hemp
      rw [hemp] at hm1
      simp at hm1
  · intro τ hle hsat
    have hneg : ¬ ∃ σ'' : Subst, (∀ v, v ∉ L → σ'' v = τ v) ∧
        Eval.SatAll Eval.noCalls (V.map Eval.observe) (some sD) σ'' hb := hsat.1
    have hemp : (evalLits ⟨V, dom, pos, neg⟩ false sD σ lb).isEmpty = true := by
      cases hh : (evalLits ⟨V, dom, pos, neg⟩ false sD σ lb).isEmpty with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨σ1, hm1⟩ := List.exists_mem_of_ne_nil _ (by simpa [List.isEmpty_iff] using hh)
        obtain ⟨hle1, _, hsat1⟩ := hsL σ1 hm1
        apply hneg
        refine ⟨fun v => if v ∈ L then σ1 v else τ v, fun v hv => by simp [hv], ?_⟩
        refine (Eval.SatAll_congr hb (fun v hv => ?_)).1 hsat1
        by_cases hvL : v ∈ L
        · simp [hvL]
        · have hvb := hL v hv hvL
          obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((hBd v).2 hvb)
          simp [hvL, ht, hle1 v t ht, hle v t ht]
    exact ⟨σ, by rw [hev]; simp [hemp], hle, hBd⟩

theorem mem_sortVars {l : List Nat} {v : Nat} : v ∈ Eval.sortVars l ↔ v ∈ l := by
  have hd : ∀ (acc l : List Nat) (v : Nat),
      v ∈ l.foldl (fun acc v => if acc.contains v then acc else acc ++ [v]) acc ↔ v ∈ acc ∨ v ∈ l := by
    intro acc l
    induction l generalizing acc with
    | nil => intro v; simp
    | cons x xs ih =>
      intro v
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hx : acc.contains x = true
      · simp only [hx, ite_true]
        have : x ∈ acc := List.contains_iff_mem.1 hx
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl this
          · exact Or.inr h
      · simp only [hx, Bool.false_eq_true, ite_false, List.mem_append, List.mem_singleton]
        constructor
        · rintro ((h | rfl) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr h
  unfold Eval.sortVars
  rw [List.mem_mergeSort, hd]
  simp

theorem vars_sub_walk_aux : True := trivial

mutual
theorem walk_sub (outer : List Nat) (b : List Nat) : ∀ l : Lit, ∀ v ∈ (Lit.walk outer b l).1, v ∈ b ∨ v ∈ Lit.vars l
  | .match_ m, v, hv => by simpa [Lit.walk, Lit.vars] using hv
  | .call _ as, v, hv => by simpa [Lit.walk, Lit.vars] using hv
  | .cmp .eq x y, v, hv => by
    simp only [Lit.walk] at hv
    unfold eqStep at hv
    split at hv
    all_goals (try simp only [List.mem_append, List.mem_singleton] at hv)
    all_goals first
      | exact Or.inl hv
      | exact Or.inl (by simpa using hv)
      | (rcases hv with h | h
         · exact Or.inl h
         · right; simp [Lit.vars, DTerm.vars, h])
  | .cmp .ne x y, v, hv => Or.inl (by simpa [Lit.walk] using hv)
  | .cmp .lt x y, v, hv => Or.inl (by simpa [Lit.walk] using hv)
  | .cmp .le x y, v, hv => Or.inl (by simpa [Lit.walk] using hv)
  | .neg body, v, hv => Or.inl (by simpa [Lit.walk] using hv)
  | .or l r, v, hv => by
    simp only [Lit.walk, List.mem_filter, List.contains_iff_mem] at hv
    rcases walkL_sub outer [] b l v hv.1 with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [Lit.vars, h])
  | .scoped m body, v, hv => by
    simp only [Lit.walk] at hv
    rcases walkL_sub outer [] b body v hv with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [Lit.vars, h])
theorem walkL_sub (outer pre b : List Nat) : ∀ ls : List Lit, ∀ v ∈ (Lit.walkL outer pre b ls).1, v ∈ b ∨ v ∈ Lit.varsL ls
  | [], v, hv => Or.inl (by simpa [Lit.walkL] using hv)
  | l :: ls, v, hv => by
    simp only [Lit.walkL] at hv
    rcases walkL_sub outer _ _ ls v hv with h | h
    · rcases walk_sub _ b l v h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [Lit.varsL, h'])
    · exact Or.inr (by simp [Lit.varsL, h])
end

end SimProof

end Metastrudel.Datalog
