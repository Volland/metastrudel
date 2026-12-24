import Metastrudel.Frontend.Sparql.SemTriple

/-!
# A filter keeps the solutions it is true of

Task 4.1 (add-query-frontends-proofs), part B. The goals of a Kleene form hold of a valuation
exactly when the form holds of the solution it stands for (`KSem.TF`), so with `kleene_sound` a
filter keeps exactly the solutions the reference keeps (`finishFilter_sem`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Datalog.SatProof
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Clause Slot)

/-! ## The row of a solution -/

/-- The solution as a row over the value variables. -/
def rowS (s : TS) (μ : Sol) : ResultRow := (List.range s.next).map fun i => (nm s i).bind (at_ μ)

theorem cell_rowS {w : W} (hw : w.Ok) (μ : Sol) (i : Nat) : (rowS w.s μ).cell i = (nm w.s i).bind (at_ μ) := by
  by_cases h : i < w.s.next
  · simp [ResultRow.cell, rowS, h]
  · have : nm w.s i = none := by
      cases e : nm w.s i with
      | none => rfl
      | some v => exact absurd (hw.bnd _ _ ((nm_iff hw).mp e)) h
    simp [ResultRow.cell, rowS, h, this]

variable {env : Sparql.Env}

section
variable {V : List Element} {D : Den} {F : List PDef} {sc : Scope}

/-- A comparison goal compares the values of its arguments. -/
theorem cmp_sat {op : Eval.CmpOp} {a b : QTerm} (ha : Arg a) (hb : Arg b) {ρ : Nat → Term} :
    GSat V D sc ρ (.call (cmpId op) [a, b]) ↔ Eval.cmp op (tval ρ a) (tval ρ b) = true := by
  obtain ⟨x, h1, h2⟩ := arg_lower ha sc ρ
  obtain ⟨y, h3, h4⟩ := arg_lower hb sc ρ
  have hm : [a, b].mapM lowerTerm = .ok [x, y] := by
    simp only [List.mapM_cons, List.mapM_nil, h1, h3]; rfl
  have hl : lowerCall (cmpId op) [a, b] = .ok (.cmp op x y) := by
    rw [lowerCall_of_ok _ _ _ hm]
    cases op <;> rfl
  simp only [GSat, hl, Except.ok.injEq, exists_eq_left', LeafSat, h2, h4, Option.some.injEq]
  constructor
  · rintro ⟨_, _, rfl, rfl, h⟩; exact h
  · intro h; exact ⟨_, _, rfl, rfl, h⟩

theorem eqFlag_sat {ρ : Nat → Term} {f : QTerm} (hf : Arg f) {b : Bool} :
    GSat V D sc ρ (.call Eval.Builtin.eq [f, .val (.bool b)]) ↔ tval ρ f = .val (.bool b) := by
  rw [show Eval.Builtin.eq = cmpId .eq from rfl, cmp_sat hf (show Arg (.val (.bool b)) from trivial)]
  simp [Eval.cmp, tval]

/-! ## Kleene forms -/

/-- An operand names an Element other than `q.here`. -/
def OpOk : Operand → Prop
  | .term (.ref x) => x ≠ Eval.Builtin.here
  | _ => True

def _root_.Metastrudel.Frontend.KForm.opsOk : KForm → Prop
  | .goal (.cmp _ a b) => OpOk a ∧ OpOk b
  | .conj a b | .disj a b => a.opsOk ∧ b.opsOk
  | _ => True

def _root_.Metastrudel.Frontend.Expr.opsOk : Frontend.Expr → Prop
  | .cmp _ a b => OpOk a ∧ OpOk b
  | .and a b | .or a b => a.opsOk ∧ b.opsOk
  | .not a => a.opsOk
  | _ => True

theorem opsOk_TF : ∀ e : Frontend.Expr, e.opsOk → (Frontend.T e).opsOk ∧ (Frontend.F e).opsOk
  | .cmp op a b, h => by
    cases op <;> cases a <;> cases b <;>
      simp_all [Frontend.T, Frontend.F, TF, guarded, guard, cmpT, cmpF, KForm.opsOk, Expr.opsOk]
  | .bound _, _ => ⟨trivial, trivial⟩
  | .not e, h => (opsOk_TF e h).symm
  | .and a b, h | .or a b, h => ⟨⟨(opsOk_TF a h.1).1, (opsOk_TF b h.2).1⟩, (opsOk_TF a h.1).2, (opsOk_TF b h.2).2⟩
  | .lit b, _ => by cases b <;> exact ⟨trivial, trivial⟩
  | .atom _, _ => ⟨trivial, trivial⟩

section
variable {w : W} {fe : FEnv} {ρ : Nat → Term} {μ : Sol}

theorem fl_none {i : Nat} (hw : w.Ok) (r : Rep w fe ρ μ) (h : fl w.s fe i = none) : (rowS w.s μ).cell i = none := by
  rw [cell_rowS hw]
  unfold fl at h
  split at h
  · rename_i v e; rw [e]; exact r.out v (has_false.mpr h)
  · rename_i e; rw [e]; rfl

theorem fl_cell {i : Nat} {f : QTerm} (hw : w.Ok) (r : Rep w fe ρ μ) (h : fl w.s fe i = some f) :
    ∃ v, nm w.s i = some v ∧ (rowS w.s μ).cell i = at_ μ v ∧ ρ i = hold μ v ∧ tval ρ f = mark μ v := by
  unfold fl at h
  split at h
  · rename_i v e
    obtain ⟨x, n, k⟩ := r.ent v f h
    have n' := (nm_iff hw).mp e
    refine ⟨v, e, by rw [cell_rowS hw, e]; rfl, r.val (has_iff.mpr ⟨_, h⟩) n', k.2⟩
  · cases h

theorem flagGs_sat (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hw : w.Ok) (he : FeOk w fe) (r : Rep w fe ρ μ) (i : Nat) (b : Bool) :
    GSatL V D sc ρ (flagGs (fl w.s fe i) b) ↔ ((rowS w.s μ).cell i).isSome = b := by
  cases h : fl w.s fe i with
  | none =>
    rw [fl_none hw r h]
    cases b <;> simp [flagGs, GSatL, fail_sat hf]
  | some f =>
    obtain ⟨v, e, c, _, m⟩ := fl_cell hw r h
    rw [c]
    obtain ⟨_, _, _, rfl | ⟨x, rfl, _⟩⟩ := fl_some hw he h
    · have : (at_ μ v).isSome = true := by obtain ⟨t, ht⟩ := mark_tt.mp m; rw [ht]; rfl
      cases b <;> simp [flagGs, GSatL, fail_sat hf, this]
    · simp only [flagGs, var_ne_tt, Bool.false_eq_true, ite_false, GSatL, and_true]
      rw [eqFlag_sat (show Arg (.var x) from trivial), m]; simp [mark]

theorem opT_val (hw : w.Ok) (r : Rep w fe ρ μ) : ∀ {o : Operand}, OpOk o →
    Arg (opT w.s fe o) ∧ tval ρ (opT w.s fe o) = o.held (rowS w.s μ)
  | .term (.ref x), h => ⟨h, rfl⟩
  | .term (.val v), _ => ⟨trivial, rfl⟩
  | .var i, _ => by
    cases h : fl w.s fe i with
    | none =>
      simp only [opT, h, Option.isSome_none, Bool.false_eq_true, ite_false, Operand.held, Operand.value, fl_none hw r h]
      exact ⟨trivial, rfl⟩
    | some f =>
      obtain ⟨v, _, c, e, _⟩ := fl_cell hw r h
      simp only [opT, h, Option.isSome_some, ite_true, Operand.held, Operand.value, c]
      exact ⟨trivial, e⟩
end

theorem opT_vars (s s' : TS) (h : s'.vars = s.vars) (fe : FEnv) : opT s' fe = opT s fe ∧ fl s' fe = fl s fe := by
  have : fl s' fe = fl s fe := by funext i; simp only [fl, nm, h]
  exact ⟨by funext o; cases o with
    | var i => simp only [opT, this]
    | term t => cases t <;> rfl, this⟩

/-- What the goals of a form mean, for the solutions `G` the environment `fe` stands for; `σ μ j` is
the truth of atom `j` for `μ`. -/
def KSem (env : Sparql.Env) (V : List Element) (D : Den) (F : List PDef) (sc : Scope) (w : W) (fe : FEnv) (G : List Sol) (σ : Sol → Nat → Bool)
    (bd : Option (Nat × List QTerm)) (f : KForm) : Prop :=
  ∀ st : TS, st.vars = w.s.vars → st.atoms = w.s.atoms →
    ((((kform fe bd f).run env).run st).2.vars = w.s.vars ∧ (((kform fe bd f).run env).run st).2.atoms = w.s.atoms) ∧
    ((((kform fe bd f).run env).run st).2.defs.toList <+: F → ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ →
      (GSatL V D sc ρ (((kform fe bd f).run env).run st).1 ↔ f.holds (σ μ) (rowS w.s μ) = true))

/-- The binder of a disjunction holds of the solutions. -/
def BindS (V : List Element) (D : Den) (sc : Scope) (w : W) (fe : FEnv) (G : List Sol) (bd : Option (Nat × List QTerm)) : Prop :=
  ∀ bj l, bd = some (bj, l) → l = (pairs w.s fe).map (·.2) ∧ ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → GSat V D sc ρ (callDef bj l)

theorem KSem.of (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hs : isContextB V sc = true) {w : W} (hw : w.Ok) {fe : FEnv}
    (he : FeOk w fe) {G : List Sol} {σ : Sol → Nat → Bool} {bd : Option (Nat × List QTerm)} (hb : BindS V D sc w fe G bd) :
    ∀ f : KForm, f.opsOk → (bd = none → f.hasDisj = false) →
      f.atomsAll (fun j => ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → (GSat V D sc ρ (w.s.atoms.getD j failG) ↔ σ μ j = true)) →
      KSem env V D F sc w fe G σ bd f
  | .top, _, _, _ => fun st h1 h2 => by
    rw [kform, run_pure]; exact ⟨⟨h1, h2⟩, fun _ μ _ ρ _ => by simp [GSatL, KForm.holds]⟩
  | .bot, _, _, _ => fun st h1 h2 => by
    rw [kform, run_pure]; exact ⟨⟨h1, h2⟩, fun _ μ _ ρ _ => by simp [GSatL, KForm.holds, fail_sat hf]⟩
  | .goal (.flag i b), _, _, _ => fun st h1 h2 => by
    unfold kform
    rw [kflag_run, (opT_vars w.s st h1 fe).2]
    refine ⟨⟨h1, h2⟩, fun _ μ _ ρ r => ?_⟩
    rw [flagGs_sat hf hw he r]; simp [KForm.holds, KGoal.holds]
  | .goal (.cmp op a b), ho, _, _ => fun st h1 h2 => by
    have e : ((kform fe bd (.goal (.cmp op a b))).run env).run st = ([.call (cmpId op) [opT st fe a, opT st fe b]], st) := by
      rw [kform, kgoal]; simp only [run_bind, opTerm_run, run_pure]
    rw [e, (opT_vars w.s st h1 fe).1]
    refine ⟨⟨h1, h2⟩, fun _ μ _ ρ r => ?_⟩
    obtain ⟨a1, a2⟩ := opT_val hw r ho.1
    obtain ⟨b1, b2⟩ := opT_val hw r ho.2
    simp only [GSatL, and_true, cmp_sat a1 b1, a2, b2, KForm.holds, KGoal.holds]
  | .goal (.call j), _, _, ha => fun st h1 h2 => by
    have e : ((kform fe bd (.goal (.call j))).run env).run st = ([st.atoms.getD j failG], st) := rfl
    rw [e, h2]
    exact ⟨⟨h1, rfl⟩, fun _ μ hm ρ r => by simp only [GSatL, and_true, KForm.holds, KGoal.holds]; exact ha μ hm ρ r⟩
  | .goal (.ncall j), _, _, ha => fun st h1 h2 => by
    have e : ((kform fe bd (.goal (.ncall j))).run env).run st = ([.not [st.atoms.getD j failG]], st) := rfl
    rw [e, h2]
    refine ⟨⟨h1, rfl⟩, fun _ μ hm ρ r => ?_⟩
    simp only [GSatL, GSat, and_true, KForm.holds, KGoal.holds, ha μ hm ρ r, Bool.not_eq_true', Bool.not_eq_true]
  | .conj a b, ho, hn, ha => fun st h1 h2 => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := KSem.of hD hf hs hw he hb a ho.1 (fun h => by have := hn h; simp only [KForm.hasDisj, Bool.or_eq_false_iff] at this; exact this.1) ha.1 st h1 h2
    obtain ⟨⟨b1, b2⟩, b3⟩ := KSem.of hD hf hs hw he hb b ho.2 (fun h => by have := hn h; simp only [KForm.hasDisj, Bool.or_eq_false_iff] at this; exact this.2) ha.2 _ a1 a2
    have g := (pres_kform fe bd b env (((kform fe bd a).run env).run st).2).defs
    rw [kform]
    simp only [run_bind, run_pure]
    refine ⟨⟨b1, b2⟩, fun hF μ hm ρ r => ?_⟩
    rw [gsatL_append, a3 (g.trans hF) μ hm ρ r, b3 hF μ hm ρ r]
    simp [KForm.holds]
  | .disj a b, ho, hn, ha => fun st h1 h2 => by
    cases bd with
    | none => have := hn rfl; simp [KForm.hasDisj] at this
    | some p =>
      obtain ⟨bj, l⟩ := p
      obtain ⟨⟨a1, a2⟩, a3⟩ := KSem.of hD hf hs hw he hb a ho.1 (by simp) ha.1 st h1 h2
      obtain ⟨⟨b1, b2⟩, b3⟩ := KSem.of hD hf hs hw he hb b ho.2 (by simp) ha.2 _ a1 a2
      have g := (pres_kform fe (some (bj, l)) b env (((kform fe (some (bj, l)) a).run env).run st).2).defs
      obtain ⟨rfl, hb'⟩ := hb bj l rfl
      rw [kform]
      simp only [run_bind, run_pure]
      generalize ((kform fe (some (bj, (pairs w.s fe).map (·.2))) a).run env).run st = r1 at *
      generalize ((kform fe (some (bj, (pairs w.s fe).map (·.2))) b).run env).run r1.2 = r2 at *
      refine ⟨⟨b1, b2⟩, fun hF μ hm ρ r => ?_⟩
      have hF' : r2.2.defs.toList <+: F := (Preserves.newDef _ _ env r2.2).defs.trans hF
      have hj := defs_at (st := r2.2) (d := ⟨[((pairs w.s fe).map (·.2), callDef bj ((pairs w.s fe).map (·.2)) :: r1.1),
        ((pairs w.s fe).map (·.2), callDef bj ((pairs w.s fe).map (·.2)) :: r2.1)], ((pairs w.s fe).map (·.2)).length⟩) rfl hF
      simp only [GSatL, and_true]
      have side : ∀ gs (P : Prop), (∀ ρ, Rep w fe ρ μ → (GSatL V D sc ρ gs ↔ P)) →
          ((∃ ρ', GSatL V D sc ρ' (callDef bj ((pairs w.s fe).map (·.2)) :: gs) ∧
            ((pairs w.s fe).map (·.2)).map (tval ρ') = ((pairs w.s fe).map (·.2)).map (tval ρ)) ↔ P) := by
        intro gs P h
        constructor
        · rintro ⟨ρ', s1, e⟩
          rw [rep_row he r] at e
          exact (h ρ' (row_rep he r.out (fun v l => r.sure l) e)).mp s1.2
        · intro hp; exact ⟨ρ, ⟨hb' μ hm ρ r, (h ρ r).mpr hp⟩, rfl⟩
      show GSat V D sc ρ (callDef r2.2.defs.size _) ↔ _
      rw [callDef_sat hD hs hj (pairs_arg he) (by simpa using pairs_arg he)]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [side r1.1 _ fun ρ r => a3 (g.trans hF') μ hm ρ r, side r2.1 _ fun ρ r => b3 hF' μ hm ρ r]
      simp [KForm.holds]

/-! ## Whole filters -/

/-- What an atom's goal means: the truth `σ μ j` for each solution `μ`. -/
def AtomS (V : List Element) (D : Den) (sc : Scope) (w : W) (fe : FEnv) (G : List Sol) (σ : Sol → Nat → Bool) (j : Nat) : Prop :=
  ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → (GSat V D sc ρ (w.s.atoms.getD j failG) ↔ σ μ j = true)

/-- The solutions a filter keeps. -/
def keepS (w : W) (σ : Sol → Nat → Bool) (e : Frontend.Expr) (μ : Sol) : Bool := eval3 (σ μ) (rowS w.s μ) e == .true

theorem keepS_iff {w : W} {σ : Sol → Nat → Bool} {e : Frontend.Expr} {μ : Sol} :
    (Frontend.T e).holds (σ μ) (rowS w.s μ) = true ↔ keepS w σ e μ = true := by
  rw [(kleene_sound (σ μ) e (rowS w.s μ)).1, keepS, beq_iff_eq]

theorem GS.keep {w w1 : W} (le : W.Le w w1) {acc gs : List Goal} {fe : FEnv} {G : List Sol} (h : GS V D sc w acc fe G) {q : Sol → Bool}
    (hq : ∀ μ ∈ G, ∀ ρ, Rep w fe ρ μ → (GSatL V D sc ρ gs ↔ q μ = true)) : GS V D sc w1 (acc ++ gs) fe (G.filter q) where
  sound := fun ρ hρ => by
    rw [gsatL_append] at hρ
    obtain ⟨μ, hm, r⟩ := h.sound ρ hρ.1
    exact ⟨μ, List.mem_filter.mpr ⟨hm, (hq μ hm ρ r).mp hρ.2⟩, r.le le⟩
  compl := fun μ hm => by
    obtain ⟨hm, k⟩ := List.mem_filter.mp hm
    obtain ⟨ρ, h1, r⟩ := h.compl μ hm
    exact ⟨ρ, (gsatL_append _ _).mpr ⟨h1, (hq μ hm ρ r).mpr k⟩, r.le le⟩
  func := fun μ hm => h.func μ (List.mem_filter.mp hm).1

/-- **A group's filter** keeps the solutions it is true of, after goals `pre` that read the
group's variables only. -/
theorem finishFilter_semP (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hs : isContextB V sc = true) {w : W} (hw : w.Ok)
    {pre acc : List Goal} {fe : FEnv} (gi : GI w pre acc fe)
    (hpre : ∀ ρ ρ', ((pairs w.s fe).map (·.2)).map (tval ρ) = ((pairs w.s fe).map (·.2)).map (tval ρ') → GSatL V D sc ρ pre → GSatL V D sc ρ' pre) {G : List Sol} (h : w.s.defs.toList <+: F → GS V D sc w (pre ++ acc) fe G)
    {σ : Sol → Nat → Bool} (φ : Option Frontend.Expr)
    (ha : ∀ e, φ = some e → e.atomsAll (AtomG w fe) ∧ e.opsOk ∧ (w.s.defs.toList <+: F → e.atomsAll (AtomS V D sc w fe G σ))) :
    Run env w (finishFilter pre acc fe φ) fun w1 gs => GR w1 pre gs fe ∧
      (w1.s.defs.toList <+: F → GS V D sc w1 (pre ++ gs) fe (match φ with | none => G | some e => G.filter (keepS w σ e))) := by
  refine (Run.exact (finishFilter_guard hw gi φ fun e he => (ha e he).1)).post fun w1 gs h1 le q => ?_
  obtain ⟨gr, q⟩ := q
  refine ⟨gr, fun hF => ?_⟩
  have h := h (le.grows.defs.trans hF)
  have he := gi.eo
  cases φ with
  | none =>
    unfold finishFilter at q
    rw [run_pure] at q
    obtain ⟨rfl, _⟩ := Prod.mk.inj q
    exact h.le le
  | some e =>
    obtain ⟨_, ho, ha⟩ := ha e rfl
    have at' := (atomsAll_TF _ e (ha (le.grows.defs.trans hF))).1
    have oT := (opsOk_TF e ho).1
    unfold finishFilter at q
    dsimp only at q ⊢
    split at q
    · have ea : ((envArgs fe).run env).run w.s = ((pairs w.s fe).map (·.2), w.s) := by
        obtain ⟨U, Sg, _, _, e1, e2⟩ := Run.envArgs (env := env) hw he
        have e1 := congrArg W.s e1
        exact Prod.ext e2 e1
      simp only [run_bind, ea, run_pure] at q
      have hj : ∀ F', (((newDef [((pairs w.s fe).map (·.2), orderGoals (closeWith pre ((pairs w.s fe).map (·.2)) acc))] ((pairs w.s fe).map (·.2)).length).run env).run w.s).2.defs.toList <+: F' →
          F'[w.s.defs.size]? = some ⟨[((pairs w.s fe).map (·.2), orderGoals (closeWith pre ((pairs w.s fe).map (·.2)) acc))], ((pairs w.s fe).map (·.2)).length⟩ := fun F' h => defs_at rfl h
      have hb : ((newDef [((pairs w.s fe).map (·.2), orderGoals (closeWith pre ((pairs w.s fe).map (·.2)) acc))] ((pairs w.s fe).map (·.2)).length).run env).run w.s =
          (w.s.defs.size, { w.s with defs := w.s.defs.push ⟨[((pairs w.s fe).map (·.2), orderGoals (closeWith pre ((pairs w.s fe).map (·.2)) acc))], ((pairs w.s fe).map (·.2)).length⟩ }) := rfl
      rw [hb] at q hj
      dsimp only at q hj
      have g := (pres_kform fe (some (w.s.defs.size, (pairs w.s fe).map (·.2))) (Frontend.T e) env
        { w.s with defs := w.s.defs.push ⟨[((pairs w.s fe).map (·.2), orderGoals (closeWith pre ((pairs w.s fe).map (·.2)) acc))], ((pairs w.s fe).map (·.2)).length⟩ }).defs
      have hj := fun hF' => hj F (g.trans hF')
      have cl : ∀ hF', ∀ ρ, (∃ μ ∈ G, ((pairs w.s fe).map (·.2)).map (tval ρ) = rowOf fe μ) → GSat V D sc ρ (callDef w.s.defs.size ((pairs w.s fe).map (·.2))) :=
        fun hF' ρ ⟨μ, hm, e⟩ => by
          rw [callDef_sat hD hs (hj hF') (pairs_arg he) (by simpa using pairs_arg he)]
          obtain ⟨ρ', h1, r⟩ := h.compl μ hm
          refine ⟨_, List.mem_singleton.mpr rfl, ρ', (gsatL_order _).mpr ?_, (rep_row he r).trans e.symm⟩
          rcases closeWith_or pre ((pairs w.s fe).map (·.2)) acc with ⟨_, e⟩ | e <;> rw [e]
          · exact ((gsatL_append _ _).mp h1).2
          · exact h1
      have cl' : ∀ hF', ∀ ρ, GSatL V D sc ρ pre → GSat V D sc ρ (callDef w.s.defs.size ((pairs w.s fe).map (·.2))) →
          ∃ μ ∈ G, ((pairs w.s fe).map (·.2)).map (tval ρ) = rowOf fe μ := fun hF' ρ hp hb => by
        rw [callDef_sat hD hs (hj hF') (pairs_arg he) (by simpa using pairs_arg he)] at hb
        simp only [List.mem_singleton, exists_eq_left] at hb
        obtain ⟨ρ', h1, e⟩ := hb
        have h1 := (gsatL_order _).mp h1
        have h2 : GSatL V D sc ρ' (pre ++ acc) := by
          rcases closeWith_or pre ((pairs w.s fe).map (·.2)) acc with ⟨_, e'⟩ | e' <;> rw [e'] at h1
          · exact (gsatL_append _ _).mpr ⟨hpre ρ ρ' e.symm hp, h1⟩
          · exact h1
        obtain ⟨μ, hm, r⟩ := h.sound ρ' h2
        exact ⟨μ, hm, e.symm.trans (rep_row he r)⟩
      have ks := fun (hF' : (((kform fe (some (w.s.defs.size, (pairs w.s fe).map (·.2))) (Frontend.T e)).run env).run
          { w.s with defs := w.s.defs.push ⟨[((pairs w.s fe).map (·.2), orderGoals (closeWith pre ((pairs w.s fe).map (·.2)) acc))], ((pairs w.s fe).map (·.2)).length⟩ }).2.defs.toList <+: F) =>
        (KSem.of (env := env) (σ := σ) hD hf hs hw he (G := G) (bd := some (w.s.defs.size, (pairs w.s fe).map (·.2)))
        (fun bj l hbl => by
          cases hbl
          exact ⟨rfl, fun μ hm ρ r => cl hF' ρ ⟨μ, hm, rep_row he r⟩⟩) (Frontend.T e) oT (by simp) at'
          { w.s with defs := w.s.defs.push ⟨[((pairs w.s fe).map (·.2), orderGoals (closeWith pre ((pairs w.s fe).map (·.2)) acc))], ((pairs w.s fe).map (·.2)).length⟩ } rfl rfl).2 hF'
      generalize ((kform fe (some (w.s.defs.size, (pairs w.s fe).map (·.2))) (Frontend.T e)).run env).run _ = r at *
      obtain ⟨rfl, e2⟩ := Prod.mk.inj q
      rw [← e2] at hF
      rw [show ∀ (b : Goal) k, pre ++ b :: k = (pre ++ [b]) ++ k from fun _ _ => by simp]
      refine GS.keep le ⟨fun ρ hρ => ?_, fun μ hm => ?_, h.func⟩ fun μ hm ρ r => (ks hF μ hm ρ r).trans keepS_iff
      · rw [gsatL_append] at hρ
        obtain ⟨μ, hm, e⟩ := cl' hF ρ hρ.1 hρ.2.1
        exact ⟨μ, hm, row_rep he (fun v hv => h.out hm hv) (h.certain hm) e⟩
      · obtain ⟨ρ, h1, r⟩ := h.compl μ hm
        exact ⟨ρ, (gsatL_append _ _).mpr ⟨((gsatL_append _ _).mp h1).1, cl hF ρ ⟨μ, hm, rep_row he r⟩, trivial⟩, r⟩
    · rename_i hn
      simp only [run_bind, run_pure] at q
      have ks := KSem.of (env := env) (σ := σ) hD hf hs hw he (G := G) (bd := none) (by intro _ _ h; cases h) (Frontend.T e) oT (fun _ => by simpa using hn) at' w.s rfl rfl
      generalize ((kform fe none (Frontend.T e)).run env).run w.s = r at *
      obtain ⟨rfl, e2⟩ := Prod.mk.inj q
      rw [← e2] at hF
      rw [← List.append_assoc]
      exact GS.keep le h fun μ hm ρ r => (ks.2 hF μ hm ρ r).trans keepS_iff


/-- **A group's filter** keeps the solutions it is true of. -/
theorem finishFilter_sem (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hs : isContextB V sc = true) {w : W} (hw : w.Ok)
    {acc : List Goal} {fe : FEnv} (gi : GI w [] acc fe) {G : List Sol} (h : w.s.defs.toList <+: F → GS V D sc w acc fe G)
    {σ : Sol → Nat → Bool} (φ : Option Frontend.Expr)
    (ha : ∀ e, φ = some e → e.atomsAll (AtomG w fe) ∧ e.opsOk ∧ (w.s.defs.toList <+: F → e.atomsAll (AtomS V D sc w fe G σ))) :
    Run env w (finishFilter [] acc fe φ) fun w1 gs => GR w1 [] gs fe ∧
      (w1.s.defs.toList <+: F → GS V D sc w1 gs fe (match φ with | none => G | some e => G.filter (keepS w σ e))) :=
  finishFilter_semP hD hf hs hw gi (fun _ _ _ _ => trivial) h φ ha
end

end Metastrudel.Frontend.Sparql
