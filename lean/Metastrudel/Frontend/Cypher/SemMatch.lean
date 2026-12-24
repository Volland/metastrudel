import Metastrudel.Frontend.Cypher.SemAccess
import Metastrudel.Frontend.Sparql.SemGroup

/-!
# `WHERE` and a plain `MATCH` mean what the reference says

Task 4.2 (add-query-frontends-proofs). An atom of a translated filter holds exactly when its path
pattern matches with the variables bound so far (`pathPred_sem`), so a filter keeps the rows the
reference keeps (`applyCond_sem`), and a `MATCH` gives the rows it gives (`matchPlain_sem`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)
open Metastrudel.Datalog.SatProof

variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {sc : Scope} {labels : List Id} {c : Ref.Ctx}

/-! ## Different relationships -/

theorem uniq_sat {ρ : Nat → Term} : ∀ xs : List Nat, GSatL V D sc ρ (uniqueness xs) ↔ (xs.map ρ).Nodup
  | [] => by simp [uniqueness, GSatL]
  | x :: xs => by
    have one : ∀ ys : List Nat, GSatL V D sc ρ (ys.map fun s => (.call Eval.Builtin.ne [.var x, .var s] : Goal)) ↔ ∀ y ∈ ys, ρ x ≠ ρ y := fun ys => by
      rw [gsatL_iff]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall_congr' fun y => imp_congr_right fun _ => ?_
      rw [show Eval.Builtin.ne = cmpId .ne from rfl, cmp_sat (show Arg (.var x) from trivial) (show Arg (.var y) from trivial)]
      simp [Eval.cmp, tval]
    unfold uniqueness
    rw [gsatL_append, one, uniq_sat xs, List.map_cons, List.nodup_cons]
    refine and_congr_left fun _ => ?_
    simp only [List.mem_map, not_exists, not_and]
    exact forall_congr' fun y => imp_congr_right fun _ => ne_comm

theorem nodup_some {l : List String} {f : String → Term} : (l.map fun v => some (f v)).Nodup ↔ (l.map f).Nodup := by
  unfold List.Nodup
  simp only [List.pairwise_map, ne_eq, Option.some.injEq]

/-- The goals of a list of patterns, with their relationships different. -/
theorem pats_sat {w : W} {ps : List PathPat} {gs : List Goal} {ρ : Nat → Term} (h : GSatL V D sc ρ gs ↔ ∀ p ∈ ps, PathHolds c (fun v => some (rd w ρ v)) p) :
    GSatL V D sc ρ (gs ++ uniqueness ((patRels ps).map (valOf w.s))) ↔ PatsHold c (fun v => some (rd w ρ v)) ps := by
  rw [gsatL_append, h, uniq_sat, List.map_map]
  exact and_congr_right fun _ => nodup_some.symm

theorem PatsHold.congr {g g' : String → Option Term} {ps : List PathPat} (h : ∀ v ∈ patNames ps, g v = g' v) (k : PatsHold c g ps) : PatsHold c g' ps := by
  have h' : ∀ p ∈ ps, ∀ v ∈ pathNames' p, g v = g' v := fun p hp v hv => h v (List.mem_flatMap.mpr ⟨p, hp, hv⟩)
  refine ⟨fun p hp => (k.1 p hp).congr (h' p hp), ?_⟩
  rw [← List.map_congr_left (f := g)]
  · exact k.2
  · intro v hv
    obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
    exact h' p hp v (relNames_sub v hv)

theorem CtxOk.ends (hc : CtxOk V sc env labels c) : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes := fun r hr => by
  rw [hc.pg] at hr ⊢; obtain ⟨h1, h2, _⟩ := mem_rels.mp hr; exact ⟨h1, h2⟩

/-! ## Path predicates -/

/-- Atom `j` holds exactly when `p` matches with the variables of `fe` bound. -/
def PathAtom (c : Ref.Ctx) (V : List Element) (D : Den) (F : List PDef) (sc : Scope) (fe : FEnv) (w : W) (j : Nat) (p : PathPat) : Prop :=
  ∃ goal, w.s.atoms[j]? = some goal ∧ ∀ w2 : W, w2.Ok → W.Le w w2 → w2.s.defs.toList <+: F → ∀ ρ ν, Rep w2 fe ρ ν →
    (GSat V D sc ρ goal ↔ PathMatches c fe.has (at_ ν) p)

theorem PathAtom.le {fe : FEnv} {w w' : W} (h : W.Le w w') {j : Nat} {p : PathPat} (a : PathAtom c V D F sc fe w j p) : PathAtom c V D F sc fe w' j p := by
  obtain ⟨g, h1, h2⟩ := a
  exact ⟨g, atoms_grow h h1, fun w2 hw2 le => h2 w2 hw2 (h.trans le)⟩

theorem pathPred_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w : W} (hw : w.Ok) (fe : FEnv) {p : PathPat} (hp : PredOk fe p) (hnm : PathNm env labels p) :
    Run env w (trExpr fe (.path p)) fun w1 φ => ∃ j, φ = .atom j ∧ AtomG w1 fe j ∧ PathAtom c V D F sc fe w1 j p := by
  unfold trExpr
  dsimp only
  refine Run.bind (Run.valArgs hw _) fun w1 args h1 _ ha => ?_
  have look : ∀ v ∈ pathNames' p, List.lookup v (addCertain fe (pathNames' p)) = some tt := fun v hv => by
    rw [lookup_addCertain, ite_eq_left hv]
    cases e : List.lookup v fe with
    | none => rfl
    | some f => rw [hp v hv f e]; rfl
  refine Run.bind (Run.both (path_guard _ p h1 look) (path_sem hD hsc hf hc _ hnm h1 look)) fun w2 r h2 le2 ⟨q2, w2', es, h2', le2', s1, s2, s3⟩ => ?_
  have ofA : ∀ t ∈ args, ∃ v x, t = .var x ∧ Named w2 v x ∧ v ∈ pathNames' p ∧ List.lookup v fe = some tt := fun t ht => by
    rw [ha.1] at ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, n⟩ := ha.2 v hv
    obtain ⟨hv, hf⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hv)
    obtain ⟨f, l⟩ := has_iff.mp hf
    exact ⟨v, x, by rw [n.val], n.le le2, hv, by rw [l, hp v hv f l]⟩
  have toA : ∀ v ∈ pathNames' p, fe.has v = true → ∀ x, Named w2 v x → (.var x : QTerm) ∈ args := fun v hv hh x n => by
    have hm : v ∈ ((pathNames' p).filter fe.has).eraseDups := List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hv, hh⟩)
    obtain ⟨y, n'⟩ := ha.2 v hm
    have : y = x := by have := n'.le le2; unfold Named at this n; rw [n] at this; exact (Option.some.inj this).symm
    rw [ha.1]; exact List.mem_map.mpr ⟨v, hm, by rw [n'.val, this]⟩
  refine Run.bind (Run.newDefIs h2 _ (realZs_wf args) _ _ fun c hc => ?_) fun w3 j h3 le3 d => ?_
  · rw [List.mem_singleton] at hc; subst hc
    refine ClauseG.real (kap w2 (addCertain fe (pathNames' p))) (fun t ht => ?_) (On.order ((q2.1.append (uniqueness_guard _ q2.2.1)).any _))
    obtain ⟨v, x, rfl, n, hv, _⟩ := ofA t ht
    exact ⟨by simp [ff], Or.inl (kap_tt h2 n (look v hv))⟩
  · refine Run.bind (Run.atom h3 d.1 fun t ht => ?_) fun w4 a h4 le4 ha => Run.pure h4 _ ⟨a, rfl, ha.1, _, ha.2, fun w5 h5 le5 hF ρ ν rep => ?_⟩
    · obtain ⟨v, x, rfl, n, _, l⟩ := ofA t ht
      exact ⟨v, x, rfl, n.le le3, l⟩
    · have hF3 := (le4.trans le5).grows.defs.trans hF
      have hF2 : w2'.s.defs.toList <+: F := by rw [es]; exact le3.grows.defs.trans hF3
      have le25 := (le3.trans le4).trans le5
      have argA : ∀ t ∈ args, Arg t := fun t ht => by obtain ⟨_, _, rfl, _⟩ := ofA t ht; trivial
      -- the body, by the values of the path's variables
      have body : ∀ ρ', GSatL V D sc ρ' (orderGoals (r.1 ++ uniqueness r.2)) ↔ PatsHold c (fun v => some (rd w2 ρ' v)) [p] := fun ρ' => by
        have e : ∀ v, rd w2' ρ' v = rd w2 ρ' v := fun v => by unfold rd valOf; rw [es]
        have hr : r.2 = (patRels [p]).map (valOf w2'.s) := by rw [s2]; simp [patRels]
        rw [gsatL_order, hr, pats_sat (c := c) (ps := [p]) (by rw [s3 hF2 ρ']; simp)]
        simp only [e]
      have nmd : ∀ v ∈ pathNames' p, ∃ x, Named w2 v x := q2.2.2
      have val' : ∀ v ∈ pathNames' p, fe.has v = true → ∀ x, Named w2 v x → at_ ν v = some (ρ x) := fun v hv hh x n => by
        obtain ⟨f, l⟩ := has_iff.mp hh
        have := hp v hv f l; subst this
        obtain ⟨t, ht⟩ := rep.sure l
        rw [rep.val hh (n.le le25), ht]; simp [hold, ht]
      rw [callDef_sat hD hsc (defs_look hF3 d.2) argA (by intro c hc; rw [List.mem_singleton] at hc; subst hc; exact argA)]
      simp only [List.mem_singleton, exists_eq_left, body]
      constructor
      · rintro ⟨ρ', k1, k2⟩
        refine ⟨_, fun v hv hh => ?_, k1⟩
        obtain ⟨x, n⟩ := nmd v hv
        rw [val' v hv hh x n, rd_named n]
        exact congrArg some (List.map_inj_left.mp k2 _ (toA v hv hh x n))
      · rintro ⟨g', k1, k2⟩
        have bd := (k2.1 p (by simp)).bound
        refine ⟨fun y => match nm w2.s y with | some v => (g' v).getD filler | none => filler, k2.congr fun v hv => ?_, List.map_inj_left.mpr fun t ht => ?_⟩
        · obtain ⟨x, n⟩ := nmd v (by simpa [patNames] using hv)
          obtain ⟨t, ht⟩ := bd v (by simpa [patNames] using hv)
          rw [rd_named n, (nm_iff h2).mpr n]; dsimp only; rw [ht]; rfl
        · obtain ⟨v, x, rfl, n, hv, l⟩ := ofA t ht
          show (match nm w2.s x with | some v => (g' v).getD filler | none => filler) = ρ x
          rw [(nm_iff h2).mpr n]
          dsimp only
          rw [k1 v hv (has_iff.mpr ⟨_, l⟩), val' v hv (has_iff.mpr ⟨_, l⟩) x n]; rfl

/-! ## Filters -/

def OperNm : Operand → Prop
  | .lit l _ => LitOk l
  | _ => True

/-- The names and literals of an expression are known. -/
def ExprNm (env : Sparql.Env) (labels : List Id) : Expr → Prop
  | .or a b | .and a b => ExprNm env labels a ∧ ExprNm env labels b
  | .not e => ExprNm env labels e
  | .bool _ _ => True
  | .cmp _ a b _ => OperNm a ∧ OperNm b
  | .isNull _ a _ => OperNm a
  | .path p => PathNm env labels p

def OpC (w : W) (o : Frontend.Operand) : Operand → Prop
  | .var v => ∃ x, o = .var x ∧ Named w (varKey v.name) x
  | .prop v k => ∃ x, o = .var x ∧ Named w (propKey (varKey v.name) k.name) x
  | .lit l _ => o = .term (.val (cyLitValue l)) ∧ LitOk l

/-- The expression a filter becomes; `A j p`: atom `j` stands for the path predicate `p`. -/
inductive CM (A : Nat → PathPat → Prop) (w : W) : Frontend.Expr → Expr → Prop
  | or {x y a b} : CM A w x a → CM A w y b → CM A w (.or x y) (.or a b)
  | and {x y a b} : CM A w x a → CM A w y b → CM A w (.and x y) (.and a b)
  | not {x a} : CM A w x a → CM A w (.not x) (.not a)
  | bool {b sp} : CM A w (.lit b) (.bool b sp)
  | cmp {op o o' a b sp} : OpC w o a → OpC w o' b → CM A w (.cmp op o o') (.cmp op a b sp)
  | null {x neg a sp} : OpC w (.var x) a → CM A w (if neg = true then .bound x else .not (.bound x)) (.isNull neg a sp)
  | nullLit {t neg a sp} : OpC w (.term t) a → CM A w (.lit neg) (.isNull neg a sp)
  | path {j p} : A j p → CM A w (.atom j) (.path p)

theorem OpC.le {w w' : W} (h : W.Le w w') {o : Frontend.Operand} : ∀ {a : Operand}, OpC w o a → OpC w' o a
  | .var _, ⟨x, e, n⟩ | .prop _ _, ⟨x, e, n⟩ => ⟨x, e, n.le h⟩
  | .lit _ _, k => k

theorem CM.mono {A B : Nat → PathPat → Prop} {w w' : W} (h : W.Le w w') (hA : ∀ j g, A j g → B j g) {x : Frontend.Expr} {e : Expr}
    (k : CM A w x e) : CM B w' x e := by
  induction k with
  | or _ _ i j => exact .or i j
  | and _ _ i j => exact .and i j
  | not _ i => exact .not i
  | bool => exact .bool
  | cmp a b => exact .cmp (a.le h) (b.le h)
  | null a => exact .null (a.le h)
  | nullLit a => exact .nullLit (a.le h)
  | path a => exact .path (hA _ _ a)

theorem OpC.ok {w : W} {o : Frontend.Operand} : ∀ {a : Operand}, OpC w o a → OpOk o
  | .var _, ⟨_, e, _⟩ | .prop _ _, ⟨_, e, _⟩ => by subst e; trivial
  | .lit _ _, ⟨e, _⟩ => by subst e; trivial

theorem CM.ops {A : Nat → PathPat → Prop} {w : W} {x : Frontend.Expr} {e : Expr} (k : CM A w x e) : x.opsOk := by
  induction k with
  | or _ _ i j => exact ⟨i, j⟩
  | and _ _ i j => exact ⟨i, j⟩
  | not _ i => exact i
  | cmp a b => exact ⟨a.ok, b.ok⟩
  | @null x neg a sp _ => cases neg <;> trivial
  | bool | nullLit _ | path _ => trivial

theorem CM.atoms {A : Nat → PathPat → Prop} {w : W} {x : Frontend.Expr} {e : Expr} (k : CM A w x e) : x.atomsAll fun j => ∃ p, A j p := by
  induction k with
  | or _ _ i j => exact ⟨i, j⟩
  | and _ _ i j => exact ⟨i, j⟩
  | not _ i => exact i
  | path a => exact ⟨_, a⟩
  | @null x neg a sp _ => cases neg <;> trivial
  | bool | nullLit _ | cmp _ _ => trivial

theorem OpC.value {w : W} (hw : w.Ok) {ν : Sparql.Ref.Sol} {o : Frontend.Operand} : ∀ {a : Operand}, OpC w o a →
    (∀ x ∈ operandAccess a, at_ ν (propKey x.1 x.2) = propVal c (at_ ν x.1) x.2) → o.value (rowS w.s ν) = opG c (at_ ν) a
  | .var v, ⟨x, e, n⟩, _ => by subst e; simp only [Operand.value, cell_rowS hw, (nm_iff hw).mpr n, Option.bind_some, opG]
  | .prop v k, ⟨x, e, n⟩, h => by
    subst e; simp only [Operand.value, cell_rowS hw, (nm_iff hw).mpr n, Option.bind_some, opG]
    exact h (varKey v.name, k.name) (by simp [operandAccess])
  | .lit l sp, ⟨e, h⟩, _ => by subst e; simp only [Operand.value, opG, h.litOf]; rfl

open Classical in
theorem CM.eval {A : Nat → PathPat → Prop} {w : W} (hw : w.Ok) {ν : Sparql.Ref.Sol} {σ : Nat → Bool} {B : String → Bool}
    (hA : ∀ j p, A j p → (σ j = true ↔ PathMatches c B (at_ ν) p)) {x : Frontend.Expr} {e : Expr} (k : CM A w x e) :
    (∀ x ∈ exprAccesses e, at_ ν (propKey x.1 x.2) = propVal c (at_ ν x.1) x.2) → eval3 σ (rowS w.s ν) x = evalG c B (at_ ν) e := by
  induction k with
  | or _ _ i j | and _ _ i j =>
    intro h; simp only [exprAccesses, List.mem_append] at h
    simp only [eval3, evalG]; rw [i fun x hx => h x (Or.inl hx), j fun x hx => h x (Or.inr hx)]
  | not _ i => intro h; simp only [eval3, evalG]; rw [i h]
  | bool => intro _; rfl
  | cmp a b =>
    intro h; simp only [exprAccesses, List.mem_append] at h
    simp only [eval3, evalG]; rw [a.value (c := c) hw fun x hx => h x (Or.inl hx), b.value (c := c) hw fun x hx => h x (Or.inr hx)]
    cases opG c (at_ ν) _ <;> cases opG c (at_ ν) _ <;> rfl
  | @null x neg a sp o =>
    intro h
    have e : ((rowS w.s ν).cell x) = opG c (at_ ν) a := o.value (c := c) hw h
    cases neg <;> simp only [ite_true, Bool.false_eq_true, ite_false, eval3, evalG, e] <;> cases opG c (at_ ν) a <;> rfl
  | @nullLit t neg a sp o =>
    intro h
    cases a with
    | lit l sp => simp only [eval3, evalG, opG, o.2.litOf]; cases neg <;> rfl
    | var v => obtain ⟨_, e, _⟩ := o; cases e
    | prop v k => obtain ⟨_, e, _⟩ := o; cases e
  | @path j p a =>
    intro _
    simp only [eval3, evalG]
    congr 1
    rw [Bool.eq_iff_iff, hA j p a, decide_eq_true_eq]

theorem Run.opC {w : W} (hw : w.Ok) : ∀ o : Operand, OperNm o → Run env w (Cypher.trOperand o) fun w1 x => OpC w1 x o
  | .var v, _ => by unfold Cypher.trOperand; exact Run.bind (Run.varOf hw _) fun _ x h _ n => Run.pure h _ ⟨x, rfl, n⟩
  | .prop v k, _ => by unfold Cypher.trOperand; exact Run.bind (Run.varOf hw _) fun _ x h _ n => Run.pure h _ ⟨x, rfl, n⟩
  | .lit l sp, h => by unfold Cypher.trOperand; exact Run.pure hw _ ⟨rfl, h⟩

theorem expr_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c) (fe : FEnv) :
    ∀ (e : Expr) {w : W}, w.Ok → (∀ p ∈ exprPaths e, PredOk fe p) → ExprNm env labels e →
      Run env w (trExpr fe e) fun w1 φ => CM (fun j p => AtomG w1 fe j ∧ PathAtom c V D F sc fe w1 j p) w1 φ e
  | .or a b, w, hw, h, nm | .and a b, w, hw, h, nm => by
    unfold trExpr
    refine Run.bind (expr_sem hD hsc hf hc fe a hw (fun p hp => h p (List.mem_append_left _ hp)) nm.1) fun w1 x h1 _ hx => ?_
    refine Run.bind (expr_sem hD hsc hf hc fe b h1 (fun p hp => h p (List.mem_append_right _ hp)) nm.2) fun w2 y h2 le2 hy => Run.pure h2 _ ?_
    have hx := hx.mono le2 fun j p (a : AtomG w1 fe j ∧ PathAtom c V D F sc fe w1 j p) => (⟨a.1.le le2, a.2.le le2⟩ : AtomG w2 fe j ∧ PathAtom c V D F sc fe w2 j p)
    constructor <;> assumption
  | .not e, w, hw, h, nm => by
    unfold trExpr
    exact Run.bind (expr_sem hD hsc hf hc fe e hw h nm) fun w1 x h1 _ hx => Run.pure h1 _ (.not hx)
  | .bool b _, w, hw, _, _ => by unfold trExpr; exact Run.pure hw _ .bool
  | .cmp op a b _, w, hw, _, nm => by
    unfold trExpr
    exact Run.bind (Run.opC hw a nm.1) fun _ x h1 _ ha => Run.bind (Run.opC h1 b nm.2) fun _ y h2 le2 hb => Run.pure h2 _ (.cmp (ha.le le2) hb)
  | .isNull neg a sp, w, hw, _, nm => by
    unfold trExpr
    refine Run.bind (Run.opC hw a nm) fun w1 x h1 _ ha => ?_
    cases x with
    | var i => exact Run.pure h1 _ (.null ha)
    | term t => exact Run.pure h1 _ (.nullLit ha)
  | .path p, w, hw, h, nm =>
    (pathPred_sem hD hsc hf hc hw fe (h p (by simp [exprPaths])) nm).post fun _ _ _ _ ⟨_, e, a⟩ => e ▸ .path a

/-- The goals `pre` only depend on the values the environment's arguments have. -/
def PreOk (V : List Element) (D : Den) (sc : Scope) (w : W) (fe : FEnv) (pre : List Goal) : Prop :=
  ∀ ρ ρ', (∀ z ∈ pairs w.s fe, tval ρ z.2 = tval ρ' z.2) → GSatL V D sc ρ pre → GSatL V D sc ρ' pre

theorem PreOk.nil {w : W} {fe : FEnv} : PreOk V D sc w fe [] := fun _ _ _ h => h

theorem PreOk.mono {w w' : W} (le : W.Le w w') {fe fe' : FEnv} (hf : FeOk w fe) (e : Ext fe fe') {pre : List Goal} (h : PreOk V D sc w fe pre) :
    PreOk V D sc w' fe' pre := fun ρ ρ' k => h ρ ρ' fun z hz => k z (by
  rw [← pairs_le le hf] at hz
  obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp hz
  exact List.mem_flatMap.mpr ⟨p, lookup_mem _ _ _ (e _ _ (hf.self p hp)), hz⟩)

theorem RowOk.at_ {fe : FEnv} {μ : Row} (r : RowOk c fe μ) {v : String} (hv : isPropKey v = false) : at_ (view fe μ) v = val μ v := by
  rw [at_view]
  split
  · rfl
  · rename_i h
    exact (val_none (Bool.eq_false_iff.mpr fun k => h (r.keys v k hv))).symm

theorem RowOk.has_eq {fe : FEnv} {μ : Row} (r : RowOk c fe μ) {v : String} (hv : isPropKey v = false) : fe.has v = key μ v :=
  Bool.eq_iff_iff.mpr ⟨r.has v, fun h => r.keys v h hv⟩

theorem GS.orderR {w : W} {pre gs : List Goal} {fe : FEnv} {G : List Sparql.Ref.Sol} (k : GS V D sc w (pre ++ gs) fe G) : GS V D sc w (pre ++ orderGoals gs) fe G where
  sound := fun ρ hρ => k.sound ρ (by rw [gsatL_append, gsatL_order] at hρ; rw [gsatL_append]; exact hρ)
  compl := fun μ hμ => by
    obtain ⟨ρ, h, r⟩ := k.compl μ hμ
    exact ⟨ρ, by rw [gsatL_append] at h; rw [gsatL_append, gsatL_order]; exact h, r⟩
  func := k.func

/-- The rows a `WHERE` keeps. -/
def whereRows (c : Ref.Ctx) (e : Expr) (μ : Row) : List Row :=
  (Ref.expandAccesses c [μ] (exprAccesses e)).filter fun μ'' => Ref.evalExpr c μ'' e == .true

theorem applyCond_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (hpre : PreOk V D sc w fe pre) {e : Expr}
    (h : ∀ p ∈ exprPaths e, PredOk fe p) (hnm : ExprNm env labels e) (ha : AccFe env c fe (exprAccesses e)) {R : List Row}
    (cs : w.s.defs.toList <+: F → CS c V D sc w (pre ++ acc) fe R) :
    Run env w (applyCond fe pre acc e) fun w1 q => CP w1 pre fe q ∧
      (w1.s.defs.toList <+: F → CS c V D sc w1 (pre ++ q.1) q.2 (R.flatMap (whereRows c e))) := by
  unfold applyCond
  refine Run.bind (accessAll_sem hD hsc hf hc hw g ha cs) fun w1 q h1 le1 a1 => ?_
  obtain ⟨acc', fe'⟩ := q
  obtain ⟨a1, hh, cs1⟩ := a1
  dsimp only at a1 hh cs1 ⊢
  refine Run.bind (expr_sem hD hsc hf hc fe' e h1 (fun p hp v hv f l => ?_) hnm) fun w2 φ h2 le2 hφ => ?_
  · rcases a1.new v (has_iff.mpr ⟨f, l⟩) with hn | hn
    · obtain ⟨f', l'⟩ := has_iff.mp hn
      have := a1.ext _ _ l'
      dsimp only at this
      rw [l] at this; cases this; exact h p hp v hv _ l'
    · rw [pathNames_not_prop p v hv] at hn; cases hn
  have pre2 : PreOk V D sc w2 fe' pre := hpre.mono (le1.trans le2) g.eo a1.ext
  have truth : w2.s.defs.toList <+: F → ∀ j p, PathAtom c V D F sc fe' w2 j p → ∀ ρ ν, Rep w2 fe' ρ ν →
      (GSat V D sc ρ (w2.s.atoms.getD j failG) ↔ PathMatches c fe'.has (Sparql.at_ ν) p) := by
    intro hF j p ⟨goal, k1, k2⟩ ρ ν r
    have : w2.s.atoms.getD j failG = goal := by rw [Array.getD_eq_getD_getElem?, k1]; rfl
    rw [this]; exact k2 w2 h2 (W.Le.refl _) hF ρ ν r
  have valueE : w2.s.defs.toList <+: F → ∀ j p, PathAtom c V D F sc fe' w2 j p → ∀ ν, (∃ ρ, Rep w2 fe' ρ ν) →
      (atomV V D sc w2 fe' ν j = true ↔ PathMatches c fe'.has (Sparql.at_ ν) p) := by
    intro hF j p a ν ⟨ρ, r⟩
    simp only [atomV, decide_eq_true_eq]
    exact ⟨fun ⟨ρ', r', k⟩ => (truth hF j p a ρ' ν r').mp k, fun k => ⟨ρ, r, (truth hF j p a ρ ν r).mpr k⟩⟩
  refine Run.bind (finishFilter_semP hD hf hsc h2 (a1.gi.le h1 h2 le2) (fun ρ ρ' k => pre2 ρ ρ' fun z hz => ?_)
    (fun hF => ((cs1 (le2.grows.defs.trans hF)).le le2).gs) (σ := atomV V D sc w2 fe') (some φ) fun e' he => ?_) fun w3 gs h3 le3 rs =>
      Run.pure h3 _ ⟨⟨rs.1.finish (Or.inl rfl), a1.ext, a1.new⟩, fun hF => ?_⟩
  · rw [List.map_map, List.map_map] at k
    exact List.map_inj_left.mp k z hz
  · cases he
    refine ⟨atomsAll_mono' (fun j ⟨_, a, _⟩ => a) _ hφ.atoms, hφ.ops, fun hF => atomsAll_mono' (fun j ⟨p, _, a⟩ => ?_) _ hφ.atoms⟩
    intro ν _ ρ r
    rw [truth hF j p a ρ ν r, valueE hF j p a ν ⟨ρ, r⟩]
  · have hF2 := le3.grows.defs.trans hF
    have cs2 := (cs1 (le2.grows.defs.trans hF2)).le le2
    have keep : ∀ μ ∈ accRows c R (exprAccesses e).eraseDups, keepS w2 (atomV V D sc w2 fe') φ (view fe' μ) = (Ref.evalExpr c μ e == .true) := fun μ hμ => by
      have ro := cs2.rows μ hμ
      have hr : ∃ ρ, Rep w2 fe' ρ (view fe' μ) := by
        obtain ⟨ρ, _, r⟩ := cs2.gs.compl _ (List.mem_map.mpr ⟨μ, hμ, rfl⟩); exact ⟨ρ, r⟩
      have ks : ∀ x ∈ exprAccesses e, key μ (propKey x.1 x.2) = true := fun x hx => ro.has _ (hh x (List.mem_eraseDups.mpr hx))
      unfold keepS
      rw [hφ.eval (c := c) h2 (fun j p a => valueE hF2 j p a.2 _ hr) fun x hx => ?_, evalExpr_eq hc.ends ro.prop e ks]
      · congr 1
        refine evalG_congr e (fun v _ => ro.at_ (isPropKey_var _)) fun p _ v hv => ?_
        have np := pathNames_not_prop p v hv
        exact ⟨ro.has_eq np, fun _ => ro.at_ np⟩
      · rw [at_view_has (hh x (List.mem_eraseDups.mpr hx)), ro.at_ (ha x hx).2.1]
        exact (ro.prop _ _ _ (key_iff.mp (ks x hx))).2
    have rows : ∀ μ, μ ∈ R.flatMap (whereRows c e) ↔ μ ∈ (accRows c R (exprAccesses e).eraseDups).filter fun μ => Ref.evalExpr c μ e == .true := fun μ => by
      rw [List.mem_filter, show accRows c R (exprAccesses e).eraseDups = Ref.expandAccesses c R (exprAccesses e) from (expandAccesses_eq _ _).symm, expand_mem]
      simp only [whereRows, List.mem_flatMap, List.mem_filter]
      exact ⟨fun ⟨a, h1, h2, h3⟩ => ⟨⟨a, h1, h2⟩, h3⟩, fun ⟨⟨a, h1, h2⟩, h3⟩ => ⟨a, h1, h2, h3⟩⟩
    refine CS.mem ⟨?_, fun μ hμ => cs2.rows μ (List.mem_filter.mp hμ).1⟩ rows
    have := GS.orderR (rs.2 hF)
    refine this.mem fun ν => ?_
    simp only [List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨μ, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨μ, h1, rfl⟩, by rw [keep μ h1]; exact h2⟩
    · rintro ⟨⟨μ, h1, rfl⟩, h2⟩; exact ⟨μ, ⟨h1, by rw [← keep μ h1]; exact h2⟩, rfl⟩

/-! ## A plain `MATCH` -/

/-- The names, literals and accesses of a clause are known. -/
structure MatchNm (env : Sparql.Env) (labels : List Id) (c : Ref.Ctx) (fe : FEnv) (m : MatchClause) : Prop where
  pats : ∀ p ∈ m.pats, PathNm env labels p
  cond : ∀ e, m.cond = some e → ExprNm env labels e ∧ AccFe env c (addCertain fe (patNames m.pats)) (exprAccesses e)

/-- The rows of `μ` a clause keeps, before it is made optional. -/
def keptRows (c : Ref.Ctx) (m : MatchClause) (μ : Row) : List Row :=
  ((matched c m.pats [(μ, [])]).map (·.1)).flatMap fun μ' => match m.cond with
    | some e => whereRows c e μ'
    | none => [μ']

theorem has_addCertain {fe : FEnv} {vs : List String} {v : String} : (addCertain fe vs).has v = true ↔ fe.has v = true ∨ v ∈ vs := by
  rw [has_iff, lookup_addCertain, has_iff]
  cases List.lookup v fe with
  | some f => simp
  | none => by_cases h : v ∈ vs <;> simp [h]

theorem pats_np {ps : List PathPat} {v : String} (h : v ∈ patNames ps) : isPropKey v = false := by
  obtain ⟨p, _, h⟩ := List.mem_flatMap.mp h; exact pathNames_not_prop p v h

/-- A row extended by a match has the environment with the match's variables. -/
theorem RowOk.match {fe : FEnv} {μ μ' : Row} (r : RowOk c fe μ) {ps : List PathPat} (e : Ext' μ μ' (patNames ps)) : RowOk c (addCertain fe (patNames ps)) μ' where
  has := fun v h => by
    unfold key
    rcases has_addCertain.mp h with h | h
    · rw [e.old _ _ (key_iff.mp (r.has v h))]; rfl
    · obtain ⟨t, h⟩ := e.bound v h; rw [h]; rfl
  keys := fun v h np => by
    refine has_addCertain.mpr ?_
    by_cases hv : v ∈ patNames ps
    · exact Or.inr hv
    · refine Or.inl (r.keys v ?_ np); unfold key at h ⊢; rwa [e.same v hv] at h
  prop := fun v k o h => by
    rw [e.same _ fun hv => by have := pats_np hv; rw [propKey_isProp] at this; cases this] at h
    obtain ⟨h1, h2⟩ := r.prop v k o h
    have old := e.old _ _ (key_iff.mp h1)
    exact ⟨by unfold key; rw [old]; rfl, by rw [h2, val_of old]⟩

/-- The solutions of the patterns' goals extend the rows by the matches. -/
theorem match_extend (hc : CtxOk V sc env labels c) {w w' : W} (hw : w.Ok) (hw' : w'.Ok) (le : W.Le w w') {acc gs : List Goal} {fe : FEnv} {R : List Row}
    (cs : CS c V D sc w acc fe R) (hf : FeOk w fe) (hu : ∀ x ∈ goalsV acc, VarIn w fe x) {ps : List PathPat} (cl : Clear fe (patNames ps))
    (hn : ∀ v ∈ patNames ps, ∃ x, Named w' v x) (m : ∀ ρ, GSatL V D sc ρ gs ↔ PatsHold c (fun v => some (rd w' ρ v)) ps) :
    CS c V D sc w' (acc ++ gs) (addCertain fe (patNames ps)) (R.flatMap fun μ => (matched c ps [(μ, [])]).map (·.1)) := by
  have snd : ∀ μ ∈ R, ∀ μ' ∈ (matched c ps [(μ, [])]).map (·.1), Ext' μ μ' (patNames ps) ∧ PatsHold c (val μ') ps ∧ RowOk c (addCertain fe (patNames ps)) μ' :=
    fun μ hμ μ' h => by obtain ⟨e, k⟩ := matched_sound hc.ends h; exact ⟨e, k, (cs.rows μ hμ).match e⟩
  have ext : ∀ μ ∈ R, ∀ μ' ∈ (matched c ps [(μ, [])]).map (·.1), Extends (view fe μ) (view (addCertain fe (patNames ps)) μ') (patNames ps) ∧
      ∀ v ∈ patNames ps, ∃ t, Sparql.at_ (view (addCertain fe (patNames ps)) μ') v = some t := fun μ hμ μ' h => by
    obtain ⟨e, _, ro⟩ := snd μ hμ μ' h
    refine ⟨⟨fun v t ht => ?_, fun v hv => ?_, fun _ => view_fun _ _⟩, fun v hv => ?_⟩
    · rw [at_view] at ht
      split at ht
      · rename_i hh; rw [at_view_has (has_addCertain.mpr (Or.inl hh))]; exact e.val ht
      · cases ht
    · rw [at_view, at_view]
      have : ((addCertain fe (patNames ps)).has v = true) = (fe.has v = true) := propext (has_addCertain.trans (by simp [hv]))
      simp only [this]
      split
      · unfold val; rw [e.same v hv]
      · rfl
    · obtain ⟨t, h⟩ := e.bound v hv
      exact ⟨t, by rw [at_view_has (has_addCertain.mpr (Or.inr hv)), val_of h]⟩
  refine ⟨GS.extend hw hw' le cs.gs hf hu (Nat.le_refl _) cl hn (P := fun ν => PatsHold c (Sparql.at_ ν) ps) (fun ρ ν rs => ?_) (fun a ha ν le' hp => ?_) fun a ha => ?_, fun μ' hm => ?_⟩
  · have rdE : ∀ ρ', (∀ x, x < w.s.next ∨ (∃ v, Named w' v x) → ρ' x = ρ x) → ∀ v ∈ patNames ps, some (rd w' ρ' v) = Sparql.at_ ν v := fun ρ' h v hv => by
      obtain ⟨x, n⟩ := hn v hv
      rw [rd_named n, rs v hv x n, h x (Or.inr ⟨v, n⟩)]
    exact ⟨fun ⟨ρ', h, k⟩ => ((m ρ').mp k).congr (rdE ρ' h), fun k => ⟨ρ, fun _ _ => rfl, (m ρ).mpr (k.congr fun v hv => (rdE ρ (fun _ _ => rfl) v hv).symm)⟩⟩
  · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp ha
    have ro := cs.rows μ hμ
    let g : String → Option Term := fun v => if key μ v = true then val μ v else Sparql.at_ ν v
    have ge : ∀ v, isPropKey v = false → key μ v = true → ∀ t, val μ v = some t → Sparql.at_ ν v = some t := fun v np hk t ht =>
      le' v t (by rw [ro.at_ np]; exact ht)
    have ag : Agree μ g := fun v o h => by
      show o = if _ then _ else _
      rw [ite_eq_left (by unfold key; rw [h]; rfl), val_of h]
    have hg : PatsHold c g ps := hp.congr fun v hv => by
      show _ = if _ then _ else _
      split
      · rename_i hk
        obtain ⟨f, l⟩ := has_iff.mp (ro.keys v hk (pats_np hv))
        have := cl v hv f l; subst this
        obtain ⟨t, ht⟩ := cs.gs.certain ha v l
        rw [ro.at_ (pats_np hv)] at ht
        rw [ht]; exact ge v (pats_np hv) hk t ht
      · rfl
    obtain ⟨μ', hm, ag'⟩ := matched_complete (c := c) ag hg
    obtain ⟨x1, x2⟩ := ext μ hμ μ' hm
    refine ⟨_, List.mem_map.mpr ⟨μ', List.mem_flatMap.mpr ⟨μ, hμ, hm⟩, rfl⟩, fun v t ht => ?_, x1, x2⟩
    by_cases hv : v ∈ patNames ps
    · obtain ⟨e, _, ro'⟩ := snd μ hμ μ' hm
      rw [ro'.at_ (pats_np hv)] at ht
      have hk : key μ' v = true := by obtain ⟨t, h⟩ := e.bound v hv; unfold key; rw [h]; rfl
      have := ag' v _ (key_iff.mp hk)
      rw [ht] at this
      change some t = if _ then _ else _ at this
      split at this
      · rename_i hk'; exact ge v (pats_np hv) hk' t this.symm
      · exact this.symm
    · rw [x1.same v hv] at ht; exact le' v t ht
  · obtain ⟨μ', hm, rfl⟩ := List.mem_map.mp ha
    obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨x1, x2⟩ := ext μ hμ μ' hm
    obtain ⟨_, k, ro'⟩ := snd μ hμ μ' hm
    exact ⟨_, List.mem_map.mpr ⟨μ, hμ, rfl⟩, x1, x2, k.congr fun v hv => (ro'.at_ (pats_np hv)).symm⟩
  · obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm; exact (snd μ hμ μ' hm).2.2

theorem matchPlain_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w : W} (hw : w.Ok) {pre acc : List Goal} {fe : FEnv} (g : GI w pre acc fe) (hpre : PreOk V D sc w fe pre) (m : MatchClause)
    (cl : Clear fe (patNames m.pats)) (hq : ∀ q ∈ preds m, PredOk (addCertain fe (patNames m.pats)) q) (hnm : MatchNm env labels c fe m) {R : List Row}
    (cs : w.s.defs.toList <+: F → CS c V D sc w (pre ++ acc) fe R) :
    Run env w (trMatchPlain fe pre acc m) fun w1 q => CP w1 pre (addCertain fe (patNames m.pats)) q ∧
      (w1.s.defs.toList <+: F → CS c V D sc w1 (pre ++ q.1) q.2 (R.flatMap (keptRows c m))) := by
  unfold trMatchPlain
  dsimp only
  rw [show m.pats.flatMap pathNames' = patNames m.pats from rfl, guards_nil cl]
  have look := look_certain cl
  generalize hfe : addCertain fe (patNames m.pats) = fe' at look hq
  refine Run.bind (Run.forIn _ (fun d w1 (st : List Goal × List Nat) => RG w1 fe' st.1 ∧ (∀ x ∈ st.2, RT w1 fe' (.var x)) ∧
    (∀ v ∈ patNames d, ∃ x, Named w1 v x) ∧ st.2 = (patRels d).map (valOf w1.s) ∧
    (w1.s.defs.toList <+: F → ∀ ρ, GSatL V D sc ρ st.1 ↔ ∀ p ∈ d, PathHolds c (fun v => some (rd w1 ρ v)) p)) m.pats [] w ([], []) hw
    ⟨RG.nil, by simp, by simp [patNames], rfl, by simp [GSatL]⟩ ?_) fun w1 st h1 le1 q => ?_
  · rintro w1 d p ⟨gs, rs⟩ h1 _ ⟨r, hr⟩ ⟨i1, i2, i3, i4, i5⟩
    have hp : p ∈ m.pats := by rw [show m.pats = d ++ p :: r by simpa using hr]; simp
    have lk : ∀ v ∈ pathNames' p, List.lookup v fe' = some tt := fun v hv => look v (List.mem_flatMap.mpr ⟨p, hp, hv⟩)
    refine Run.bind (Run.both (path_guard fe' p h1 lk) (path_sem hD hsc hf hc fe' (hnm.pats p hp) h1 lk)) fun w2 a h2 le2 ⟨q2, w2', es, h2', le2', s1, s2, s3⟩ =>
      Run.pure h2 _ ⟨_, rfl, (i1.le h1 h2 le2).append q2.1, fun x hx => ?_, fun v hv => ?_, ?_, fun hF ρ => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact (i2 x hx).le h1 h2 le2
      · exact q2.2.1 x hx
    · unfold patNames at hv; rw [List.flatMap_append] at hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨x, n⟩ := i3 v hv; exact ⟨x, n.le le2⟩
      · exact q2.2.2 v (by simpa using hv)
    · have vo : ∀ v, valOf w2'.s v = valOf w2.s v := fun v => by rw [es]
      show rs ++ a.2 = _
      dsimp only at i4
      unfold patRels at i4 ⊢
      rw [i4, s2, List.flatMap_append, List.map_append]
      congr 1
      · refine List.map_congr_left fun v hv => ?_
        obtain ⟨p', hp', hv⟩ := List.mem_flatMap.mp hv
        obtain ⟨x, n⟩ := i3 v (List.mem_flatMap.mpr ⟨p', hp', relNames_sub v hv⟩)
        rw [n.val, (n.le le2).val]
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact List.map_congr_left fun v _ => vo v
    · have e : ∀ v, rd w2' ρ v = rd w2 ρ v := fun v => by unfold rd valOf; rw [es]
      show GSatL V D sc ρ (gs ++ a.1) ↔ _
      rw [gsatL_append, i5 (le2.grows.defs.trans hF) ρ, s3 (by rw [es]; exact hF) ρ]
      simp only [e, List.mem_append, List.mem_singleton]
      have old : ∀ p' ∈ d, (PathHolds c (fun v => some (rd w1 ρ v)) p' ↔ PathHolds c (fun v => some (rd w2 ρ v)) p') := fun p' hp' => by
        have k : ∀ v ∈ pathNames' p', some (rd w1 ρ v) = some (rd w2 ρ v) := fun v hv => by
          obtain ⟨x, n⟩ := i3 v (List.mem_flatMap.mpr ⟨p', hp', hv⟩); rw [rd_le le2 n]
        exact ⟨fun h => h.congr k, fun h => h.congr fun v hv => (k v hv).symm⟩
      constructor
      · rintro ⟨h1, h2⟩ p' (hp' | rfl)
        · exact (old p' hp').mp (h1 p' hp')
        · exact h2
      · exact fun h => ⟨fun p' hp' => (old p' hp').mpr (h p' (Or.inl hp')), h p (Or.inr rfl)⟩
  · obtain ⟨gs, rs⟩ := st
    obtain ⟨q1, q2, q3, q4, q5⟩ := q
    simp only [List.nil_append] at q1 q2 q3 q4 q5 ⊢
    have g1 := g.le hw h1 le1
    have back : ∀ v b, List.lookup v fe' = some (.var b) → List.lookup v fe = some (.var b) := fun v b h => by
      rw [← hfe, lookup_addCertain] at h
      cases e : List.lookup v fe with
      | some f => rw [e] at h; exact h
      | none => rw [e] at h; split at h <;> simp [tt] at h
    have gi : GI w1 pre (acc ++ [] ++ gs ++ uniqueness rs) fe' := by
      rw [List.append_nil, List.append_assoc]
      exact g1.add h1 (hfe ▸ Ext.addCertain fe _) (hfe ▸ g1.eo.addCertain _ q3) back (q1.append (uniqueness_guard _ q2))
    have cs1 : w1.s.defs.toList <+: F → CS c V D sc w1 (pre ++ (acc ++ [] ++ gs ++ uniqueness rs)) fe' (R.flatMap fun μ => (matched c m.pats [(μ, [])]).map (·.1)) := fun hF => by
      have := match_extend hc hw h1 le1 (cs (le1.grows.defs.trans hF)) g.eo (fun x hx => GI.usesP hw g (Or.inl hx)) cl q3 (gs := gs ++ uniqueness rs) fun ρ => by
        rw [q4]; exact pats_sat (q5 hF ρ)
      rw [hfe] at this
      simpa only [List.append_nil, List.append_assoc] using this
    unfold preds at hq
    have hcn := hnm.cond
    rw [hfe] at hcn
    cases hcond : m.cond with
    | none =>
      refine Run.pure h1 _ ⟨⟨gi.done.finish (Or.inl rfl), Ext.refl _, fun _ h => Or.inl h⟩, fun hF => (?_ : CS c V D sc w1 _ fe' _)⟩
      have k := cs1 hF
      have e : R.flatMap (keptRows c m) = R.flatMap fun μ => (matched c m.pats [(μ, [])]).map (·.1) := by
        congr 1; funext μ; unfold keptRows; rw [hcond]; simp
      rw [e]
      exact ⟨GS.orderR k.gs, k.rows⟩
    | some e =>
      rw [hcond] at hq
      obtain ⟨n1, n2⟩ := hcn e hcond
      refine (applyCond_sem hD hsc hf hc h1 gi (hpre.mono le1 g.eo (hfe ▸ Ext.addCertain fe _)) hq n1 n2 cs1).post fun w2 q _ _ ⟨r1, r2⟩ => ⟨r1, fun hF => ?_⟩
      have := r2 hF
      rw [List.flatMap_assoc] at this
      have e : keptRows c m = fun μ => ((matched c m.pats [(μ, [])]).map (·.1)).flatMap (whereRows c e) := by
        funext μ; unfold keptRows; rw [hcond]
      rw [e]; exact this

end Metastrudel.Frontend.Cypher
