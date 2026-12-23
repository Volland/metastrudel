import Metastrudel.Frontend.Cypher.RenameKey

/-!
# Variable names do not change identity: Cypher

`add-query-frontends-proofs` 2.1. Renaming the variables and the aliases of a query by an
injective map leaves everything of the translation but the column names as it was
(`cypher_translate_rename`). The proof runs the translator on both queries side by side
(`Com`, `RenameRun.lean`), with the keys renamed by the map of `RenameKey.lean`.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Clause)

/-! ## The renaming -/

def Ident.ren (r : String → String) (i : Ident) : Ident := { i with name := r i.name }
def NodePat.ren (r : String → String) (n : NodePat) : NodePat := { n with var := n.var.map (Ident.ren r) }
def RelPat.ren (r : String → String) (n : RelPat) : RelPat := { n with var := n.var.map (Ident.ren r) }
def PathPat.ren (r : String → String) (p : PathPat) : PathPat :=
  { head := p.head.ren r, steps := p.steps.map fun q => (q.1.ren r, q.2.ren r) }
def Operand.ren (r : String → String) : Operand → Operand
  | .var v => .var (v.ren r)
  | .prop v k => .prop (v.ren r) k
  | .lit l sp => .lit l sp
def Expr.ren (r : String → String) : Expr → Expr
  | .or a b => .or (a.ren r) (b.ren r)
  | .and a b => .and (a.ren r) (b.ren r)
  | .not e => .not (e.ren r)
  | .bool b sp => .bool b sp
  | .cmp op a b sp => .cmp op (a.ren r) (b.ren r) sp
  | .isNull neg a sp => .isNull neg (a.ren r) sp
  | .path p => .path (p.ren r)
def MatchClause.ren (r : String → String) (m : MatchClause) : MatchClause :=
  { m with pats := m.pats.map (PathPat.ren r), cond := m.cond.map (Expr.ren r) }
def Item.ren (r : String → String) (i : Item) : Item := { e := i.e.ren r, alias := i.alias.map (Ident.ren r) }
def Single.ren (r : String → String) (s : Single) : Single :=
  { s with
    clauses := s.clauses.map (MatchClause.ren r)
    items := s.items.map (Item.ren r)
    order := s.order.map fun k => { k with e := k.e.ren r } }
/-- Every variable and every alias renamed. -/
def Query.ren (r : String → String) (q : Query) : Query :=
  { first := q.first.ren r, rest := q.rest.map fun p => (p.1, p.2.ren r) }

section
variable {r ρ : String → String} (hk : KeyMap r ρ)
include hk

theorem nodeName_ren (n : NodePat) : nodeName (n.ren r) = ρ (nodeName n) := by
  unfold nodeName NodePat.ren
  cases n.var with
  | none => exact (hk.anon _).symm
  | some v => exact (hk.var v.name).symm

theorem relName_ren (n : RelPat) : relName (n.ren r) = ρ (relName n) := by
  unfold relName RelPat.ren
  cases n.var with
  | none => exact (hk.anon _).symm
  | some v => exact (hk.var v.name).symm

theorem pathNames_ren (p : PathPat) : pathNames' (p.ren r) = (pathNames' p).map ρ := by
  unfold pathNames' PathPat.ren
  simp only [List.flatMap_map, List.map_cons, List.map_flatMap, nodeName_ren hk, relName_ren hk, List.map_nil]

theorem patsNames_ren (ps : List PathPat) : (ps.map (PathPat.ren r)).flatMap pathNames' = (ps.flatMap pathNames').map ρ := by
  simp only [List.flatMap_map, List.map_flatMap, pathNames_ren hk]

/-! ## Patterns -/

omit hk in
theorem com_nameId (s : String) : Com ρ id (nameId s) (nameId s) := by
  unfold nameId
  refine Com.bind (f := id) (fun _ _ => rfl) fun env => ?_
  dsimp only [id]
  split <;> exact Com.pure _ rfl

/-- A loop that adds one goal per entry, by the entry's name. -/
theorem com_names {α : Type} (nm : α → String) (g : α → Id → Goal) (xs : List α) (gs : List Goal) :
    Com ρ id (forIn xs gs fun a r => do let i ← nameId (nm a); pure (ForInStep.yield (r ++ [g a i])) : TM (List Goal))
      (forIn xs gs fun a r => do let i ← nameId (nm a); pure (ForInStep.yield (r ++ [g a i]))) := by
  have := Com.forIn (r := ρ) (id : α → α) (id : List Goal → List Goal)
    (body := fun a r => do let i ← nameId (nm a); pure (ForInStep.yield (r ++ [g a i])))
    (body' := fun a r => do let i ← nameId (nm a); pure (ForInStep.yield (r ++ [g a i]))) xs gs
    fun a _ b => Com.bind (com_nameId _) fun i => Com.pure _ rfl
  rwa [List.map_id_fun] at this

theorem com_trNode (n : NodePat) : Com ρ id (trNode n) (trNode (n.ren r)) := by
  unfold trNode
  rw [nodeName_ren hk]
  refine Com.bind (com_varOf hk.ok _) fun x => ?_
  exact Com.bind (com_names hk (fun l : Ident => l.name) (fun _ i => ofGoal (.var x) i) n.labels _) fun g1 =>
    Com.bind (com_names hk (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var x) (.val (cyLitValue p.value))) n.props g1)
      fun g2 => Com.pure _ rfl

omit hk in
theorem com_mapM_id {α β : Type} (k : α → TM β) (xs : List α) (h : ∀ x, Com ρ id (k x) (k x)) : Com ρ id (xs.mapM k) (xs.mapM k) := by
  have := Com.mapM (r := ρ) (id : α → α) (id : β → β) xs fun x _ => h x
  rwa [List.map_id_fun, List.map_id_fun] at this

theorem com_trRel (q : RelPat) (a b : Nat) : Com ρ id (trRel q a b) (trRel (q.ren r) a b) := by
  unfold trRel
  rw [relName_ren hk]
  refine Com.bind (com_varOf hk.ok _) fun rx => ?_
  refine Com.bind (com_mapM_id _ _ fun t => com_nameId _) fun tys => ?_
  dsimp only [id, RelPat.ren]
  split
  · exact Com.bind (com_names hk (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var rx) (.val (cyLitValue p.value))) q.props _)
      fun g2 => Com.pure _ rfl
  · refine Com.bind (Com.newDef _ _) fun j => ?_
    exact Com.bind (com_names hk (fun p : PropEntry => p.key.name) (fun p i => linkGoal i (.var rx) (.val (cyLitValue p.value))) q.props _)
      fun g2 => Com.pure _ rfl

theorem com_trPath' (p : PathPat) : Com ρ id (trPath p) (trPath (p.ren r)) := by
  unfold trPath
  rw [show (p.ren r).head = p.head.ren r from rfl, nodeName_ren hk,
    show (p.ren r).steps = p.steps.map (fun q => (q.1.ren r, q.2.ren r)) from rfl]
  refine Com.bind (f := id) (com_varOf hk.ok (nodeName p.head)) fun hx => ?_
  refine Com.bind (f := id) (com_trNode hk p.head) fun gs => ?_
  dsimp only [id]
  refine Com.bind (f := id) (Com.forIn (fun q : RelPat × NodePat => (q.1.ren r, q.2.ren r)) id p.steps _ fun q _ st => ?_)
    fun st => Com.pure _ rfl
  obtain ⟨q1, q2⟩ := q
  dsimp only [id]
  rw [nodeName_ren hk]
  refine Com.bind (f := id) (com_varOf hk.ok _) fun nx => ?_
  refine Com.bind (f := id) (com_trRel hk q1 _ _) fun rr => ?_
  exact Com.bind (f := id) (com_trNode hk q2) fun ng => Com.pure _ rfl

/-! ## Filters -/

/-- The key belongs to a variable. -/
def IsVar (v : String) : Prop := ∃ u, v = varKey u

omit hk in
theorem operandAccess_var (o : Operand) : ∀ p ∈ operandAccess o, IsVar p.1 := by
  cases o with
  | prop v k => intro p h; simp only [operandAccess, List.mem_singleton] at h; subst h; exact ⟨_, rfl⟩
  | _ => simp [operandAccess]

omit hk in
theorem exprAccesses_var : ∀ e : Expr, ∀ p ∈ exprAccesses e, IsVar p.1
  | .or a b, p, h | .and a b, p, h => by
    simp only [exprAccesses, List.mem_append] at h
    exact h.elim (exprAccesses_var a p) (exprAccesses_var b p)
  | .not e, p, h => exprAccesses_var e p (by simpa [exprAccesses] using h)
  | .cmp _ a b _, p, h => by
    simp only [exprAccesses, List.mem_append] at h
    exact h.elim (operandAccess_var a p) (operandAccess_var b p)
  | .isNull _ a _, p, h => operandAccess_var a p (by simpa [exprAccesses] using h)
  | .bool .., p, h => by simp [exprAccesses] at h
  | .path _, p, h => by simp [exprAccesses] at h

/-- An access with its variable renamed. -/
def accRen (ρ : String → String) (p : String × String) : String × String := (ρ p.1, p.2)

theorem operandAccess_ren (o : Operand) : operandAccess (o.ren r) = (operandAccess o).map (accRen ρ) := by
  cases o <;> simp [operandAccess, Operand.ren, Ident.ren, accRen, hk.var]

theorem exprAccesses_ren : ∀ e : Expr, exprAccesses (e.ren r) = (exprAccesses e).map (accRen ρ)
  | .or a b | .and a b => by simp only [exprAccesses, Expr.ren, exprAccesses_ren a, exprAccesses_ren b, List.map_append]
  | .not e => by simp only [exprAccesses, Expr.ren, exprAccesses_ren e]
  | .cmp _ a b _ => by simp only [exprAccesses, Expr.ren, operandAccess_ren hk, List.map_append]
  | .isNull _ a _ => by simp only [exprAccesses, Expr.ren, operandAccess_ren hk]
  | .bool .. => rfl
  | .path _ => rfl

theorem com_trOperand (o : Operand) : Com ρ id (trOperand o) (trOperand (o.ren r)) := by
  cases o with
  | var v =>
    unfold trOperand Operand.ren Ident.ren
    dsimp only
    rw [← hk.var]
    exact Com.bind (com_varOf hk.ok _) fun x => Com.pure _ rfl
  | prop v k =>
    unfold trOperand Operand.ren Ident.ren
    dsimp only
    rw [← hk.prop]
    exact Com.bind (com_varOf hk.ok _) fun x => Com.pure _ rfl
  | lit l sp => exact Com.pure _ rfl

theorem com_access (fe : FEnv) (pre acc : List Goal) (v k : String) (hv : IsVar v) :
    Com ρ (resRen ρ) (access fe pre acc v k) (access (fe.ren ρ) pre acc (ρ v) k) := by
  have hp : propKey (ρ v) k = ρ (propKey v k) := by obtain ⟨u, rfl⟩ := hv; rw [hk.prop, hk.var]
  unfold access
  dsimp only
  rw [hp, has_ren hk.ok.inj, has_ren hk.ok.inj]
  refine Com.ite Iff.rfl (Com.pure _ rfl) ?_
  refine Com.bind (com_varOf hk.ok v) fun xv => Com.bind (com_varOf hk.ok _) fun xk => Com.bind (com_nameId k) fun kid => ?_
  have e1 : guards (fe.ren ρ) [ρ v] = guards fe [v] := guards_ren hk.ok.inj fe [v]
  have e2 : List.lookup (ρ v) (fe.ren ρ) = List.lookup v fe := lookup_ren hk.ok.inj v fe
  refine Com.bind (com_envArgsOf hk.ok fe [v]) fun sArgs => Com.bind (Com.newDef _ _) fun left => ?_
  rw [e1, e2]
  have e3 : (List.lookup v fe).toList.map (fun x => (ρ v, x)) ++ [(ρ (propKey v k), tt)] =
      FEnv.ren ρ ((List.lookup v fe).toList.map (fun x => (v, x)) ++ [(propKey v k, tt)]) := by
    cases List.lookup v fe <;> rfl
  rw [e3]
  exact com_optionalCore hk.ok fe acc sArgs left [propKey v k] _ _

omit hk in
theorem eraseDups_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ (n : Nat) (l : List α), l.length ≤ n → (l.map f).eraseDups = l.eraseDups.map f
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map]
    have e : (fun b => !b == f a) ∘ f = fun b => !b == a := by
      funext v
      by_cases e : v = a
      · subst e; simp
      · have : f v ≠ f a := fun h => e (hf _ _ h)
        show (!(f v == f a)) = !(v == a)
        rw [beq_false_of_ne this, beq_false_of_ne e]
    rw [e, eraseDups_map hf n _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using h))]

theorem com_accessAll (fe : FEnv) (pre acc : List Goal) (as : List (String × String)) (ha : ∀ p ∈ as, IsVar p.1) :
    Com ρ (resRen ρ) (accessAll fe pre acc as) (accessAll (fe.ren ρ) pre acc (as.map (accRen ρ))) := by
  unfold accessAll
  rw [eraseDups_map (f := accRen ρ) (fun a b h => by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    simp only [accRen, Prod.mk.injEq] at h ⊢; exact ⟨hk.ok.inj _ _ h.1, h.2⟩) _ _ (Nat.le_refl _)]
  refine Com.bind (f := resRen ρ) (Com.forIn (accRen ρ) (resRen ρ) as.eraseDups (acc, fe) fun p hp st => ?_) fun st => Com.pure _ rfl
  exact Com.bind (com_access hk st.2 pre st.1 p.1 p.2 (ha p (List.mem_eraseDups.mp hp))) fun q => Com.pure _ rfl

theorem com_trExpr (fe : FEnv) : ∀ e : Expr, Com ρ id (trExpr fe e) (trExpr (fe.ren ρ) (e.ren r))
  | .or a b => by
    simp only [trExpr, Expr.ren]; exact Com.bind (com_trExpr fe a) fun x => Com.bind (com_trExpr fe b) fun y => Com.pure _ rfl
  | .and a b => by
    simp only [trExpr, Expr.ren]; exact Com.bind (com_trExpr fe a) fun x => Com.bind (com_trExpr fe b) fun y => Com.pure _ rfl
  | .not e => by simp only [trExpr, Expr.ren]; exact Com.bind (com_trExpr fe e) fun x => Com.pure _ rfl
  | .bool b _ => by simp only [trExpr, Expr.ren]; exact Com.pure _ rfl
  | .cmp op a b _ => by
    simp only [trExpr, Expr.ren]
    exact Com.bind (com_trOperand hk a) fun x => Com.bind (com_trOperand hk b) fun y => Com.pure _ rfl
  | .isNull neg a _ => by
    simp only [trExpr, Expr.ren]
    refine Com.bind (com_trOperand hk a) fun x => ?_
    cases x <;> exact Com.pure _ rfl
  | .path p => by
    simp only [trExpr, Expr.ren]
    have e : ((pathNames' (p.ren r)).filter (fe.ren ρ).has).eraseDups = (((pathNames' p).filter fe.has).eraseDups).map ρ := by
      rw [pathNames_ren hk, filter_ren hk.ok.inj _ _ (fun v => has_ren hk.ok.inj fe v), eraseDups_ren hk.ok.inj _ _ (Nat.le_refl _)]
    rw [e]
    refine Com.bind (com_valArgs hk.ok _) fun sArgs => Com.bind (com_trPath' hk p) fun q => Com.bind (Com.newDef _ _) fun j => ?_
    exact Com.bind (f := id) (fun _ _ => rfl) fun a => Com.pure _ rfl

theorem com_applyCond (fe : FEnv) (pre acc : List Goal) (e : Expr) :
    Com ρ (resRen ρ) (applyCond fe pre acc e) (applyCond (fe.ren ρ) pre acc (e.ren r)) := by
  unfold applyCond
  rw [exprAccesses_ren hk]
  refine Com.bind (com_accessAll hk fe pre acc _ (exprAccesses_var e)) fun q => ?_
  exact Com.bind (com_trExpr hk q.2 e) fun φ => Com.bind (com_finishFilter hk.ok pre q.1 q.2 (some φ)) fun gs => Com.pure _ rfl

/-! ## Clauses -/

omit hk in
theorem operandVar_ren (o : Operand) : operandVar (o.ren r) = (operandVar o).map (Ident.ren r) := by cases o <;> rfl

omit hk in
theorem exprVars_ren : ∀ e : Expr, exprVars (e.ren r) = (exprVars e).map (Ident.ren r)
  | .or a b | .and a b => by simp only [exprVars, Expr.ren, exprVars_ren a, exprVars_ren b, List.map_append]
  | .not e => by simp only [exprVars, Expr.ren, exprVars_ren e]
  | .cmp _ a b _ => by simp only [exprVars, Expr.ren, operandVar_ren, List.map_append]
  | .isNull _ a _ => by simp only [exprVars, Expr.ren, operandVar_ren]
  | .bool .. => rfl
  | .path _ => rfl

omit hk in
theorem exprPaths_ren : ∀ e : Expr, exprPaths (e.ren r) = (exprPaths e).map (PathPat.ren r)
  | .or a b | .and a b => by simp only [exprPaths, Expr.ren, exprPaths_ren a, exprPaths_ren b, List.map_append]
  | .not e => by simp only [exprPaths, Expr.ren, exprPaths_ren e]
  | .cmp .. => rfl
  | .isNull .. => rfl
  | .bool .. => rfl
  | .path _ => rfl

theorem clauseVars_ren (m : MatchClause) : clauseVars (m.ren r) = (clauseVars m).map ρ := by
  unfold clauseVars MatchClause.ren
  rw [patsNames_ren hk, List.map_append]
  congr 1
  cases m.cond with
  | none => rfl
  | some e =>
    simp only [Option.map_some, exprVars_ren, exprPaths_ren, patsNames_ren hk, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _; exact (hk.var i.name).symm

theorem com_trMatchPlain (fe : FEnv) (pre acc : List Goal) (m : MatchClause) :
    Com ρ (resRen ρ) (trMatchPlain fe pre acc m) (trMatchPlain (fe.ren ρ) pre acc (m.ren r)) := by
  unfold trMatchPlain
  refine Com.bind (f := id) (Com.forIn (PathPat.ren r) id m.pats _ fun p _ st => ?_) fun st => ?_
  · exact Com.bind (com_trPath' hk p) fun q => Com.pure _ rfl
  · have e : (m.ren r).pats.flatMap pathNames' = (m.pats.flatMap pathNames').map ρ := patsNames_ren hk m.pats
    dsimp only [id]
    rw [e, guards_ren hk.ok.inj, addCertain_ren hk.ok.inj]
    have c : (m.ren r).cond = m.cond.map (Expr.ren r) := rfl
    rw [c]
    cases m.cond with
    | none => exact Com.pure _ rfl
    | some e => exact com_applyCond hk _ pre _ e

theorem com_trClause (fe : FEnv) (acc : List Goal) (m : MatchClause) :
    Com ρ (resRen ρ) (trClause fe acc m) (trClause (fe.ren ρ) acc (m.ren r)) := by
  unfold trClause
  refine Com.ite (by rfl) (com_trMatchPlain hk fe [] acc m) ?_
  dsimp only
  have e1 : ((fe.ren ρ).map (·.1)).filter (clauseVars (m.ren r)).contains = ((fe.map (·.1)).filter (clauseVars m).contains).map ρ := by
    rw [clauseVars_ren hk, keys_ren, filter_ren hk.ok.inj _ _ (fun v => contains_ren hk.ok.inj _ v)]
  have e2 : ((m.ren r).pats.flatMap pathNames').eraseDups.filter (fun v => !(fe.ren ρ).has v) =
      ((m.pats.flatMap pathNames').eraseDups.filter fun v => !fe.has v).map ρ := by
    have : (m.ren r).pats.flatMap pathNames' = (m.pats.flatMap pathNames').map ρ := patsNames_ren hk m.pats
    rw [this, eraseDups_ren hk.ok.inj _ _ (Nat.le_refl _), filter_ren hk.ok.inj _ _ (fun v => by rw [has_ren hk.ok.inj])]
  rw [e1, e2]
  generalize (fe.map (·.1)).filter (clauseVars m).contains = s
  refine Com.bind (com_envArgsOf hk.ok fe s) fun sArgs => Com.bind (Com.newDef _ _) fun left => ?_
  have e3 : (s.map ρ).filterMap (fun v => (List.lookup v (fe.ren ρ)).map (v, ·)) = FEnv.ren ρ (fe.pick s) := pick_ren hk.ok.inj fe s
  rw [e3]
  exact Com.bind (com_trMatchPlain hk (fe.pick s) _ [] m) fun q => com_optionalCore hk.ok fe acc sArgs left _ (callDef left sArgs :: q.1) q.2

theorem com_trBody (s : Single) : Com ρ (resRen ρ) (trBody s) (trBody (s.ren r)) := by
  unfold trBody
  refine Com.bind (f := resRen ρ) (Com.forIn (MatchClause.ren r) (resRen ρ) s.clauses ([], []) fun m _ st => ?_) fun st => ?_
  · exact Com.bind (com_trClause hk st.2 st.1 m) fun q => Com.pure _ rfl
  · have e : ((s.ren r).items.flatMap (operandAccess ·.e)) ++ (s.ren r).order.flatMap (operandAccess ·.e) =
        ((s.items.flatMap (operandAccess ·.e)) ++ s.order.flatMap (operandAccess ·.e)).map (accRen ρ) := by
      simp only [Single.ren, Item.ren, List.flatMap_map, operandAccess_ren hk, List.map_append, List.map_flatMap]
    rw [e]
    refine com_accessAll hk st.2 [] st.1 _ fun p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hp; exact operandAccess_var _ _ h
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hp; exact operandAccess_var _ _ h

theorem com_entryArgs (fe : FEnv) (keys : List String) : Com ρ id (entryArgs fe keys) (entryArgs (fe.ren ρ) (keys.map ρ)) := by
  unfold entryArgs
  refine Com.bind (f := id) (Com.forIn ρ id keys _ fun k _ st => ?_) fun st => Com.pure _ rfl
  refine Com.bind (com_varOf hk.ok k) fun x => ?_
  have e : List.lookup (ρ k) (fe.ren ρ) = List.lookup k fe := lookup_ren hk.ok.inj k fe
  dsimp only [id]
  rw [e]
  cases List.lookup k fe <;> exact Com.pure _ rfl

/-! ## Columns and modifiers -/

/-- The renamed column of a column. -/
structure ColRel (r ρ : String → String) (c c' : Col) : Prop where
  aliased : c'.aliased = c.aliased
  key : c'.key = ρ c.key
  name : c.aliased = true → c'.name = r c.name

omit hk in
theorem beq_map {f : String → String} (hf : ∀ a b, f a = f b → a = b) (a b : String) : (f a == f b) = (a == b) := by
  by_cases e : a = b
  · subst e; simp
  · rw [beq_false_of_ne e, beq_false_of_ne fun h => e (hf _ _ h)]

omit hk in
theorem findIdx_map {ι : Type} (F G : ι → Col) (p q : Col → Bool) : ∀ l : List ι, (∀ i ∈ l, q (G i) = p (F i)) →
    (l.map G).findIdx? q = (l.map F).findIdx? p
  | [], _ => rfl
  | i :: l, h => by
    simp only [List.map_cons, List.findIdx?_cons, h i (by simp), findIdx_map F G p q l fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem modifiers_ren (hr : ∀ a b, r a = r b → a = b) {ι : Type} (s : Single) (F G : ι → Col) (l : List ι)
    (h : ∀ i ∈ l, ColRel r ρ (F i) (G i)) : modifiers (s.ren r) (l.map G) = modifiers s (l.map F) := by
  unfold modifiers Single.ren
  simp only [List.filterMap_map]
  congr 1
  apply congrArg (fun f => List.filterMap f s.order)
  funext k
  simp only [Function.comp]
  obtain ⟨e, d, sp⟩ := k
  cases e with
  | lit _ _ => rfl
  | var v =>
    simp only [Operand.ren]
    rw [findIdx_map F G (fun c => if c.aliased then c.name == v.name else c.key == varKey v.name) _ l fun i hi => ?_]
    have c := h i hi
    rw [c.aliased]
    cases ha : (F i).aliased with
    | true => simp only [ite_true, c.name ha]; exact beq_map hr _ _
    | false => simp only [Bool.false_eq_true, ite_false, c.key, Ident.ren, ← hk.var]; exact beq_map hk.ok.inj _ _
  | prop v key =>
    simp only [Operand.ren]
    rw [findIdx_map F G (fun c => c.key == propKey (varKey v.name) key.name && !c.aliased) _ l fun i hi => ?_]
    have c := h i hi
    rw [c.aliased, c.key]
    simp only [Ident.ren, ← hk.prop]
    rw [beq_map hk.ok.inj]

theorem itemCol_ren (i : Item) : ColRel r ρ (itemCol i) (itemCol (i.ren r)) := by
  obtain ⟨e, a⟩ := i
  cases e with
  | var v => cases a with
    | none => exact ⟨rfl, (hk.var v.name).symm, fun h => by cases h⟩
    | some a => exact ⟨rfl, (hk.var v.name).symm, fun _ => rfl⟩
  | prop v k => cases a with
    | none => exact ⟨rfl, (hk.prop v.name k.name).symm, fun h => by cases h⟩
    | some a => exact ⟨rfl, (hk.prop v.name k.name).symm, fun _ => rfl⟩
  | lit l sp => exact ⟨rfl, hk.lit.symm, fun h => by cases h⟩

/-- The columns of the renamed part, and what is read off them. -/
theorem colsOf_ren (hr : ∀ a b, r a = r b → a = b) (s : Single) (fe : FEnv) :
    (colsOf (s.ren r) (fe.ren ρ)).map (·.key) = ((colsOf s fe).map (·.key)).map ρ ∧
      modifiers (s.ren r) (colsOf (s.ren r) (fe.ren ρ)) = modifiers s (colsOf s fe) := by
  unfold colsOf
  have hs : (s.ren r).star = s.star := rfl
  rw [hs]
  cases s.star with
  | true =>
    simp only [ite_true]
    have e : ((fe.ren ρ).map (·.1)).filter (fun v => !isBlank v && !isPropKey v) =
        ((fe.map (·.1)).filter fun v => !isBlank v && !isPropKey v).map ρ := by
      rw [keys_ren, filter_ren hk.ok.inj _ _ (fun v => by rw [hk.ok.blank, hk.isProp])]
    rw [e]
    refine ⟨by simp [Function.comp_def], ?_⟩
    rw [List.map_map]
    exact modifiers_ren hk hr s (fun v => { name := keyName v, key := v, aliased := false })
      (fun v => { name := keyName (ρ v), key := ρ v, aliased := false }) _ fun v _ => ⟨rfl, rfl, fun h => by cases h⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have e : (s.ren r).items.map itemCol = s.items.map fun i => itemCol (i.ren r) := by simp [Single.ren, Function.comp_def]
    rw [e]
    refine ⟨?_, modifiers_ren hk hr s itemCol _ s.items fun i _ => itemCol_ren hk i⟩
    rw [List.map_map, List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => (itemCol_ren hk i).key

/-! ## The query -/

/-- What a part of a query and its renaming agree on. -/
structure PartRel (r : String → String) (p : Single) (a b : List QTerm × List Goal × List Col × List Nat) : Prop where
  args : b.1 = a.1
  goals : b.2.1 = a.2.1
  vars : b.2.2.2 = a.2.2.2
  cols : b.2.2.1.length = a.2.2.1.length
  mods : modifiers (p.ren r) b.2.2.1 = modifiers p a.2.2.1

theorem run_trSingle (hr : ∀ a b, r a = r b → a = b) (p : Single) (env : Env) (s : TS) :
    PartRel r p (((trSingle p).run env).run s).1 (((trSingle (p.ren r)).run env).run (s.ren ρ)).1 ∧
      (((trSingle (p.ren r)).run env).run (s.ren ρ)).2 = (((trSingle p).run env).run s).2.ren ρ := by
  unfold trSingle
  simp only [run_bind, run_pure]
  have h1 := com_trBody hk p env s
  rw [h1]
  generalize ((trBody p).run env).run s = q at *
  obtain ⟨⟨acc, fe⟩, s1⟩ := q
  obtain ⟨c1, c2⟩ := colsOf_ren hk hr p fe
  have h2 := com_entryArgs hk fe ((colsOf p fe).map (·.key)) env s1
  simp only [resRen]
  rw [c1, h2]
  refine ⟨⟨rfl, rfl, rfl, ?_, c2⟩, rfl⟩
  have := congrArg List.length c1
  simpa using this

theorem run_parts (hr : ∀ a b, r a = r b → a = b) (env : Env) : ∀ (ps : List Single) (s : TS),
    let a := ((ps.mapM trSingle).run env).run s
    let b := (((ps.map (Single.ren r)).mapM trSingle).run env).run (s.ren ρ)
    b.1.map (fun q => (q.1, q.2.1)) = a.1.map (fun q => (q.1, q.2.1)) ∧
      (firstPart (ps.map (Single.ren r)) b.1).1.map (·.2) = (firstPart ps a.1).1.map (·.2) ∧
      (firstPart (ps.map (Single.ren r)) b.1).2 = (firstPart ps a.1).2 ∧ b.2 = a.2.ren ρ
  | [], s => by simp only [List.map_nil, List.mapM_nil, run_pure]; exact ⟨by trivial, by trivial, by trivial, by trivial⟩
  | p :: ps, s => by
    simp only [List.map_cons, List.mapM_cons, run_bind, run_pure]
    obtain ⟨h, h'⟩ := run_trSingle hk hr p env s
    rw [h']
    generalize ((trSingle p).run env).run s = x at *
    generalize ((trSingle (p.ren r)).run env).run (s.ren ρ) = y at *
    obtain ⟨g1, _, _, g4⟩ := run_parts hr env ps x.2
    refine ⟨?_, ?_, ?_, g4⟩
    · simp only [List.map_cons, g1, h.args, h.goals]
    · simp only [firstPart, h.vars]
      have l := h.cols
      generalize x.1.2.2.2 = xs
      have key : ∀ (as bs : List String) (xs : List Nat), as.length = bs.length → (as.zip xs).map (·.2) = (bs.zip xs).map (·.2) := by
        intro as
        induction as with
        | nil => intro bs xs h; cases bs with
          | nil => rfl
          | cons _ _ => simp at h
        | cons a as ih =>
          intro bs xs h
          cases bs with
          | nil => simp at h
          | cons b bs =>
            cases xs with
            | nil => rfl
            | cons x xs => simp only [List.zip_cons_cons, List.map_cons, ih bs xs (by simpa using h)]
      exact key _ _ _ (by simpa using l)
    · exact h.mods
end

/-- A Compiled query without the names of its columns. -/
def noNames (c : Compiled) : Compiled :=
  { c with shape := { c.shape with columns := c.shape.columns.map fun p => ("", p.2) } }

/-- The last step of `translate`: name the definitions and make the Compiled query. -/
def finish (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (cls : List (List QTerm × List Goal))
    (shape : List (Name × Nat)) (mods : Modifiers) (s : TS) : Except FrontendError Compiled :=
  let n := nameDefs H h s.display (s.defs.push ⟨cls, (cls.head?.map (·.1.length)).getD 0⟩)
  if n.1.length > env.limits.clauses then
    .error { lang := .cypher, kind := .limit, limit := some ("program-clauses", env.limits.clauses),
             span := default }
  else .ok { program := ⟨n.1⟩, entry := n.2.1.back?.getD 0, shape := ⟨shape, .cypher⟩, modifiers := mods, locals := n.2.2 }

theorem translate_eq (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (q : Query) :
    translate H h env q =
      let ps := q.first :: q.rest.map (·.2)
      let a := ((ps.mapM trSingle).run env).run {}
      finish H h env (a.1.map fun r => (r.1, r.2.1)) (firstPart ps a.1).1 (firstPart ps a.1).2 a.2 := rfl

theorem finish_noNames (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (cls : List (List QTerm × List Goal))
    (shape shape' : List (Name × Nat)) (mods : Modifiers) (s : TS) (ρ : String → String) (hs : shape'.map (·.2) = shape.map (·.2)) :
    (finish H h env cls shape' mods (s.ren ρ)).map noNames = (finish H h env cls shape mods s).map noNames := by
  have e : ∀ l : List (Name × Nat), l.map (fun p => (("" : Name), p.2)) = (l.map (·.2)).map fun x => ("", x) := fun l => by
    rw [List.map_map]; rfl
  unfold finish
  show Except.map _ (if (nameDefs H h s.display (s.defs.push _)).1.length > _ then _ else _) =
    Except.map _ (if (nameDefs H h s.display (s.defs.push _)).1.length > _ then _ else _)
  split
  · rfl
  · simp only [Except.map, noNames, e, hs]; rfl

-- @tg: verifies:: [[openspec:frontends#Variable names do not change identity]] {level: proof}
/-- Renaming the variables and aliases of a query by an injective map changes at most the names
of its columns: the program, the entry, the modifiers, the locals and an error are the same. -/
theorem cypher_translate_rename {r : String → String} (hr : ∀ a b, r a = r b → a = b) (H : Bytes → Bytes) (h : Id)
    (env : Sparql.Env) (q : Query) : (translate H h env (q.ren r)).map noNames = (translate H h env q).map noNames := by
  have hk := keyMap_exists hr
  have e : (q.ren r).first :: (q.ren r).rest.map (·.2) = (q.first :: q.rest.map (·.2)).map (Single.ren r) := by
    simp [Query.ren, Function.comp_def]
  obtain ⟨k1, k2, k3, k4⟩ := run_parts hk hr env (q.first :: q.rest.map (·.2)) {}
  rw [translate_eq, translate_eq]
  dsimp only
  rw [e]
  have s0 : TS.ren (keyMap r) {} = {} := rfl
  rw [s0] at k1 k2 k3 k4
  rw [k1, k3, k4]
  exact finish_noNames H h env _ _ _ _ _ _ k2

end Metastrudel.Frontend.Cypher
