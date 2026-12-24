import Metastrudel.Frontend.Cypher.SemOrder
import Metastrudel.Frontend.Cypher.GuardTests
import Metastrudel.Frontend.DiffTests

/-!
# The Cypher `cypher_translate_sound` says something

Task 4.2 (add-query-frontends-proofs). A computable test implies the theorem's hypotheses on names
and scope (`singleNm_of`), and the queries of the accepted corpus pass it.
-/
namespace Metastrudel.Frontend.Cypher.SemTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Cypher
  Metastrudel.Frontend.Cypher.TranslateTests Metastrudel.Frontend.Cypher.CheckTests

def okB {ε α : Type} : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

theorem okB_iff {ε α : Type} {x : Except ε α} : okB x = true ↔ ∃ a, x = .ok a := by cases x <;> simp [okB]

def resB (env : Sparql.Env) (s : String) : Bool := okB (resolveIri env.nt s)
def propsB (env : Sparql.Env) (ps : List PropEntry) : Bool := ps.all fun p => resB env p.key.name && okB (cypherLiteral p.value)
def nodeB (env : Sparql.Env) (labels : List Id) (n : NodePat) : Bool :=
  (n.labels.all fun l => resB env l.name && labels.contains (idN env l.name)) && propsB env n.props
def relB (env : Sparql.Env) (r : RelPat) : Bool := (r.types.all fun t => resB env t.name) && propsB env r.props
def pathB (env : Sparql.Env) (labels : List Id) (p : PathPat) : Bool :=
  nodeB env labels p.head && p.steps.all fun q => relB env q.1 && nodeB env labels q.2
def operB : Operand → Bool
  | .lit l _ => okB (cypherLiteral l)
  | _ => true
def exprB (env : Sparql.Env) (labels : List Id) : Expr → Bool
  | .or a b | .and a b => exprB env labels a && exprB env labels b
  | .not e => exprB env labels e
  | .bool _ _ => true
  | .cmp _ a b _ => operB a && operB b
  | .isNull _ a _ => operB a
  | .path p => pathB env labels p
def scopeB : List String → List MatchClause → Bool
  | _, [] => true
  | seen, m :: ms => (((m.cond.map exprAccesses).getD []).all fun a => (seen ++ patNames m.pats).contains a.1) && scopeB (seen ++ patNames m.pats) ms
def isLit : Operand → Bool
  | .lit .. => true
  | _ => false

/-- The test of `SingleNm`. -/
def singleB (env : Sparql.Env) (labels : List Id) (s : Single) : Bool :=
  (s.clauses.all fun m => (m.pats.all (pathB env labels)) && ((m.cond.map (exprB env labels)).getD true)) &&
  ((condAccesses s.clauses ++ retAccesses s).all fun a => resB env a.2) && scopeB [] s.clauses &&
  ((retAccesses s).all fun a => (msNames s.clauses).contains a.1) && (s.star || s.items.all fun i => !isLit i.e)

variable {env : Sparql.Env} {labels : List Id}

theorem props_of {ps : List PropEntry} (h : propsB env ps = true) : PropsOk env ps := fun p hp => by
  have := List.all_eq_true.mp h p hp
  rw [Bool.and_eq_true] at this
  exact ⟨okB_iff.mp this.1, okB_iff.mp this.2⟩

theorem node_of {n : NodePat} (h : nodeB env labels n = true) : NodeNm env labels n := by
  unfold nodeB at h; rw [Bool.and_eq_true] at h
  refine ⟨fun l hl => ?_, props_of h.2⟩
  have := List.all_eq_true.mp h.1 l hl
  rw [Bool.and_eq_true] at this
  exact ⟨okB_iff.mp this.1, by simpa using this.2⟩

theorem path_of {p : PathPat} (h : pathB env labels p = true) : PathNm env labels p := by
  unfold pathB at h; rw [Bool.and_eq_true] at h
  refine ⟨node_of h.1, fun q hq => ?_⟩
  have := List.all_eq_true.mp h.2 q hq
  unfold relB at this
  simp only [Bool.and_eq_true] at this
  exact ⟨⟨fun t ht => okB_iff.mp (List.all_eq_true.mp this.1.1 t ht), props_of this.1.2⟩, node_of this.2⟩

theorem oper_of : ∀ {o : Operand}, operB o = true → OperNm o
  | .lit _ _, h => okB_iff.mp h
  | .var _, _ | .prop _ _, _ => trivial

theorem expr_of (e : Expr) : exprB env labels e = true → ExprNm env labels e := by
  induction e with
  | or _ _ i j | and _ _ i j => intro h; simp only [exprB, Bool.and_eq_true] at h; exact ⟨i h.1, j h.2⟩
  | not _ i => intro h; exact i h
  | bool => intro _; trivial
  | cmp => intro h; simp only [exprB, Bool.and_eq_true] at h; exact ⟨oper_of h.1, oper_of h.2⟩
  | isNull => intro h; exact oper_of h
  | path => intro h; exact path_of h

theorem scope_of : ∀ (ms : List MatchClause) (seen : List String), scopeB seen ms = true →
    ∀ l m r, ms = l ++ m :: r → ∀ e, m.cond = some e → ∀ a ∈ exprAccesses e, a.1 ∈ seen ++ msNames (l ++ [m])
  | [], _, _, l, m, r, h, _, _, _, _ => by simp at h
  | m0 :: ms, seen, h, l, m, r, hm, e, he, a, ha => by
    simp only [scopeB, Bool.and_eq_true] at h
    cases l with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (show m0 :: ms = m :: r from hm)
      rw [he] at h
      have := List.all_eq_true.mp h.1 a ha
      simpa [msNames] using this
    | cons x l =>
      obtain ⟨rfl, hm'⟩ := List.cons.inj (show m0 :: ms = x :: (l ++ m :: r) from hm)
      have := scope_of ms _ h.2 l m r hm' e he a ha
      simpa [msNames] using this

/-- The test implies the hypothesis of the theorem. -/
theorem singleNm_of {s : Single} (h : singleB env labels s = true) : SingleNm env labels s := by
  unfold singleB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have cl := fun m hm => (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h1 m hm)
  refine ⟨fun m hm p hp => path_of (List.all_eq_true.mp (cl m hm).1 p hp), fun m hm e he => ?_, fun a ha => okB_iff.mp (List.all_eq_true.mp h2 a ha),
    fun l m r e x hx a ha => by simpa using scope_of _ _ h3 l m r e x hx a ha, fun a ha => by simpa using List.all_eq_true.mp h4 a ha, fun hs i hi l sp e => ?_⟩
  · have := (cl m hm).2; rw [he] at this; exact expr_of e this
  · rw [hs, Bool.false_or] at h5
    have := List.all_eq_true.mp h5 i hi
    rw [e] at this; cases this

/-- The ids of the labels a query names. -/
def labelsOf (env : Sparql.Env) (q : Cypher.Query) : List Id :=
  let ps := (parts q).flatMap fun s => s.clauses.flatMap fun m => m.pats ++ preds m
  ps.flatMap fun p => (p.head :: p.steps.map (·.2)).flatMap fun n => n.labels.map fun l => idN env l.name

def nmHolds (src : String) : Option Bool :=
  let env := corpusEnv src
  (Cypher.check env src).toOption.map fun (q : Cypher.Query) => (parts q).all (singleB env (labelsOf env q))

#guard queries.all fun s => (nmHolds s).getD true
#guard (lines acceptedCorpus).all fun s => nmHolds s == some true

/-- The test of `SingleValued`. -/
def valuedB (c : Ref.Ctx) (k : String) : Bool :=
  match Ref.nameOf c k with
  | some kid => c.pg.props.all fun p => c.pg.props.all fun p' => !(p.1 == p'.1 && Ref.readsAs c kid p.2.1 && Ref.readsAs c kid p'.2.1) || p.2.2 == p'.2.2
  | none => true

-- Every hypothesis holds of the queries the difference test runs, over its view.
#guard DiffTests.cypherQueries.all fun s => match Cypher.check DiffTests.env s with
  | .ok q => (parts q).all fun p => decide (PartOk p) && singleB DiffTests.env (labelsOf DiffTests.env q) p &&
      (condAccesses p.clauses ++ retAccesses p).all fun a => valuedB (refCtx DiffTests.env DiffTests.view .all (labelsOf DiffTests.env q)) a.2
  | .error _ => false

end Metastrudel.Frontend.Cypher.SemTests
