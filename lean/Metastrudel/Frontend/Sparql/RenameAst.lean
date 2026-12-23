import Metastrudel.Frontend.Sparql.Translate

/-!
# Renaming the variables of a SPARQL query

`add-query-frontends-proofs` 1.3. `Query.ren r` renames every variable of a query. The
functions the translator reads a group with (`groupVars`, `inScope`, the environment lookups)
commute with an injective renaming; `RenameRun.lean` uses this to compare two translations.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend (Pat)

/-! ## The renaming -/

def Node.ren (r : String → String) : Node → Node
  | .var v sp => .var (r v) sp
  | n => n

def Verb.ren (r : String → String) : Verb → Verb
  | .var v sp => .var (r v) sp
  | p => p

mutual
def Expr.ren (r : String → String) : Expr → Expr
  | .or a b => .or (Expr.ren r a) (Expr.ren r b)
  | .and a b => .and (Expr.ren r a) (Expr.ren r b)
  | .not e => .not (Expr.ren r e)
  | .cmp op a b sp => .cmp op (a.ren r) (b.ren r) sp
  | .bound v sp => .bound (r v) sp
  | .exists neg g sp => .exists neg (renG r g) sp
def Elt.ren (r : String → String) : Elt → Elt
  | .triple s p o => .triple (s.ren r) (p.ren r) (o.ren r)
  | .union gs => .union (renGs r gs)
  | .optional g sp => .optional (renG r g) sp
  | .minus g sp => .minus (renG r g) sp
  | .graph n g sp => .graph (n.ren r) (renG r g) sp
  | .filter e => .filter (Expr.ren r e)
def renG (r : String → String) : List Elt → List Elt
  | [] => []
  | e :: es => Elt.ren r e :: renG r es
def renGs (r : String → String) : List (List Elt) → List (List Elt)
  | [] => []
  | g :: gs => renG r g :: renGs r gs
end

theorem renG_map (r : String → String) : ∀ g, renG r g = g.map (Elt.ren r)
  | [] => rfl
  | e :: es => by simp [renG, renG_map r es]

theorem renGs_map (r : String → String) : ∀ gs, renGs r gs = gs.map (renG r)
  | [] => rfl
  | g :: gs => by simp [renGs, renGs_map r gs]

def Query.ren (r : String → String) (q : Query) : Query :=
  { q with
    form := match q.form with
      | .select d (some vs) => .select d (some (vs.map fun p => (r p.1, p.2)))
      | f => f
    where_ := renG r q.where_
    order := q.order.map fun k => { k with var := r k.var } }

def FEnv.ren (r : String → String) (fe : FEnv) : FEnv := fe.map fun p => (r p.1, p.2)

/-! ## Lists under an injective map -/

section
variable {r : String → String} (hr : ∀ a b, r a = r b → a = b)
include hr

theorem contains_ren (l : List String) (v : String) : (l.map r).contains (r v) = l.contains v := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨a, h, e⟩ => hr _ _ e ▸ h, fun h => ⟨v, h, rfl⟩⟩

theorem filter_ren (p q : String → Bool) (h : ∀ v, p (r v) = q v) (l : List String) :
    (l.map r).filter p = (l.filter q).map r := by
  rw [List.filter_map]; congr 2; funext v; exact h v

theorem eraseDups_ren : ∀ (n : Nat) (l : List String), l.length ≤ n → (l.map r).eraseDups = l.eraseDups.map r
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons]
    rw [filter_ren hr _ (fun b => !b == a) (fun v => by
      by_cases e : v = a
      · subst e; simp
      · have : r v ≠ r a := fun h => e (hr _ _ h)
        show (!(r v == r a)) = !(v == a)
        rw [beq_false_of_ne this, beq_false_of_ne e])]
    rw [eraseDups_ren n _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using h))]

theorem lookup_ren {β : Type} (v : String) : ∀ l : List (String × β),
    List.lookup (r v) (l.map fun p => (r p.1, p.2)) = List.lookup v l
  | [] => rfl
  | (w, x) :: l => by
    by_cases e : v = w
    · subst e; simp [List.lookup]
    · have : r v ≠ r w := fun h => e (hr _ _ h)
      rw [List.map_cons, List.lookup_cons, List.lookup_cons, beq_false_of_ne e, beq_false_of_ne this]
      exact lookup_ren v l

/-! ## Environments -/

theorem has_ren (fe : FEnv) (v : String) : (fe.ren r).has (r v) = fe.has v := by
  unfold FEnv.has FEnv.ren
  rw [List.any_map]
  congr 1; funext p
  show (r p.1 == r v) = (p.1 == v)
  by_cases e : p.1 = v
  · simp [e]
  · rw [beq_false_of_ne e, beq_false_of_ne (fun h => e (hr _ _ h))]

theorem addCertain_ren : ∀ (vs : List String) (fe : FEnv), addCertain (fe.ren r) (vs.map r) = (addCertain fe vs).ren r
  | [], _ => rfl
  | v :: vs, fe => by
    have : (if (fe.ren r).has (r v) then fe.ren r else fe.ren r ++ [(r v, tt)]) =
        (if fe.has v then fe else fe ++ [(v, tt)]).ren r := by
      rw [has_ren hr]; split <;> simp [FEnv.ren]
    have ih := addCertain_ren vs (if fe.has v then fe else fe ++ [(v, tt)])
    simp only [addCertain, List.map_cons, List.foldl_cons] at ih ⊢
    rw [this, ih]

theorem guards_ren (fe : FEnv) (vs : List String) : guards (fe.ren r) (vs.map r) = guards fe vs := by
  unfold guards
  rw [eraseDups_ren hr _ vs (Nat.le_refl _), List.filterMap_map]
  congr 1; funext v
  simp only [Function.comp, FEnv.ren, lookup_ren hr]

theorem pick_ren (fe : FEnv) (vs : List String) : (fe.ren r).pick (vs.map r) = (fe.pick vs).ren r := by
  unfold FEnv.pick FEnv.ren
  rw [List.filterMap_map, List.map_filterMap]
  congr 1; funext v
  simp only [Function.comp, lookup_ren hr]
  cases List.lookup v fe <;> rfl
end

/-! ## What the translator reads of a group -/

def Leaf.ren (r : String → String) : Leaf → Leaf
  | .node n => .node (n.ren r)
  | .cls n => .cls (n.ren r)
  | .pathIri s sp => .pathIri s sp
  | .var v sp => .var (r v) sp

theorem leafVars_ren (r : String → String) (l : Leaf) : leafVars (l.ren r) = (leafVars l).map r := by
  cases l with
  | node n | cls n => cases n <;> rfl
  | pathIri s sp => rfl
  | var v sp => rfl

theorem pathLeaves_ren (r : String → String) : ∀ p, (pathLeaves p).map (Leaf.ren r) = pathLeaves p
  | .iri _ _ => rfl
  | .inv p => by simp only [pathLeaves, pathLeaves_ren r p]
  | .seq a b | .alt a b => by simp only [pathLeaves, List.map_append, pathLeaves_ren r a, pathLeaves_ren r b]

theorem verbLeaves_ren (r : String → String) (p : Verb) : verbLeaves (p.ren r) = (verbLeaves p).map (Leaf.ren r) := by
  cases p with
  | var v sp => rfl
  | a sp => rfl
  | path p => exact (pathLeaves_ren r p).symm

mutual
theorem needE_ren (r : String → String) : ∀ e, needE (Expr.ren r e) = needE e
  | .or a b | .and a b => by simp only [Expr.ren, needE, needE_ren r a, needE_ren r b]
  | .not e => by simp only [Expr.ren, needE, needE_ren r e]
  | .cmp _ _ _ _ | .bound _ _ => rfl
  | .exists _ g _ => by simp only [Expr.ren, needE, needG_ren r g]
theorem needElt_ren (r : String → String) : ∀ e, needElt (Elt.ren r e) = needElt e
  | .triple _ _ _ => rfl
  | .union gs => by simp only [Elt.ren, needElt, needGs_ren r gs]
  | .optional g _ | .minus g _ | .graph _ g _ => by simp only [Elt.ren, needElt, needG_ren r g]
  | .filter e => by simp only [Elt.ren, needElt, needE_ren r e]
theorem needG_ren (r : String → String) : ∀ g, needG (renG r g) = needG g
  | [] => rfl
  | e :: es => by simp only [renG, needG, needElt_ren r e, needG_ren r es]
theorem needGs_ren (r : String → String) : ∀ gs, needGs (renGs r gs) = needGs gs
  | [] => rfl
  | g :: gs => by simp only [renGs, needGs, needG_ren r g, needGs_ren r gs]
end

mutual
theorem leavesE_ren (r : String → String) : ∀ e, leavesE (Expr.ren r e) = (leavesE e).map (Leaf.ren r)
  | .or a b | .and a b => by simp only [Expr.ren, leavesE, List.map_append, leavesE_ren r a, leavesE_ren r b]
  | .not e => by simp only [Expr.ren, leavesE, leavesE_ren r e]
  | .cmp _ _ _ _ | .bound _ _ => rfl
  | .exists _ g _ => by simp only [Expr.ren, leavesE, leavesG_ren r g]
theorem leavesElt_ren (r : String → String) : ∀ e, leavesElt (Elt.ren r e) = (leavesElt e).map (Leaf.ren r)
  | .triple s p o => by
    simp only [Elt.ren, leavesElt, verbLeaves_ren]
    cases p <;> simp [Verb.ren, Leaf.ren]
  | .union gs => by simp only [Elt.ren, leavesElt, leavesGs_ren r gs]
  | .optional g _ | .minus g _ => by simp only [Elt.ren, leavesElt, leavesG_ren r g]
  | .graph n g _ => by simp only [Elt.ren, leavesElt, leavesG_ren r g, List.map_cons, Leaf.ren]
  | .filter e => by simp only [Elt.ren, leavesElt, leavesE_ren r e]
theorem leavesG_ren (r : String → String) : ∀ g, leavesG (renG r g) = (leavesG g).map (Leaf.ren r)
  | [] => rfl
  | e :: es => by simp only [renG, leavesG, List.map_append, leavesElt_ren r e, leavesG_ren r es]
theorem leavesGs_ren (r : String → String) : ∀ gs, leavesGs (renGs r gs) = (leavesGs gs).map (Leaf.ren r)
  | [] => rfl
  | g :: gs => by simp only [renGs, leavesGs, List.map_append, leavesG_ren r g, leavesGs_ren r gs]
end

theorem leafVars_flat (r : String → String) (l : List Leaf) :
    (l.map (Leaf.ren r)).flatMap leafVars = (l.flatMap leafVars).map r := by
  rw [List.flatMap_map, List.map_flatMap]; congr 1; funext x; exact leafVars_ren r x

def patRen (r : String → String) : Pat → Pat
  | .triple vs sp => .triple (vs.map r) sp
  | .empty => .empty
  | .join a b => .join (patRen r a) (patRen r b)
  | .opt a b sp => .opt (patRen r a) (patRen r b) sp
  | .union a b => .union (patRen r a) (patRen r b)
  | .graph g sp p => .graph (g.map r) sp (patRen r p)
  | .minus a b sp => .minus (patRen r a) (patRen r b) sp
  | .filter p u => .filter (patRen r p) (u.map r)
  | .exists p q sp => .exists (patRen r p) (patRen r q) sp

theorem nodeVars_ren (r : String → String) (n : Node) : nodeVars (n.ren r) = (nodeVars n).map r := by cases n <;> rfl
theorem verbVars_ren (r : String → String) (p : Verb) : verbVars (p.ren r) = (verbVars p).map r := by cases p <;> rfl
theorem nodeSpan_ren (r : String → String) (n : Node) : nodeSpan (n.ren r) = nodeSpan n := by cases n <;> rfl

theorem exprVars_ren (r : String → String) : ∀ e, exprVars (Expr.ren r e) = (exprVars e).map r
  | .or a b | .and a b => by simp only [Expr.ren, exprVars, List.map_append, exprVars_ren r a, exprVars_ren r b]
  | .not e => by simp only [Expr.ren, exprVars, exprVars_ren r e]
  | .cmp _ a b _ => by simp only [Expr.ren, exprVars, List.map_append, nodeVars_ren]
  | .bound _ _ => rfl
  | .exists _ _ _ => rfl

mutual
theorem patExists_ren (r : String → String) : ∀ (e : Expr) (acc : Pat),
    patExists (patRen r acc) (Expr.ren r e) = patRen r (patExists acc e)
  | .or a b, acc | .and a b, acc => by simp only [Expr.ren, patExists, patExists_ren r a, patExists_ren r b]
  | .not e, acc => by simp only [Expr.ren, patExists, patExists_ren r e]
  | .cmp _ _ _ _, _ | .bound _ _, _ => rfl
  | .exists _ g sp, acc => by
    have h := patSeq_ren r g .empty
    simp only [patRen] at h
    simp only [Expr.ren, patExists, patRen, h, patFilters_ren r g]
theorem patElt_ren (r : String → String) : ∀ (e : Elt) (acc : Pat),
    patElt (patRen r acc) (Elt.ren r e) = patRen r (patElt acc e)
  | .triple s p o, acc => by
    simp only [Elt.ren, patElt, patRen, nodeVars_ren, verbVars_ren, nodeSpan_ren, List.map_append]
  | .union gs, acc => by simp only [Elt.ren, patElt, patRen, patU_ren r gs]
  | .optional g sp, acc | .minus g sp, acc => by
    have h := patSeq_ren r g .empty
    simp only [patRen] at h
    simp only [Elt.ren, patElt, patRen, h, patFilters_ren r g]
  | .graph n g sp, acc => by
    have h := patSeq_ren r g .empty
    simp only [patRen] at h
    simp only [Elt.ren, patElt, patRen, h, patFilters_ren r g, nodeVars_ren]
  | .filter _, _ => rfl
theorem patSeq_ren (r : String → String) : ∀ (g : List Elt) (acc : Pat),
    patSeq (patRen r acc) (renG r g) = patRen r (patSeq acc g)
  | [], _ => rfl
  | e :: es, acc => by simp only [renG, patSeq, patElt_ren r e, patSeq_ren r es]
theorem patFilters_ren (r : String → String) : ∀ (g : List Elt) (acc : Pat),
    patFilters (patRen r acc) (renG r g) = patRen r (patFilters acc g)
  | [], _ => rfl
  | .filter e :: es, acc => by
    have h := patFilters_ren r es (.filter (patExists acc e) (exprVars e))
    simp only [patRen] at h
    simp only [renG, Elt.ren, patFilters, patExists_ren r e, exprVars_ren, h]
  | .triple _ _ _ :: es, acc | .union _ :: es, acc | .optional _ _ :: es, acc | .minus _ _ :: es, acc
  | .graph _ _ _ :: es, acc => by simp only [renG, Elt.ren, patFilters, patFilters_ren r es]
theorem patU_ren (r : String → String) : ∀ gs : List (List Elt), patU (renGs r gs) = patRen r (patU gs)
  | [] => rfl
  | [g] => by
    have h := patSeq_ren r g .empty
    simp only [patRen] at h
    simp only [renGs, patU, h, patFilters_ren r g]
  | g :: g' :: gs => by
    have h := patSeq_ren r g .empty
    simp only [patRen] at h
    have ih := patU_ren r (g' :: gs)
    simp only [renGs] at ih
    simp only [renGs, patU, patRen, h, patFilters_ren r g, ih]
end

theorem inScope_ren (r : String → String) : ∀ p : Pat, inScope (patRen r p) = (inScope p).map r
  | .triple _ _ | .empty => rfl
  | .join a b | .opt a b _ | .union a b => by simp only [patRen, inScope, List.map_append, inScope_ren r a, inScope_ren r b]
  | .graph g _ p => by simp only [patRen, inScope, List.map_append, inScope_ren r p]
  | .minus a _ _ => by simp only [patRen, inScope, inScope_ren r a]
  | .filter p _ => by simp only [patRen, inScope, inScope_ren r p]
  | .exists p _ _ => by simp only [patRen, inScope, inScope_ren r p]

theorem patG_scope (r : String → String) (g : List Elt) : inScope (patG (renG r g)) = (inScope (patG g)).map r := by
  have h := patSeq_ren r g .empty
  simp only [patRen] at h
  unfold patG
  rw [h, patFilters_ren, inScope_ren]

theorem ownVars_ren (r : String → String) (g : List Elt) : inScope (patSeq .empty (renG r g)) = (inScope (patSeq .empty g)).map r := by
  have h := patSeq_ren r g .empty
  simp only [patRen] at h
  rw [h, inScope_ren]

theorem keys_ren (r : String → String) (fe : FEnv) : (fe.ren r).map (·.1) = (fe.map (·.1)).map r := by
  simp [FEnv.ren, List.map_map, Function.comp_def]

section
variable {r : String → String} (hr : ∀ a b, r a = r b → a = b)
include hr

theorem groupVars_ren (g : List Elt) : groupVars (renG r g) = (groupVars g).map r := by
  unfold groupVars
  rw [leavesG_ren, leafVars_flat, eraseDups_ren hr _ _ (Nat.le_refl _)]

theorem sharedVars_ren (fe : FEnv) (g : List Elt) : sharedVars (fe.ren r) (renG r g) = (sharedVars fe g).map r := by
  unfold sharedVars
  simp only [keys_ren, groupVars_ren hr]
  exact filter_ren hr _ _ (contains_ren hr _) _

theorem sharedBound_ren (fe : FEnv) (g : List Elt) : sharedBound (fe.ren r) (renG r g) = (sharedBound fe g).map r := by
  unfold sharedBound
  simp only [keys_ren, patG_scope, eraseDups_ren hr _ _ (Nat.le_refl _)]
  exact filter_ren hr _ _ (contains_ren hr _) _

theorem certain_ren : ∀ p : Pat, (patRen r p).certain = p.certain.map r
  | .triple _ _ | .empty => rfl
  | .join a b => by simp only [patRen, Pat.certain, List.map_append, certain_ren a, certain_ren b]
  | .union a b => by
    simp only [patRen, Pat.certain, certain_ren a, certain_ren b]
    refine filter_ren hr _ _ (fun v => ?_) _
    have : r v ∈ b.certain.map r ↔ v ∈ b.certain :=
      ⟨fun h => by obtain ⟨u, hu, e⟩ := List.mem_map.mp h; exact hr _ _ e ▸ hu, fun h => List.mem_map.mpr ⟨v, h, rfl⟩⟩
    simp only [this]
  | .graph g _ p => by simp only [patRen, Pat.certain, List.map_append, certain_ren p]
  | .opt a _ _ | .minus a _ _ => by simp only [patRen, Pat.certain, certain_ren a]
  | .filter p _ => by simp only [patRen, Pat.certain, certain_ren p]
  | .exists p _ _ => by simp only [patRen, Pat.certain, certain_ren p]

theorem patG_certain (g : List Elt) : (patG (renG r g)).certain = (patG g).certain.map r := by
  have h := patSeq_ren r g .empty
  simp only [patRen] at h
  unfold patG
  rw [h, patFilters_ren, certain_ren hr]

theorem readsOuter_ren (fe : FEnv) (g : List Elt) : readsOuter (fe.ren r) (renG r g) = readsOuter fe g := by
  unfold readsOuter
  have h : (renG r g).any (fun | .triple _ _ _ | .filter _ => false | _ => true) =
      g.any fun | .triple _ _ _ | .filter _ => false | _ => true := by
    rw [renG_map, List.any_map]; congr 1; funext e; cases e <;> rfl
  have h2 : (sharedVars (fe.ren r) (renG r g)).any (!((patG (renG r g)).certain).contains ·) =
      (sharedVars fe g).any (!((patG g).certain).contains ·) := by
    simp only [sharedVars_ren hr, patG_certain hr, List.any_map]
    congr 1; funext v; simp only [Function.comp, contains_ren hr]
  exact (congrArg (fun b => b || _) h2).trans (congrArg (fun b => _ || b) h)

theorem maybeBefore_ren (fe : FEnv) (e : Elt) : maybeBefore (fe.ren r) (Elt.ren r e) = (maybeBefore fe e).ren r := by
  unfold maybeBefore
  have : inScope (patSeq .empty [Elt.ren r e]) = (inScope (patSeq .empty [e])).map r := ownVars_ren r [e]
  simp only [this]
  unfold FEnv.ren
  rw [List.filter_map]; congr 2; funext p
  simp only [Function.comp, contains_ren hr]

theorem dropFrom_ren (used : List String) : ∀ (g before : List Elt),
    dropFrom (used.map r) (renG r before) (renG r g) = renG r (dropFrom used before g)
  | [], _ => rfl
  | e :: es, before => by
    have hb : renG r before ++ [Elt.ren r e] = renG r (before ++ [e]) := by simp [renG_map]
    have h1 := dropFrom_ren used es (before ++ [e])
    have h2 := dropFrom_ren used es before
    have k : ∀ gp : List Elt, ((groupVars (renG r gp)).any fun v => (used.map r).contains v ||
        (groupVars (renG r es)).contains v && !((patG (renG r before)).certain).contains v) =
        (groupVars gp).any fun v => used.contains v || (groupVars es).contains v && !((patG before).certain).contains v := by
      intro gp
      simp only [groupVars_ren hr, patG_certain hr, List.any_map]
      congr 1; funext v; simp only [Function.comp, contains_ren hr]
    cases e with
    | optional gp sp =>
      simp only [renG, Elt.ren, dropFrom, k gp] at hb ⊢
      split
      · rw [hb, h1]; rfl
      · exact h2
    | _ => simp only [renG, Elt.ren, dropFrom, ite_true] at hb ⊢; rw [hb, h1]

theorem dropOptionals_ren (g : List Elt) : dropOptionals (renG r g) = renG r (dropOptionals g) := by
  unfold dropOptionals
  have used : (((renG r g).filterMap fun | .filter e => some e | _ => none).flatMap fun e => (leavesE e).flatMap leafVars) =
      ((g.filterMap fun | .filter e => some e | _ => none).flatMap fun e => (leavesE e).flatMap leafVars).map r := by
    induction g with
    | nil => rfl
    | cons e es ih =>
      cases e with
      | filter x =>
        rw [renG, Elt.ren, List.filterMap_cons_some (b := Expr.ren r x) (by rfl), List.filterMap_cons_some (b := x) (by rfl),
          List.flatMap_cons, List.flatMap_cons, List.map_append, ih, leavesE_ren, leafVars_flat]
      | _ =>
        rw [renG, Elt.ren, List.filterMap_cons_none (by rfl), List.filterMap_cons_none (by rfl)]
        exact ih
  exact (congrArg (fun l => dropFrom l [] (renG r g)) used).trans (dropFrom_ren hr _ g [])
end

end Metastrudel.Frontend.Sparql
