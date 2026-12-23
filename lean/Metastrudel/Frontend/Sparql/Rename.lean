import Metastrudel.Frontend.Sparql.RenameRun

/-!
# Variable names do not change identity: SPARQL

`add-query-frontends-proofs` 1.3. `translator_ren` ties the cases together by induction on the
fuel, and `sparql_translate_rename` concludes: a consistently renamed query has the same
program, entry, modifiers and locals. Only the column names of the shape are renamed.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Clause Slot)

section
variable {r : String → String} (hr : RenOk r)

def XR (r : String → String) (n : Nat) : Prop := ∀ fe pre base e,
  Com r id (trExpr n fe pre base e) (trExpr n (fe.ren r) pre base (Expr.ren r e))
def ER (r : String → String) (n : Nat) : Prop := ∀ fe own pre acc e,
  Com r (resRen r) (trElt n fe own pre acc e) (trElt n (fe.ren r) (own.map r) pre acc (Elt.ren r e))
def SR (r : String → String) (n : Nat) : Prop := ∀ fe own pre es,
  Com r (resRen r) (trElts n fe own pre es) (trElts n (fe.ren r) (own.map r) pre (renG r es))

include hr

theorem com_expr {n : Nat} (ih : SR r n) (ihx : XR r n) : XR r (n + 1) := by
  intro fe pre base e
  cases e with
  | or a b | and a b =>
    simp only [trExpr, Expr.ren]
    exact Com.bind (ihx fe pre base a) fun x => Com.bind (ihx fe pre base b) fun y => Com.pure _ rfl
  | not e => simp only [trExpr, Expr.ren]; exact Com.bind (ihx fe pre base e) fun x => Com.pure _ rfl
  | cmp op a b sp =>
    simp only [trExpr, Expr.ren]
    exact Com.bind (com_opOf hr a) fun x => Com.bind (com_opOf hr b) fun y => Com.pure _ rfl
  | bound v sp => simp only [trExpr, Expr.ren]; exact Com.bind (com_varOf hr v) fun x => Com.pure _ rfl
  | «exists» neg g0 sp =>
    simp only [trExpr, Expr.ren, dropOptionals_ren hr.inj, readsOuter_ren hr.inj, sharedVars_ren hr.inj,
      sharedBound_ren hr.inj, pick_ren hr.inj]
    generalize dropOptionals g0 = g
    have tail : ∀ call : Goal, Com r id
        (do let a ← (modifyGet fun st : TS => (st.atoms.size, { st with atoms := st.atoms.push call }) : TM Nat)
            pure (if neg = true then Frontend.Expr.not (.atom a) else .atom a))
        (do let a ← (modifyGet fun st : TS => (st.atoms.size, { st with atoms := st.atoms.push call }) : TM Nat)
            pure (if neg = true then Frontend.Expr.not (.atom a) else .atom a)) :=
      fun call => Com.bind (f := id) (fun _ _ => rfl) fun a => Com.pure _ rfl
    refine Com.ite Iff.rfl ?_ ?_
    · refine Com.bind (com_envArgsOf hr fe _) fun sArgs => Com.bind (Com.newDef _ _) fun left => ?_
      refine Com.bind (ih _ _ _ _) fun q => Com.bind (Com.newDef _ _) fun j => ?_
      exact Com.bind (f := id) (Com.pure _ rfl) tail
    · refine Com.bind (ih [] [] [] g) fun q => ?_
      have e : ((sharedBound fe g).map r).filter (resRen r q).2.has = ((sharedBound fe g).filter q.2.has).map r :=
        filter_ren hr.inj _ _ (fun v => has_ren hr.inj q.2 v) _
      simp only [e]
      refine Com.bind (com_valArgs hr _) fun sArgs => Com.bind (Com.newDef _ _) fun j => ?_
      exact Com.bind (f := id) (Com.pure _ rfl) tail

theorem com_triple (n : Nat) (fe : FEnv) (own : List String) (pre acc : List Goal) (s : Node) (p : Verb) (o : Node) :
    Com r (resRen r) (trElt (n + 1) fe own pre acc (.triple s p o))
      (trElt (n + 1) (fe.ren r) (own.map r) pre acc (Elt.ren r (.triple s p o))) := by
  simp only [trElt, Elt.ren]
  refine Com.bind (com_nodeTerm hr s) fun st => Com.bind (com_nodeTerm hr o) fun ot => ?_
  have e : nodeVars (s.ren r) ++ verbVars (p.ren r) ++ nodeVars (o.ren r) =
      (nodeVars s ++ verbVars p ++ nodeVars o).map r := by simp [nodeVars_ren, verbVars_ren]
  simp only [e, guards_ren hr.inj, addCertain_ren hr.inj]
  cases p with
  | a sp =>
    cases o with
    | iri c sp => exact Com.bind (Com.iriId c) fun x => Com.bind (f := id) (Com.pure _ rfl) fun gs => Com.pure _ rfl
    | var v sp => exact Com.bind (f := id) (Com.pure _ rfl) fun gs => Com.pure _ rfl
    | lit l sp => exact Com.bind (f := id) (Com.pure _ rfl) fun gs => Com.pure _ rfl
  | var v sp => exact Com.bind (com_varOf hr v) fun x => Com.bind (f := id) (Com.pure _ rfl) fun gs => Com.pure _ rfl
  | path pa => exact Com.bind (com_trPath pa st ot) fun gs => Com.pure _ rfl

theorem com_optional {n : Nat} (ih : SR r n) (fe : FEnv) (own : List String) (pre acc : List Goal) (g : List Elt)
    (sp : Span) : Com r (resRen r) (trElt (n + 1) fe own pre acc (.optional g sp))
      (trElt (n + 1) (fe.ren r) (own.map r) pre acc (Elt.ren r (.optional g sp))) := by
  simp only [trElt, Elt.ren, restrict_ren hr.inj, sharedVars_ren hr.inj, pick_ren hr.inj, patG_scope,
    eraseDups_ren hr.inj _ _ (Nat.le_refl _),
    filter_ren hr.inj (fun v => !(fe.ren r).has v) (fun v => !fe.has v) (fun v => by simp only [has_ren hr.inj])]
  refine Com.bind (com_envArgsOf hr fe _) fun sArgs => Com.bind (Com.newDef _ _) fun left => ?_
  exact Com.bind (ih _ [] _ g) fun q => com_optionalCore hr fe acc sArgs left _ q.1 q.2

theorem com_minus {n : Nat} (ih : SR r n) (fe : FEnv) (own : List String) (pre acc : List Goal) (g : List Elt)
    (sp : Span) : Com r (resRen r) (trElt (n + 1) fe own pre acc (.minus g sp))
      (trElt (n + 1) (fe.ren r) (own.map r) pre acc (Elt.ren r (.minus g sp))) := by
  simp only [trElt, Elt.ren, restrict_ren hr.inj, sharedBound_ren hr.inj]
  generalize sharedBound (fe.restrict own) g = s
  refine Com.ite (by simp) (Com.pure _ rfl) ?_
  refine Com.bind (com_valArgs hr s) fun sArgs => Com.bind (ih [] [] [] g) fun q => ?_
  have e : (resRen r q).2.filter (fun p => (s.map r).contains p.1 && !(p.2 == tt)) =
      FEnv.ren r (q.2.filter fun p => s.contains p.1 && !(p.2 == tt)) :=
    filterFe_ren _ _ (fun x => by simp only [contains_ren hr.inj]) q.2
  simp only [e]
  refine Com.bind (com_withFresh _) fun ps => ?_
  rw [presence_ren]
  refine Com.bind (f := List.map id) (Com.mapM (fun c : List (String × Nat) × List Goal => (subRen r c.1, c.2)) id
    (presence ps) fun c _ => ?_) fun nots => Com.pure _ (by simp [resRen])
  have e2 : (s.map r).filter (fun v => (resRen r q).2.has v && (List.lookup v (subRen r c.1)).isNone) =
      (s.filter fun v => q.2.has v && (List.lookup v c.1).isNone).map r :=
    filter_ren hr.inj _ _ (fun v => by
      have a : (resRen r q).2.has (r v) = q.2.has v := has_ren hr.inj q.2 v
      have b : List.lookup (r v) (subRen r c.1) = List.lookup v c.1 := lookup_ren hr.inj v c.1
      rw [a, b]) s
  simp only [e2]
  refine Com.bind (com_valArgs hr _) fun args => ?_
  exact Com.ite Iff.rfl (Com.pure _ rfl) (Com.bind (Com.newDef _ _) fun j => Com.pure _ rfl)

theorem com_graph {n : Nat} (ih : SR r n) (fe : FEnv) (own : List String) (pre acc : List Goal) (nd : Node)
    (g : List Elt) (sp : Span) : Com r (resRen r) (trElt (n + 1) fe own pre acc (.graph nd g sp))
      (trElt (n + 1) (fe.ren r) (own.map r) pre acc (Elt.ren r (.graph nd g sp))) := by
  simp only [trElt, Elt.ren]
  refine Com.bind (f := fun q : List Goal × Slot × List String => (q.1, q.2.1, q.2.2.map r)) ?_ fun q => ?_
  · cases nd with
    | lit l sp => exact Com.pure _ rfl
    | iri i sp => exact Com.bind (Com.iriId i) fun c => Com.pure _ rfl
    | var v sp =>
      refine Com.bind (com_varOf hr v) fun x => Com.pure _ ?_
      have : guards (fe.ren r) [r v] = guards fe [v] := guards_ren hr.inj fe [v]
      rw [this]; rfl
  · obtain ⟨hd, slot, extra⟩ := q
    dsimp only
    refine Com.bind (ih [] [] [] g) fun q => ?_
    obtain ⟨inner, feI⟩ := q
    simp only [resRen, addCertain_ren hr.inj]
    have e1 : (feI.ren r).filter (fun p => !((addCertain fe extra).ren r).has p.1) =
        FEnv.ren r (feI.filter fun p => !(addCertain fe extra).has p.1) :=
      filterFe_ren _ _ (fun x => by simp only [has_ren hr.inj]) feI
    have e2 : (feI.ren r).filter (fun p => ((addCertain fe extra).ren r).has p.1) =
        FEnv.ren r (feI.filter fun p => (addCertain fe extra).has p.1) :=
      filterFe_ren _ _ (fun x => by simp only [has_ren hr.inj]) feI
    simp only [e1, e2, ← ren_append, addCertain_ren hr.inj]
    generalize feI.filter (fun p => (addCertain fe extra).has p.1) = shared
    have e3 : ((FEnv.ren r shared).filter (·.2 == tt)).map (·.1) = ((shared.filter (·.2 == tt)).map (·.1)).map r := by
      rw [filterFe_ren _ (·.2 == tt) (fun _ => rfl) shared, keys_ren]
    have e4 : (FEnv.ren r shared).filter (fun p => !((List.lookup p.1 (feI.ren r)).all (· == tt))) =
        FEnv.ren r (shared.filter fun p => !((List.lookup p.1 feI).all (· == tt))) :=
      filterFe_ren _ _ (fun x => by
        have : List.lookup (r x.1) (feI.ren r) = List.lookup x.1 feI := lookup_ren hr.inj x.1 feI
        simp only [this]) shared
    simp only [e3, e4, guards_ren hr.inj]
    refine Com.ite (by simp [FEnv.ren]) (Com.pure _ rfl) ?_
    exact com_unionCore hr _ (addCertain fe extra) pre _ [(inner, feI)]

theorem com_elt {n : Nat} (ih : SR r n) : ER r (n + 1) := by
  intro fe own pre acc e
  cases e with
  | filter x => simp only [trElt, Elt.ren]; exact Com.pure _ rfl
  | triple s p o => exact com_triple hr n fe own pre acc s p o
  | union brs =>
    simp only [trElt, Elt.ren, renGs_map]
    refine Com.bind (Com.forIn (renG r) (List.map (resRen r)) brs [] fun br _ rs => ?_) fun rs =>
      com_unionCore hr id fe pre acc rs
    exact Com.bind (ih [] [] [] br) fun x => Com.pure _ (by simp [stepMap])
  | optional g sp => exact com_optional hr ih fe own pre acc g sp
  | minus g sp => exact com_minus hr ih fe own pre acc g sp
  | graph nd g sp => exact com_graph hr ih fe own pre acc nd g sp

theorem com_elts {n : Nat} (ihe : ER r n) (ihx : XR r n) : SR r (n + 1) := by
  intro fe0 own0 pre es
  simp only [trElts]
  let F : List Goal × FEnv × List Goal → List Goal × FEnv × List Goal := fun q => (q.1, FEnv.ren r q.2.1, q.2.2)
  refine Com.bind (f := F) ?_ fun q => ?_
  · have hz : (renG r es).zipIdx = es.zipIdx.map fun p => (Elt.ren r p.1, p.2) := by
      rw [renG_map, List.zipIdx_map]; rfl
    rw [hz]
    refine Com.forIn (fun p : Elt × Nat => (Elt.ren r p.1, p.2)) F es.zipIdx ([], fe0, pre) fun p _ q => ?_
    obtain ⟨e, i⟩ := p
    obtain ⟨acc, fe, pr⟩ := q
    have ho : own0.map r ++ ownVars ((renG r es).take i) = (own0 ++ ownVars (es.take i)).map r := by
      rw [List.map_append, ← ownVars_ren, renG_map, renG_map, List.map_take]
    simp only [F, ho, maybeBefore_ren hr.inj]
    generalize own0 ++ ownVars (es.take i) = own
    generalize maybeBefore fe e = maybe
    have main : Com r (stepMap F)
        (if List.isEmpty maybe = true then do
            let x ← trElt n fe own pr acc e
            pure (ForInStep.yield (x.fst, x.snd, pr))
          else do
            let args ← envArgs fe
            let aj ← newDef [(args, orderGoals (closeWith pr args acc))] args.length
            let ps ← withFresh maybe
            let rs ← List.mapM (fun (c : List (String × Nat) × List Goal) => do
                let a ← envArgsSub c.1 fe
                trElt n ((fe.filter fun p => !(c.1.map (·.1)).contains p.1).map fun p =>
                    if maybe.has p.1 = true then (p.1, tt) else p)
                  (own.filter fun x => !(c.1.map (·.1)).contains x) [] (callDef aj a :: c.2) e)
              (presence ps)
            let x ← unionCore id [] [] [] rs
            pure (ForInStep.yield (x.fst, x.snd, [])) : TM (ForInStep (List Goal × FEnv × List Goal)))
        (if List.isEmpty (FEnv.ren r maybe) = true then do
            let x ← trElt n (fe.ren r) (own.map r) pr acc (Elt.ren r e)
            pure (ForInStep.yield (x.fst, x.snd, pr))
          else do
            let args ← envArgs (fe.ren r)
            let aj ← newDef [(args, orderGoals (closeWith pr args acc))] args.length
            let ps ← withFresh (FEnv.ren r maybe)
            let rs ← List.mapM (fun (c : List (String × Nat) × List Goal) => do
                let a ← envArgsSub c.1 (fe.ren r)
                trElt n (((fe.ren r).filter fun p => !(c.1.map (·.1)).contains p.1).map fun p =>
                    if (FEnv.ren r maybe).has p.1 = true then (p.1, tt) else p)
                  ((own.map r).filter fun x => !(c.1.map (·.1)).contains x) [] (callDef aj a :: c.2) (Elt.ren r e))
              (presence ps)
            let x ← unionCore id [] [] [] rs
            pure (ForInStep.yield (x.fst, x.snd, [])) : TM (ForInStep (List Goal × FEnv × List Goal))) := by
      refine Com.ite (by simp [FEnv.ren]) (Com.bind (ihe fe own pr acc e) fun x => Com.pure _ rfl) ?_
      refine Com.bind (com_envArgs hr fe) fun args => Com.bind (Com.newDef _ _) fun aj =>
        Com.bind (com_withFresh maybe) fun ps => ?_
      rw [presence_ren]
      refine Com.bind (Com.mapM (fun c : List (String × Nat) × List Goal => (subRen r c.1, c.2)) (resRen r)
        (presence ps) fun c _ => ?_) fun rs => Com.bind (com_unionCore hr id [] [] [] rs) fun x => Com.pure _ rfl
      refine Com.bind (com_envArgsSub hr c.1 fe) fun a => ?_
      have k : (subRen r c.1).map (·.1) = (c.1.map (·.1)).map r := by simp [subRen, Function.comp_def]
      have e1 : ((fe.ren r).filter fun p => !((subRen r c.1).map (·.1)).contains p.1) =
          FEnv.ren r (fe.filter fun p => !(c.1.map (·.1)).contains p.1) :=
        filterFe_ren _ _ (fun x => by simp only [k, contains_ren hr.inj]) fe
      have e2 : ((own.map r).filter fun x => !((subRen r c.1).map (·.1)).contains x) =
          (own.filter fun x => !(c.1.map (·.1)).contains x).map r :=
        filter_ren hr.inj _ _ (fun v => by simp only [k, contains_ren hr.inj]) own
      have e3 : ∀ l : FEnv, (l.ren r).map (fun p => if (FEnv.ren r maybe).has p.1 = true then (p.1, tt) else p) =
          FEnv.ren r (l.map fun p => if maybe.has p.1 = true then (p.1, tt) else p) := fun l => by
        unfold FEnv.ren
        rw [List.map_map, List.map_map]; congr 1; funext p
        have : FEnv.has (List.map (fun p => (r p.1, p.2)) maybe) (r p.1) = maybe.has p.1 := has_ren hr.inj maybe p.1
        simp only [Function.comp, this]
        split <;> rfl
      simp only [e1, e2, e3]
      exact ihe _ _ [] _ e
    cases e with
    | filter x => exact Com.pure _ rfl
    | triple s p o => exact main
    | union brs => exact main
    | optional g sp => exact main
    | minus g sp => exact main
    | graph nd g sp => exact main
  · obtain ⟨acc, fe, pr⟩ := q
    refine Com.bind (f := id) ?_ fun φ => Com.bind (com_finishFilter hr pr acc fe φ) fun gs => Com.pure _ rfl
    rw [renG_map]
    refine Com.forIn (Elt.ren r) id es none fun e _ φ => ?_
    cases e with
    | filter x => exact Com.bind (ihx fe pr acc x) fun y => Com.pure _ rfl
    | triple s p o => exact Com.pure _ rfl
    | union brs => exact Com.pure _ rfl
    | optional g sp => exact Com.pure _ rfl
    | minus g sp => exact Com.pure _ rfl
    | graph nd g sp => exact Com.pure _ rfl

theorem translator_ren : ∀ n, XR r n ∧ ER r n ∧ SR r n
  | 0 => by
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩
    · rw [trExpr, trExpr]; exact Com.pure _ rfl
    · rw [trElt, trElt]; exact Com.pure _ rfl
    · rw [trElts, trElts]; exact Com.pure _ rfl
  | n + 1 =>
    have ⟨hx, he, hs⟩ := translator_ren n
    ⟨com_expr hr hs hx, com_elt hr hs, com_elts hr he hx⟩

/-! ## The entry -/

theorem projected_ren (q : Query) : projected (q.ren r) = (projected q).map r := by
  unfold projected Query.ren
  cases q.form with
  | ask => rfl
  | select d p =>
    cases p with
    | some vs => simp [Function.comp_def]
    | none =>
      simp only [patG_scope]
      rw [filter_ren hr.inj _ (fun v => !isBlank v) (fun v => by rw [hr.blank]), eraseDups_ren hr.inj _ _ (Nat.le_refl _)]

theorem com_entryOf (q : Query) (fe : FEnv) :
    Com r (fun p => (p.1, p.2.map fun c => (r c.1, c.2))) (entryOf q fe) (entryOf (q.ren r) (fe.ren r)) := by
  unfold entryOf
  rw [projected_ren hr]
  let F : List QTerm × List (Name × Nat) → List QTerm × List (Name × Nat) :=
    fun b => ⟨b.1, b.2.map fun c => (r c.1, c.2)⟩
  refine Com.bind (f := F) ?_ fun b => ?_
  rotate_left
  · exact Com.pure _ rfl
  refine Com.forIn r F (projected q) ⟨[], []⟩ fun v _ b => ?_
  refine Com.bind (com_varOf hr v) fun x => ?_
  have e : List.lookup (r v) (fe.ren r) = List.lookup v fe := lookup_ren hr.inj v fe
  simp only [e]
  cases List.lookup v fe <;> exact Com.pure _ (by simp [F, stepMap])

theorem modifiersOf_ren (q : Query) : modifiersOf (q.ren r) = modifiersOf q := by
  have h : ∀ (l : List String) (v : String), (l.map r).idxOf? (r v) = l.idxOf? v := fun l v => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.idxOf?_cons, ih]
      by_cases e : a = v
      · simp [e]
      · rw [beq_false_of_ne e, beq_false_of_ne fun h => e (hr.inj _ _ h)]
  unfold modifiersOf
  simp only [projected_ren hr]
  simp only [Query.ren, List.filterMap_map]
  congr 2
  funext k; simp only [Function.comp, h]
end

/-- The display names only make hints: they change neither clauses nor ids nor locals. -/
theorem nameDefs_display (H : Bytes → Bytes) (h : Id) (d d' : List (Nat × String)) (defs : Array PDef) :
    nameDefs H h d defs = nameDefs H h d' defs := rfl

/-- A Compiled query with its columns renamed. -/
def Compiled.ren (r : String → String) (c : Compiled) : Compiled :=
  { c with shape := { c.shape with columns := c.shape.columns.map fun p => (r p.1, p.2) } }

/-- The last step of `translate`: name the definitions and make the Compiled query. -/
def finish (H : Bytes → Bytes) (h : Id) (env : Env) (mods : Modifiers) (goals : List Goal)
    (e : (List QTerm × List (Name × Nat)) × TS) : Except FrontendError Compiled :=
  let st := (((newDef [(e.1.1, orderGoals goals)] e.1.1.length).run env).run e.2).2
  let n := nameDefs H h st.display st.defs
  if n.1.length > env.limits.clauses then
    .error { lang := .sparql, kind := .limit, limit := some ("program-clauses", env.limits.clauses),
             span := default }
  else .ok { program := ⟨n.1⟩, entry := n.2.1.back?.getD 0, shape := ⟨e.1.2, .sparql⟩, modifiers := mods, locals := n.2.2 }

theorem translate_eq (H : Bytes → Bytes) (h : Id) (env : Env) (q : Query) :
    translate H h env q =
      let g := ((trElts (fuelOf q) [] [] [] q.where_).run env).run {}
      finish H h env (modifiersOf q) g.1.1 (((entryOf q g.1.2).run env).run g.2) := rfl

theorem finish_ren (r : String → String) (H : Bytes → Bytes) (h : Id) (env : Env) (mods : Modifiers) (goals : List Goal)
    (e : (List QTerm × List (Name × Nat)) × TS) :
    finish H h env mods goals ((e.1.1, e.1.2.map fun p => (r p.1, p.2)), e.2.ren r) =
      (finish H h env mods goals e).map (Compiled.ren r) := by
  have hd : ∀ defs, nameDefs H h ((e.2.ren r).display) defs = nameDefs H h e.2.display defs := fun _ => rfl
  unfold finish
  show (if (nameDefs H h (e.2.ren r).display (e.2.defs.push _)).1.length > _ then _ else _) =
    Except.map _ (if (nameDefs H h e.2.display (e.2.defs.push _)).1.length > _ then _ else _)
  rw [apply_ite (Except.map (Compiled.ren r))]
  rfl

-- @tg: verifies:: [[openspec:frontends#Variable names do not change identity]] {level: proof}
/-- Renaming the variables of a query changes only the names of its columns. -/
theorem sparql_translate_rename {r : String → String} (hr : RenOk r) (H : Bytes → Bytes) (h : Id) (env : Env) (q : Query) :
    translate H h env (q.ren r) = (translate H h env q).map (Compiled.ren r) := by
  have ht := (translator_ren hr (fuelOf q)).2.2 [] [] [] q.where_ env {}
  have he := com_entryOf hr q (((trElts (fuelOf q) [] [] [] q.where_).run env).run {}).1.2 env
    (((trElts (fuelOf q) [] [] [] q.where_).run env).run {}).2
  have hf : fuelOf (q.ren r) = fuelOf q := needG_ren r q.where_
  have ht' : ((trElts (fuelOf q) [] [] [] (q.ren r).where_).run env).run {} = _ := ht
  rw [translate_eq, translate_eq, hf]
  simp only [ht', modifiersOf_ren hr, resRen]
  rw [he]
  exact finish_ren r H h env _ _ _

end Metastrudel.Frontend.Sparql
