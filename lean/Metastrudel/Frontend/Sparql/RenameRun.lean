import Metastrudel.Frontend.Sparql.RenameAst
import Metastrudel.Frontend.Sparql.TMGrows

/-!
# Translating a renamed query

`add-query-frontends-proofs` 1.3. Value variables are numbered by first use, so the translator
runs through the same states on a query and on its renaming, up to the names kept in the state
(`TS.ren`). `Com r f m m'` says so for two computations: `m'` on the renamed state gives the
result of `m` under `f` and the renamed final state.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend
open Metastrudel.Query (Goal Clause)

def TS.ren (r : String → String) (s : TS) : TS :=
  { s with vars := s.vars.map fun p => (r p.1, p.2), display := s.display.map fun p => (p.1, r p.2) }

def Com (r : String → String) {α α' : Type} (f : α → α') (m : TM α) (m' : TM α') : Prop :=
  ∀ env s, (m'.run env).run (s.ren r) = (f ((m.run env).run s).1, ((m.run env).run s).2.ren r)

/-- A renaming of source variables: injective, and a blank node stays one. -/
structure RenOk (r : String → String) : Prop where
  inj : ∀ a b, r a = r b → a = b
  blank : ∀ v, isBlank (r v) = isBlank v

section rules
variable {r : String → String} {α α' β β' : Type}

theorem Com.pure {f : α → α'} (a : α) {a' : α'} (h : a' = f a) : Com r f (Pure.pure a) (Pure.pure a') := by
  subst h; intro env s; rfl

theorem Com.bind {f : α → α'} {g : β → β'} {m : TM α} {m' : TM α'} {k : α → TM β} {k' : α' → TM β'}
    (h : Com r f m m') (hk : ∀ a, Com r g (k a) (k' (f a))) : Com r g (m >>= k) (m' >>= k') := by
  intro env s
  rw [run_bind, run_bind, h env s]
  exact hk _ env _

theorem Com.of_eq {f : α → α'} {m : TM α} {m' m'' : TM α'} (h : Com r f m m') (e : m'' = m') : Com r f m m'' := e ▸ h

theorem Com.ite {f : α → α'} {c c' : Prop} [Decidable c] [Decidable c'] (hc : c' ↔ c) {a b : TM α} {a' b' : TM α'}
    (ha : Com r f a a') (hb : Com r f b b') : Com r f (if c then a else b) (if c' then a' else b') := by
  by_cases h : c
  · rw [if_pos h, if_pos (hc.mpr h)]; exact ha
  · rw [if_neg h, if_neg (fun h' => h (hc.mp h'))]; exact hb

def stepMap (g : β → β') : ForInStep β → ForInStep β'
  | .done b => .done (g b)
  | .yield b => .yield (g b)

theorem Com.forIn (ρ : α → α') (g : β → β') {body : α → β → TM (ForInStep β)} {body' : α' → β' → TM (ForInStep β')} :
    ∀ (xs : List α) (b : β), (∀ x ∈ xs, ∀ b, Com r (stepMap g) (body x b) (body' (ρ x) (g b))) →
      Com r g (ForIn.forIn xs b body) (ForIn.forIn (xs.map ρ) (g b) body')
  | [], b, _ => by simp only [List.map_nil, List.forIn_nil]; exact Com.pure _ rfl
  | x :: xs, b, h => by
    simp only [List.map_cons, List.forIn_cons]
    refine Com.bind (h x (by simp) b) fun st => ?_
    cases st with
    | done b => exact Com.pure _ rfl
    | yield b => exact Com.forIn ρ g xs b fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem Com.mapM (ρ : α → α') (g : β → β') {k : α → TM β} {k' : α' → TM β'} :
    ∀ xs : List α, (∀ x ∈ xs, Com r g (k x) (k' (ρ x))) → Com r (List.map g) (xs.mapM k) ((xs.map ρ).mapM k')
  | [], _ => by simp only [List.map_nil, List.mapM_nil]; exact Com.pure _ rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.mapM_cons]
    exact Com.bind (h x (by simp)) fun b => Com.bind (Com.mapM ρ g xs fun x hx => h x (List.mem_cons_of_mem _ hx))
      fun bs => Com.pure _ rfl

/-- A computation that neither reads nor writes the names. -/
theorem Com.fresh : Com r id fresh fresh := fun _ _ => rfl
theorem Com.newDef (cs : List (List QTerm × List Goal)) (n : Nat) : Com r id (newDef cs n) (newDef cs n) := fun _ _ => rfl

theorem Com.iriId (s : String) : Com r id (iriId s) (iriId s) := by
  unfold Sparql.iriId
  refine Com.bind (f := id) (fun _ _ => rfl) fun env => ?_
  dsimp only [id]
  split <;> exact Com.pure _ rfl
end rules

section leaves
variable {r : String → String} (hr : RenOk r)
include hr

theorem com_varOf (v : String) : Com r id (varOf v) (varOf (r v)) := by
  intro env s
  unfold varOf
  simp only [run_bind, run_get]
  have : List.lookup (r v) (s.ren r).vars = List.lookup v s.vars := lookup_ren hr.inj v s.vars
  rw [this]
  cases List.lookup v s.vars with
  | some i => rfl
  | none =>
    simp only [run_bind, run_fresh, run_modify, run_pure, TS.ren, hr.blank, id]
    cases isBlank v <;> simp

theorem com_nodeTerm (n : Node) : Com r id (nodeTerm n) (nodeTerm (n.ren r)) := by
  cases n with
  | var v sp => exact Com.bind (com_varOf hr v) fun x => Com.pure _ rfl
  | iri s sp => exact Com.bind (Com.iriId s) fun x => Com.pure _ rfl
  | lit l sp => exact Com.pure _ rfl

theorem com_opOf (n : Node) : Com r id (opOf n) (opOf (n.ren r)) := by
  cases n with
  | var v sp => exact Com.bind (com_varOf hr v) fun x => Com.pure _ rfl
  | iri s sp => exact Com.bind (Com.iriId s) fun x => Com.pure _ rfl
  | lit l sp => exact Com.pure _ rfl

omit hr in
theorem com_trPath : ∀ (p : Path) (a b : QTerm), Com r id (trPath p a b) (trPath p a b)
  | .iri s _, a, b => Com.bind (Com.iriId s) fun x => Com.pure _ rfl
  | .inv p, a, b => com_trPath p b a
  | .seq p q, a, b => Com.bind Com.fresh fun z => Com.bind (com_trPath p a _) fun x =>
      Com.bind (com_trPath q _ b) fun y => Com.pure _ rfl
  | .alt p q, a, b => Com.bind Com.fresh fun x => Com.bind Com.fresh fun y => Com.bind (com_trPath p _ _) fun g1 =>
      Com.bind (com_trPath q _ _) fun g2 => Com.bind (Com.newDef _ _) fun j => Com.pure _ rfl

theorem com_envArgs (fe : FEnv) : Com r id (envArgs fe) (envArgs (fe.ren r)) := by
  unfold envArgs
  refine Com.bind (f := id) ?_ fun out => Com.pure _ rfl
  refine Com.forIn (fun p : String × QTerm => (r p.1, p.2)) id fe [] fun p _ out => ?_
  exact Com.bind (com_varOf hr p.1) fun x => Com.pure _ rfl

theorem com_valArgs (vs : List String) : Com r id (valArgs vs) (valArgs (vs.map r)) := by
  have := Com.mapM (r := r) r (id : QTerm → QTerm) (k := fun v => do return .var (← varOf v))
    (k' := fun v => do return .var (← varOf v)) vs fun v _ => Com.bind (com_varOf hr v) fun x => Com.pure _ rfl
  rwa [List.map_id_fun] at this

theorem com_envArgsOf (fe : FEnv) (vs : List String) : Com r id (envArgsOf fe vs) (envArgsOf (fe.ren r) (vs.map r)) := by
  unfold envArgsOf
  refine Com.bind (f := id) ?_ fun out => Com.pure _ rfl
  refine Com.forIn r id vs [] fun v _ out => ?_
  refine Com.bind (com_varOf hr v) fun x => ?_
  have e : List.lookup (r v) (fe.ren r) = List.lookup v fe := lookup_ren hr.inj v fe
  simp only [e]
  cases List.lookup v fe <;> exact Com.pure _ rfl

def subRen (r : String → String) (sub : List (String × Nat)) : List (String × Nat) := sub.map fun p => (r p.1, p.2)

theorem com_envArgsSub (sub : List (String × Nat)) (fe : FEnv) :
    Com r id (envArgsSub sub fe) (envArgsSub (subRen r sub) (fe.ren r)) := by
  unfold envArgsSub
  refine Com.bind (f := id) ?_ fun out => Com.pure _ rfl
  refine Com.forIn (fun p : String × QTerm => (r p.1, p.2)) id fe [] fun p _ out => ?_
  refine Com.bind (com_varOf hr p.1) fun x => Com.pure _ ?_
  have e : List.lookup (r p.1) (subRen r sub) = List.lookup p.1 sub := lookup_ren hr.inj p.1 sub
  simp only [e]; rfl

omit hr in
theorem com_withFresh (fe : FEnv) :
    Com r (List.map fun p => (r p.1, p.2)) (withFresh fe) (withFresh (fe.ren r)) :=
  Com.mapM (fun p : String × QTerm => (r p.1, p.2)) (fun p : String × Nat × QTerm => (r p.1, p.2)) fe
    fun p _ => Com.bind Com.fresh fun x => Com.pure _ rfl

omit hr in
theorem presence_ren : ∀ ps : List (String × Nat × QTerm),
    presence (ps.map fun p => (r p.1, p.2)) = (presence ps).map fun c => (subRen r c.1, c.2)
  | [] => rfl
  | (v, x, f) :: ps => by
    simp only [List.map_cons, presence, presence_ren ps, List.flatMap_map, List.map_flatMap]
    congr 1

/-! ## Filters -/

theorem com_flagOf (fe : FEnv) (i : Nat) : Com r id (flagOf fe i) (flagOf (fe.ren r) i) := by
  intro env s
  have e : ((s.ren r).vars.find? (·.2 == i)).map (·.1) = ((s.vars.find? (·.2 == i)).map (·.1)).map r := by
    simp only [TS.ren, List.find?_map, Option.map_map]; rfl
  unfold flagOf nameOf
  simp only [run_bind, run_get, run_pure, e]
  cases (s.vars.find? (·.2 == i)).map (·.1) with
  | none => rfl
  | some v => simp only [Option.map_some, run_pure, id, FEnv.ren, lookup_ren hr.inj]

theorem com_opTerm (fe : FEnv) (o : Operand) : Com r id (opTerm fe o) (opTerm (fe.ren r) o) := by
  unfold opTerm
  split
  · exact Com.bind (com_flagOf hr fe _) fun f => Com.pure _ rfl
  · exact Com.pure _ rfl
  · exact Com.pure _ rfl

theorem com_kgoal (fe : FEnv) (g : KGoal) : Com r id (kgoal fe g) (kgoal (fe.ren r) g) := by
  unfold kgoal
  split
  · refine Com.bind (com_flagOf hr fe _) fun f => ?_
    cases f with
    | none => exact Com.pure _ rfl
    | some f => dsimp only [id]; split <;> exact Com.pure _ rfl
  · exact Com.bind (com_opTerm hr fe _) fun a => Com.bind (com_opTerm hr fe _) fun b => Com.pure _ rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

theorem com_kform (fe : FEnv) (bind : Option (Nat × List QTerm)) : ∀ k : KForm,
    Com r id (kform fe bind k) (kform (fe.ren r) bind k)
  | .goal g => com_kgoal hr fe g
  | .conj a b => Com.bind (com_kform fe bind a) fun x => Com.bind (com_kform fe bind b) fun y => Com.pure _ rfl
  | .disj a b => by
    cases bind with
    | none => exact Com.pure _ rfl
    | some bl =>
      refine Com.bind (com_kform fe _ a) fun x => Com.bind (com_kform fe _ b) fun y => ?_
      exact Com.bind (Com.newDef _ _) fun j => Com.pure _ rfl
  | .top => Com.pure _ rfl
  | .bot => Com.pure _ rfl

theorem com_finishFilter (pre base : List Goal) (fe : FEnv) (φ : Option Frontend.Expr) :
    Com r id (finishFilter pre base fe φ) (finishFilter pre base (fe.ren r) φ) := by
  cases φ with
  | none => exact Com.pure _ rfl
  | some φ =>
    simp only [finishFilter]
    split
    · exact Com.bind (com_envArgs hr fe) fun l => Com.bind (Com.newDef _ _) fun b =>
        Com.bind (com_kform hr fe _ _) fun x => Com.pure _ rfl
    · exact Com.bind (com_kform hr fe _ _) fun x => Com.pure _ rfl

/-! ## `OPTIONAL` and `UNION` -/

/-- Renaming the environment of a result. -/
def resRen (r : String → String) (p : List Goal × FEnv) : List Goal × FEnv := (p.1, p.2.ren r)

omit hr in
theorem ren_append (a b : FEnv) : (a ++ b).ren r = a.ren r ++ b.ren r := by simp [FEnv.ren]

theorem com_optionalCore (fe : FEnv) (acc : List Goal) (sArgs : List QTerm) (left : Nat) (newVs : List String)
    (qg : List Goal) (feQ : FEnv) : Com r (resRen r) (optionalCore fe acc sArgs left newVs qg feQ)
      (optionalCore (fe.ren r) acc sArgs left (newVs.map r) qg (feQ.ren r)) := by
  unfold optionalCore
  refine Com.bind Com.fresh fun bi => ?_
  let F : List QTerm × List QTerm × FEnv → List QTerm × List QTerm × FEnv :=
    fun b => ⟨b.1, b.2.1, b.2.2.ren r⟩
  refine Com.bind (f := F) ?_ fun b => ?_
  rotate_left
  · exact Com.bind (Com.newDef _ _) fun ex => Com.bind (Com.newDef _ _) fun opt => Com.pure _ rfl
  refine Com.forIn r F newVs ⟨[], [], fe⟩ fun v _ b => ?_
  refine Com.bind (com_varOf hr v) fun x => ?_
  have e : List.lookup (r v) (feQ.ren r) = List.lookup v feQ := lookup_ren hr.inj v feQ
  simp only [e]
  cases List.lookup v feQ with
  | none => exact Com.pure _ rfl
  | some f => dsimp only; split <;> exact Com.pure _ (by simp [F, stepMap, FEnv.ren])

theorem unionFlagged_ren (rs : List (List Goal × FEnv)) (vs : List String) :
    unionFlagged (rs.map (resRen r)) (vs.map r) = (unionFlagged rs vs).map r := by
  unfold unionFlagged
  refine filter_ren hr.inj _ _ (fun v => ?_) vs
  rw [List.any_map]; congr 1; funext p
  simp only [Function.comp, resRen, FEnv.ren, lookup_ren hr.inj]

theorem com_unionArgs (fe : FEnv) (flagged newVs : List String) (sArgs : List QTerm) :
    Com r (fun p => (p.1, p.2.ren r)) (unionArgs fe flagged newVs sArgs)
      (unionArgs (fe.ren r) (flagged.map r) (newVs.map r) sArgs) := by
  unfold unionArgs
  let F : FEnv × List QTerm → FEnv × List QTerm := fun b => ⟨b.1.ren r, b.2⟩
  refine Com.bind (f := F) ?_ fun b => ?_
  rotate_left
  · exact Com.pure _ rfl
  refine Com.forIn r F newVs ⟨fe, sArgs⟩ fun v _ b => ?_
  refine Com.bind (com_varOf hr v) fun x => ?_
  have e : List.lookup (r v) (fe.ren r) = List.lookup v fe := lookup_ren hr.inj v fe
  simp only [e, contains_ren hr.inj, has_ren hr.inj]
  split
  · cases List.lookup v fe with
    | none =>
      refine Com.bind Com.fresh fun y => ?_
      dsimp only [id]; split <;> exact Com.pure _ (by simp [F, stepMap, FEnv.ren])
    | some f => dsimp only; split <;> exact Com.pure _ (by simp [F, stepMap, FEnv.ren])
  · split <;> exact Com.pure _ (by simp [F, stepMap, FEnv.ren])

theorem com_unionHead (feR : FEnv) (flagged newVs : List String) (sArgs : List QTerm) :
    Com r id (unionHead feR flagged newVs sArgs) (unionHead (feR.ren r) (flagged.map r) (newVs.map r) sArgs) := by
  unfold unionHead
  refine Com.bind (f := id) (Com.forIn r id newVs _ fun v _ b => ?_) fun b => Com.pure _ rfl
  refine Com.bind (com_varOf hr v) fun x => ?_
  have e : List.lookup (r v) (feR.ren r) = List.lookup v feR := lookup_ren hr.inj v feR
  simp only [e, contains_ren hr.inj]
  split
  · cases List.lookup v feR <;> exact Com.pure _ rfl
  · exact Com.pure _ rfl

omit hr in
theorem filterFe_ren (p q : String × QTerm → Bool) (h : ∀ x, p (r x.1, x.2) = q x) (fe : FEnv) :
    (fe.ren r).filter p = FEnv.ren r (fe.filter q) := by
  unfold FEnv.ren; rw [List.filter_map]; congr 2; funext x; exact h x

theorem com_unionClauses (wrap : List Goal → List Goal) (d : Bool) (fe : FEnv) (acc : List Goal)
    (hd : List QTerm) (b : List Goal × FEnv) :
    Com r id (unionClauses wrap d fe acc hd b) (unionClauses wrap d (fe.ren r) acc hd (resRen r b)) := by
  unfold unionClauses
  have e : (if d = true then (resRen r b).2.filter fun p => (fe.ren r).has p.1 && !(p.2 == tt) else []) =
      FEnv.ren r (if d = true then b.2.filter fun p => fe.has p.1 && !(p.2 == tt) else []) := by
    split
    · exact filterFe_ren _ _ (fun x => by simp only [has_ren hr.inj]) b.2
    · rfl
  simp only [e]
  generalize (if d = true then b.2.filter fun p => fe.has p.1 && !(p.2 == tt) else [] : FEnv) = maybe
  refine Com.ite (by simp [FEnv.ren]) (Com.pure _ rfl) ?_
  refine Com.bind (com_envArgs hr b.2) fun l => Com.bind (Com.newDef _ _) fun j => Com.bind (com_withFresh maybe) fun ps => ?_
  rw [presence_ren]
  have := Com.mapM (r := r) (fun c : List (String × Nat) × List Goal => (subRen r c.1, c.2)) (id : List QTerm × List Goal → _)
    (k := fun c => do
      let args ← envArgsSub c.1 b.2
      return (hd, orderGoals (acc ++ wrap [callDef j args] ++ c.2)))
    (k' := fun c => do
      let args ← envArgsSub c.1 (b.2.ren r)
      return (hd, orderGoals (acc ++ wrap [callDef j args] ++ c.2)))
    (presence ps) fun c _ => Com.bind (com_envArgsSub hr c.1 b.2) fun x => Com.pure _ rfl
  rw [List.map_id_fun] at this
  exact this

theorem com_unionCore (wrap : List Goal → List Goal) (fe : FEnv) (acc : List Goal) (rs : List (List Goal × FEnv)) :
    Com r (resRen r) (unionCore wrap fe acc rs) (unionCore wrap (fe.ren r) acc (rs.map (resRen r))) := by
  unfold unionCore
  have e1 : ((rs.map (resRen r)).flatMap fun p => p.2.map (·.1)).eraseDups =
      ((rs.flatMap fun p => p.2.map (·.1)).eraseDups).map r := by
    rw [← eraseDups_ren hr.inj _ _ (Nat.le_refl _), List.flatMap_map, List.map_flatMap]
    congr 2; funext p; exact keys_ren r p.2
  simp only [e1]
  generalize (rs.flatMap fun p => p.2.map (·.1)).eraseDups = vs
  rw [unionFlagged_ren hr]
  generalize unionFlagged rs vs = flagged
  have e2 : ((vs.map r).any fun v => (fe.ren r).has v && (flagged.map r).contains v) =
      vs.any fun v => fe.has v && flagged.contains v := by
    rw [List.any_map]; congr 1; funext v; simp only [Function.comp, has_ren hr.inj, contains_ren hr.inj]
  rw [e2]
  generalize (vs.any fun v => fe.has v && flagged.contains v) = d
  have e3 : (if d = true then (vs.map r).filter fun v => !(fe.ren r).has v else vs.map r) =
      (if d = true then vs.filter fun v => !fe.has v else vs).map r := by
    split
    · exact filter_ren hr.inj _ _ (fun v => by simp only [has_ren hr.inj]) vs
    · rfl
  rw [e3]
  generalize (if d = true then vs.filter fun v => !fe.has v else vs) = newVs
  have rest : ∀ sArgs : List QTerm, Com r (resRen r)
      (do let p ← unionArgs fe flagged newVs sArgs
          let cls ← ForIn.forIn rs ([] : List (List QTerm × List Goal)) fun b cls => do
            let hd ← unionHead b.2 flagged newVs sArgs
            let c ← unionClauses wrap d fe acc hd b
            pure (ForInStep.yield (cls ++ c))
          let j ← newDef cls p.1.length
          pure ((if d = true then [] else acc) ++ [callDef j p.1], p.2))
      (do let p ← unionArgs (fe.ren r) (flagged.map r) (newVs.map r) sArgs
          let cls ← ForIn.forIn (rs.map (resRen r)) ([] : List (List QTerm × List Goal)) fun b cls => do
            let hd ← unionHead b.2 (flagged.map r) (newVs.map r) sArgs
            let c ← unionClauses wrap d (fe.ren r) acc hd b
            pure (ForInStep.yield (cls ++ c))
          let j ← newDef cls p.1.length
          pure ((if d = true then [] else acc) ++ [callDef j p.1], p.2)) := fun sArgs => by
    refine Com.bind (com_unionArgs hr fe flagged newVs sArgs) fun p => ?_
    refine Com.bind (f := id) (Com.forIn (resRen r) id rs [] fun b _ cls => ?_) fun cls =>
      Com.bind (Com.newDef _ _) fun j => Com.pure _ rfl
    exact Com.bind (com_unionHead hr b.2 flagged newVs sArgs) fun hd =>
      Com.bind (com_unionClauses hr wrap d fe acc hd b) fun c => Com.pure _ rfl
  cases d with
  | true => exact Com.bind (com_envArgs hr fe) fun l => rest l
  | false => exact Com.bind (f := id) (Com.pure _ rfl) fun l => rest l

theorem com_joinLeft (fe : FEnv) (left : Goal) (q : List Goal × FEnv) :
    Com r (resRen r) (joinLeft fe left q) (joinLeft (fe.ren r) left (resRen r q)) := by
  have h1 : (resRen r q).2.all (fun p => p.2 == tt || !(fe.ren r).has p.1) = q.2.all fun p => p.2 == tt || !fe.has p.1 := by
    simp only [resRen, FEnv.ren, List.all_map]
    congr 1; funext p
    have := has_ren hr.inj fe p.1
    simp only [FEnv.ren] at this
    simp only [Function.comp, this]
  have h2 : (resRen r q).2.filter (fun p => !(fe.ren r).has p.1) = FEnv.ren r (q.2.filter fun p => !fe.has p.1) :=
    filterFe_ren _ _ (fun x => by simp only [has_ren hr.inj]) q.2
  unfold joinLeft
  rw [h1, h2]
  refine Com.ite Iff.rfl (Com.pure _ ?_) (com_unionCore hr id fe [left] [q])
  simp only [resRen, ren_append]
end leaves

end Metastrudel.Frontend.Sparql
