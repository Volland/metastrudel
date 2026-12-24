import Metastrudel.Frontend.Sparql.SemGroup
import Metastrudel.Frontend.Sparql.SemDefs
import Metastrudel.Frontend.Order

/-!
# A translated SPARQL query has the rows of the reference

Task 4.1 (add-query-frontends-proofs), the last step. The entry clause gives each projected
column beside its flag, so an answer of the entry predicate is a row (`decodeRow`). With the
meaning of a group (`translator_sem`) and the perfect model of the program (`query_model`), the
answers of the translated program are the rows of `Sparql.Ref` on the RDF projection.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref
open Metastrudel.Query (Goal Slot Clause)

/-- The row an answer of the entry predicate stands for: each column comes after its flag. -/
def decodeRow : List Term → ResultRow
  | f :: x :: rest => (if f = .val (.bool true) then some x else none) :: decodeRow rest
  | _ => []

variable {env : Env} {V : List Element} {D : Den} {F : List PDef} {c : Ctx} {classes : List Id}

theorem decode_cell (o : Option Term) (rest : List Term) :
    decodeRow (.val (.bool o.isSome) :: o.getD filler :: rest) = o :: decodeRow rest := by
  cases o <;> simp [decodeRow]

/-- The entry's arguments hold the row of the solution. -/
theorem decode_cols {w : W} {fe : FEnv} {ρ : Nat → Term} {μ : Sol} (r : Rep w fe ρ μ) : ∀ (l : List String) (k : Nat),
    (∀ v ∈ l, ∃ x, Named w v x) →
    decodeRow ((((l.zipIdx k).flatMap (colOf w.s fe)).map (·.2)).map (tval ρ)) = l.map fun v => List.lookup v μ
  | [], _, _ => rfl
  | v :: l, k, h => by
    have ih := decode_cols r l (k + 1) fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.map_append, List.map_cons, ← ih]
    unfold colOf
    cases e : List.lookup v fe with
    | some f =>
      obtain ⟨x, n, hx, hf⟩ := r.ent v f e
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, n.val, hf]
      rw [show tval ρ (.var x) = hold μ v from hx]
      exact decode_cell _ _
    | none =>
      have : at_ μ v = none := r.out v (by
        cases hh : fe.has v with
        | false => rfl
        | true => obtain ⟨f, hf⟩ := has_lookup hh; rw [e] at hf; cases hf)
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, ff, tval]
      rw [show List.lookup v μ = none from this]
      simp [decodeRow]

theorem cols_len (s : TS) (fe : FEnv) : ∀ (l : List String) (k : Nat), (((l.zipIdx k).flatMap (colOf s fe)).map (·.2)).length = 2 * l.length
  | [], _ => rfl
  | v :: l, k => by
    have ih := cols_len s fe l (k + 1)
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.length_append, ih, List.length_cons]
    unfold colOf
    split <;> simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] <;> omega

theorem cols_arg {w : W} {fe : FEnv} (h : FeOk w fe) (l : List (String × Nat)) :
    ∀ t ∈ (l.flatMap (colOf w.s fe)).map (·.2), Arg t := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨⟨v, i⟩, _, hp⟩ := List.mem_flatMap.mp hp
  unfold colOf at hp
  split at hp <;> rename_i e <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;> rcases hp with rfl | rfl
  · obtain ⟨_, _, e | ⟨b, e, _⟩⟩ := h.look e <;> rw [e] <;> trivial
  all_goals trivial

/-- The run of a query, with the entry predicate last and what it holds of. -/
theorem query_sem (hD : DefEq V D F) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V env c) (q : Sparql.Query)
    (ho : AbsOk [] (patG q.where_)) (nm : NmG env.nt classes false q.where_) :
    Run env (W.mk {} (fun _ => .real) (fun _ => []))
      (do let r ← trElts (fuelOf q) [] [] q.where_
          let a ← entryOf q r.2
          let _ ← newDef [(a.1, orderGoals r.1)] a.1.length
          get : TM TS) fun w s => s = w.s ∧ ∃ j, w.s.defs.size = j + 1 ∧
      (w.s.defs.toList <+: F → ∀ sc, ScOk V c classes false sc →
        (∀ ts, D (ph j) sc ts → ts.length = 2 * (projected q).length ∧
          ∃ μ ∈ evalGroup (evalFuel q) c (Metastrudel.Frontend.triples V sc classes) q.where_, decodeRow ts = (projected q).map fun v => List.lookup v μ) ∧
        ∀ μ ∈ evalGroup (evalFuel q) c (Metastrudel.Frontend.triples V sc classes) q.where_,
          ∃ ts, D (ph j) sc ts ∧ decodeRow ts = (projected q).map fun v => List.lookup v μ) := by
  have ha := (translator_sem (classes := classes) hD hf hc (fuelOf q)).2.2.alone
  refine Run.bind (ha _ q.where_ [] false start_ok (Nat.le_refl _) ho nm) fun w1 r h1 _ ⟨t, sem⟩ => ?_
  refine Run.bind (Run.entry h1 q r.2) fun w2 a h2 le2 ha => ?_
  refine Run.bind (Q := fun w3 _ => w3.s.defs.size = w2.s.defs.size + 1 ∧
      w3.s.defs[w2.s.defs.size]? = some ⟨[(a.1, orderGoals r.1)], a.1.length⟩ ∧ W.Le w2 w3) ?_
    fun w3 _ h3 _ ⟨sz, hd, le3⟩ => ⟨w3.U, w3.Sg, h3, W.Le.refl _, rfl, _, sz, fun hF sc hsc => ?_⟩
  · obtain ⟨U, Sg, o, l, _⟩ := Run.newDef (env := env) h2 (entrySig (projected q).length) (entrySig_wf _) [(a.1, orderGoals r.1)] a.1.length fun c hc => by
      rw [List.mem_singleton] at hc; subst hc
      dsimp only
      rw [ha.1]
      exact entry_clause h2 (t.gr.le h1 h2 le2) _ ha.2
    refine ⟨U, Sg, o, l, ?_, ?_, l⟩
    · show (w2.s.defs.push _).size = _; rw [Array.size_push]
    · show (w2.s.defs.push _)[w2.s.defs.size]? = _; simp
  · have hF : w3.s.defs.toList <+: F := hF
    have gs := (sem ((le2.trans le3).grows.defs.trans hF) sc hsc (evalFuel q) (Nat.le_max_right _ _)).le le2
    have hj : F[w2.s.defs.size]? = some ⟨[(a.1, orderGoals r.1)], a.1.length⟩ := by
      obtain ⟨l, rfl⟩ := hF
      have hd' : w3.s.defs.toList[w2.s.defs.size]? = some ⟨[(a.1, orderGoals r.1)], a.1.length⟩ := by rw [Array.getElem?_toList]; exact hd
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd').1]; exact hd'
    have args : ∀ t ∈ a.1, Arg t := by rw [ha.1]; exact cols_arg (t.gr.le h1 h2 le2).eo _
    have len : a.1.length = 2 * (projected q).length := by
      rw [ha.1]; exact cols_len _ _ _ _
    have eq := hD _ _ hj sc
    simp only [List.mem_singleton, exists_eq_left, Derives, gsatL_order] at eq
    refine ⟨fun ts h => ?_, fun μ hm => ?_⟩
    · obtain ⟨_, ρ, sat, av⟩ := (eq ts).mp h
      obtain ⟨μ, hm, rep⟩ := gs.sound ρ sat
      rw [arg_vals args] at av; subst av
      refine ⟨by rw [List.length_map, len], μ, hm, ?_⟩
      rw [ha.1]; exact decode_cols rep _ _ ha.2
    · obtain ⟨ρ, sat, rep⟩ := gs.compl μ hm
      refine ⟨a.1.map (tval ρ), (eq _).mpr ⟨hsc.ctx, ρ, sat, (arg_vals args _).mpr rfl⟩, ?_⟩
      rw [ha.1]; exact decode_cols rep _ _ ha.2

/-! ## The answers of a goal that reads one predicate -/

section
open AdomProof FuelProof PerfProof SatProof

/-- The goal that reads the predicate `p` with `n` arguments. -/
def readGoal (home p : Id) (n : Nat) : DClause :=
  ⟨p, (List.range n).map DTerm.var, [.call p ((List.range n).map DTerm.var)], home⟩

theorem demandClose_sub (P : List DClause) (keep : Scope → Bool) (vars : List Scope) : ∀ (n : Nat) (Ds : List (Scope × Id)),
    ∀ d ∈ Ds, d ∈ demandClose P keep vars n Ds
  | 0, _, _, h => h
  | n + 1, Ds, d, h => by
    unfold demandClose
    dsimp only
    split
    · exact h
    · exact demandClose_sub P keep vars n _ d (List.mem_eraseDups.mpr (List.mem_append_left _ h))

theorem range_get {s : Scope} {ρ : Nat → Term} : ∀ l : List Nat, (l.map DTerm.var).mapM (·.get s (tot ρ)) = some (l.map ρ)
  | [] => rfl
  | i :: l => by
    rw [List.map_cons, List.mapM_cons, range_get l]; rfl

theorem range_map (ts : List Term) : (List.range ts.length).map (fun i => ts.getD i default) = ts := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Its answers are the tuples of that length the perfect model holds of `p`. -/
theorem mem_answers_read {P : List DClause} {g : Graph} {a : AsOf} {I : FactSet} (hR : Runs P) (hI : IsPerfect P g a I)
    {s : Scope} (hs : isContextB (view g a) s = true) (home : Id) {p : Id} (hp : p ≠ Eval.Builtin.of) (n : Nat) (ts : List Term) :
    ts ∈ answers P g a s (readGoal home p n) ↔ ts.length = n ∧ (s, p, ts) ∈ I := by
  have hd : (s, p) ∈ demanded P g a s (readGoal home p n) := by
    unfold demanded
    refine demandClose_sub _ _ _ _ _ _ (List.mem_eraseDups.mpr ?_)
    simp [readGoal, Lit.demandsL, Lit.demands, hp]
  have hM := answers_demand P g a s (readGoal home p n) I hR.arity hs hI s p hd
  unfold answers
  rw [ite_eq_left hs]
  dsimp only
  generalize hMe : naive P g a (demanded P g a s (readGoal home p n)) = M at hM ⊢
  have hin : FactsIn (adom P (view g a)) M := by
    rw [← hMe]
    exact naiveWith_ok P g a _ _ (setup_el P g a) (fun _ h => h) (setup_Ds P g a _ (demanded_ctx P g a s _ hs)) (setup_P P g a)
  have hE : EOK (adom P (view g a)) (Metastrudel.Datalog.Env.mk (view g a) (adom P (view g a)) M M) :=
    ⟨vok_of_el (setup_el P g a), fun _ h => h, fun f hf => (hin f hf).2, fun f hf => (hin f hf).2⟩
  have hsc : ScopeOK (adom P (view g a)) s := setup_Ds P g a [(s, p)] (by simpa using hs) (s, p) (by simp)
  have hb : Lit.okAfterL [] (readGoal home p n).body = some (((List.range n).map DTerm.var).flatMap DTerm.vars) := by
    simp [readGoal, Lit.okAfterL, Lit.okAfter, hp]
  have hcs : ∀ u ∈ Lit.constsL (readGoal home p n).body, u ∈ adom P (view g a) := by
    intro u hu
    simp only [readGoal, Lit.constsL, Lit.consts, List.append_nil, List.mem_flatMap, List.mem_map] at hu
    obtain ⟨_, ⟨_, _, rfl⟩, hu⟩ := hu
    simp [DTerm.consts] at hu
  have key := mem_evalClause (E := Metastrudel.Datalog.Env.mk (view g a) (adom P (view g a)) M M) hE hsc hcs hb (fun i hi => hi) ts
  unfold normTuples
  rw [List.mem_eraseDups, List.mem_mergeSort, key]
  simp only [readGoal, Lit.SatL, Lit.Sat, ite_eq_right hp, and_true, range_get, Option.some.injEq]
  constructor
  · rintro ⟨ρ, ⟨us, hu, e⟩, rfl⟩
    subst e
    exact ⟨by simp, (hM _).mp hu⟩
  · rintro ⟨rfl, h⟩
    exact ⟨fun i => ts.getD i default, ⟨ts, (hM _).mpr h, range_map ts⟩, range_map ts⟩

end

/-! ## The program -/

/-- What a loop that never stops early keeps, whatever the state. -/
theorem forIn_keeps {α β : Type} (f : α → β → TM (ForInStep β)) (I : List α → β → Prop)
    (step : ∀ d x b env s, I d b → ∃ b', (((f x b).run env).run s).1 = .yield b' ∧ I (d ++ [x]) b') :
    ∀ (xs d : List α) (b : β) (env : Env) (s : TS), I d b → I (d ++ xs) (((forIn xs b f).run env).run s).1
  | [], d, b, env, s, h => by rw [List.append_nil]; exact h
  | x :: xs, d, b, env, s, h => by
    obtain ⟨b', e, h'⟩ := step d x b env s h
    rw [List.forIn_cons, run_bind, e, show d ++ x :: xs = (d ++ [x]) ++ xs by simp]
    exact forIn_keeps f I step xs _ b' env _ h'

theorem entry_cols (env : Env) (fe : FEnv) (q : Sparql.Query) (s : TS) :
    (((entryOf q fe).run env).run s).1.2.length = (projected q).length := by
  unfold entryOf
  rw [run_bind]
  refine forIn_keeps _ (fun d (r : List QTerm × List (Name × Nat)) => r.2.length = d.length) ?_ (projected q) [] ([], []) env s rfl
  intro d v b env s h
  dsimp only
  rw [run_bind]
  cases List.lookup v fe <;> exact ⟨_, rfl, by simp [h]⟩

/-- The heads of the program are hashed ids. -/
theorem program_near (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef) (hn : NoClash H h defs.toList) (home : Id) :
    ∀ dc ∈ lowered home (nameDefs H h display defs).1, Near dc.head := by
  intro dc hdc
  obtain ⟨c, hc, hl⟩ := mem_lowered.mp hdc
  obtain ⟨x, hx, ab, _, rfl⟩ := (mem_program H h display defs hn c).mp hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨_, _, _, e, _⟩ := named_get H h _ _ j x hj
  rw [(lower_parts hl).1]
  show Near x.1
  rw [e]; exact auxPred_near _ _ _ _

/-- What the reference reads of the view: the names of the query, the supertypes and the RDF
projection of the scope. -/
def refCtx (env : Env) (V : List Element) (s : Scope) (classes : List Id) : Ctx :=
  { nt := env.nt, supers := PS.supers V, ds := rdfProj V s classes }

/-- Every member Context of the scope has the derived type `meta.context`. It fails only when the
declared type of a Context is a refined atom type whose refinement the Context does not meet. -/
def ContextsTyped (V : List Element) (s : Scope) : Prop :=
  ∀ x, PS.isContext V x = true → Metastrudel.inScope V s x = true → ofBV V s (.ref x) metaContext = true

/-- The answers of a compiled query over a view, each decoded as a row. -/
def compiledRows (h : Id) (c : Compiled) (g : Graph) (a : AsOf) (s : Scope) : List ResultRow :=
  (answers (lowered h c.program.clauses) g a s (readGoal h c.entry (2 * c.shape.columns.length))).map decodeRow

-- @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: proof}
/-- **A translated SPARQL query has the rows of the reference.** The answers of the translated
program over a view, in a scope, are as a set the rows of `Sparql.Ref` on the RDF projection of
that scope. The query is well designed, its names resolve and no `GRAPH` is inside another
(`NmG`); no two different definitions share a hashed id. -/
theorem sparql_translate_sound (H : Bytes → Bytes) (h : Id) (env : Env) (q : Sparql.Query) (cq : Compiled) (classes : List Id)
    (hw : WellDesigned (patG q.where_)) (nm : NmG env.nt classes false q.where_) (hn : NoClash H h (queryDefs env q))
    (hc : translate H h env q = .ok cq) (g : Graph) (a : AsOf) (s : Scope) (hs : isContextB (view g a) s = true)
    (ht : ContextsTyped (view g a) s) :
    ∀ row, row ∈ compiledRows h cq g a s ↔ row ∈ evalRows (refCtx env (view g a) s classes) q := by
  unfold translate at hc
  simp only [run_bind, run_get, run_pure] at hc
  split at hc
  · cases hc
  · cases hc
    generalize hdefs : (TS.defs _ : Array PDef) = defs at *
    have e : defs.toList = queryDefs env q := by
      unfold queryDefs; simp only [run_bind, run_get]; rw [← hdefs]
    generalize (TS.display _ : List (Nat × String)) = display at *
    obtain ⟨I, hI, hD⟩ := query_model H h display env q defs e hw.2 hn g a
    have hn' : NoClash H h defs.toList := e ▸ hn
    have hR := program_runs H h display defs hn' (e ▸ query_defsFine env q hw.2) h
    have hf : ∀ s ts, ¬ denIds (nameDefs H h display defs).2.1 I Eval.Builtin.fail s ts := fun s ts hh => by
      have hb : isBuiltin Eval.Builtin.fail := by unfold isBuiltin; decide
      simp only [denIds, subId_small _ hb] at hh
      obtain ⟨_, dc, hdc, hh, _⟩ := (perfect_eq hR hI s _ ts).mp hh
      exact near_not_builtin (hh ▸ program_near H h display defs hn' h dc hdc) hb
    obtain ⟨U, Sg, _, _, hw0, j, hj, sem⟩ := query_sem (classes := classes) hD hf
      (c := refCtx env (view g a) s classes) ⟨rfl, fun _ => rfl⟩ q hw.2 nm
    simp only [run_bind, run_get] at hj sem
    rw [hdefs] at hj sem
    obtain ⟨to, from_⟩ := sem (List.prefix_refl _) s ⟨hs, fun _ => rfl, fun _ => ht⟩
    have hent := nameDefs_entry H h display defs hj
    have hnear : Near ((nameDefs H h display defs).2.1.back?.getD 0) := by
      have hm := List.mem_of_getElem? hent
      generalize (nameDefs H h display defs).2.1.back?.getD 0 = y at hm
      rw [nameDefs_eq, (named_fold H h display defs.toList [] #[] []).1] at hm
      obtain ⟨x, hx, e⟩ := List.mem_map.mp (by simpa using hm : y ∈ (namedFrom H h #[] defs.toList).map (·.1))
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨_, _, _, ex, _⟩ := named_get H h _ _ i x hi
      rw [← e, ex]; exact auxPred_near _ _ _ _
    have hden : ∀ ts, denIds (nameDefs H h display defs).2.1 I (ph j) s ts ↔ (s, (nameDefs H h display defs).2.1.back?.getD 0, ts) ∈ I := fun ts => by
      simp only [denIds, subId_ph _ hent]
    have hof : (nameDefs H h display defs).2.1.back?.getD 0 ≠ Eval.Builtin.of := fun e => by
      refine near_not_builtin hnear ?_; rw [e]; unfold isBuiltin; decide
    intro row
    unfold compiledRows evalRows evalUnmodified
    simp only [List.mem_map, entry_cols]
    constructor
    · rintro ⟨ts, hts, rfl⟩
      obtain ⟨_, hi⟩ := (mem_answers_read hR hI hs h hof _ ts).mp hts
      obtain ⟨_, μ, hm, e⟩ := to ts ((hden ts).mpr hi)
      exact ⟨μ, hm, e.symm⟩
    · rintro ⟨μ, hm, rfl⟩
      obtain ⟨ts, hts, e⟩ := from_ μ hm
      exact ⟨ts, (mem_answers_read hR hI hs h hof _ ts).mpr ⟨(to ts hts).1, (hden ts).mp hts⟩, e⟩

end Metastrudel.Frontend.Sparql
