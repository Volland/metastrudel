import Metastrudel.Frontend.Sparql.GuardName

/-!
# A translated query is guarded

`add-query-frontends-proofs` 1.4, the statement for whole queries. In every clause of a
translation, a filler that stands for an unbound variable reaches a Match, a typing atom, a
comparison or a real position of a Call only with its flag tested; the entry predicate gives each
column beside its flag.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Query (Goal Slot Clause)

variable {env : Env}

/-- The layout of the entry predicate with `n` columns: each column's flag, then the column. -/
def entrySig (n : Nat) : Sig := (List.range n).flatMap fun i => [.flag i, .opt i]

def colOf (s : TS) (fe : FEnv) (p : String × Nat) : List (Pos × QTerm) :=
  match List.lookup p.1 fe with
  | some f => [(.flag p.2, f), (.opt p.2, .var (valOf s p.1))]
  | none => [(.flag p.2, ff), (.opt p.2, ff)]

theorem cols_fst (s : TS) (fe : FEnv) : ∀ (l : List String) (k : Nat),
    ((l.zipIdx k).flatMap (colOf s fe)).map (·.1) = (List.range' k l.length).flatMap fun i => [.flag i, .opt i]
  | [], k => by simp
  | v :: l, k => by
    have := cols_fst s fe l (k + 1)
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, this, List.length_cons, List.range'_succ, List.flatMap_cons]
    congr 1
    unfold colOf; split <;> rfl

theorem Run.entry {w : W} (hw : w.Ok) (q : Sparql.Query) (fe : FEnv) : Run env w (entryOf q fe) fun w1 r =>
    r.1 = ((projected q).zipIdx.flatMap (colOf w1.s fe)).map (·.2) ∧ ∀ v ∈ projected q, ∃ x, Named w1 v x := by
  unfold entryOf
  refine Run.bind (Q := fun w1 (r : List QTerm × List (Name × Nat)) =>
    r.1 = ((projected q).zipIdx.flatMap (colOf w1.s fe)).map (·.2) ∧ ∀ v ∈ projected q, ∃ x, Named w1 v x) ?_
    fun w1 r h1 _ h => Run.pure h1 _ h
  refine Run.forIn _ (fun d w1 (r : List QTerm × List (Name × Nat)) =>
    r.1 = (d.zipIdx.flatMap (colOf w1.s fe)).map (·.2) ∧ ∀ v ∈ d, ∃ x, Named w1 v x) (projected q) [] w ([], []) hw ⟨rfl, by simp⟩ ?_
  intro w1 d v r h1 _ _ hi
  refine Run.bind (Run.varOf h1 v) fun w2 x h2 le2 n => ?_
  have old : d.zipIdx.flatMap (colOf w1.s fe) = d.zipIdx.flatMap (colOf w2.s fe) := by
    have : ∀ l : List (String × Nat), (∀ p ∈ l, p.1 ∈ d) → l.flatMap (colOf w1.s fe) = l.flatMap (colOf w2.s fe) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p l ih =>
        intro h
        obtain ⟨y, m⟩ := hi.2 p.1 (h p (by simp))
        rw [List.flatMap_cons, List.flatMap_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
        have : colOf w1.s fe p = colOf w2.s fe p := by unfold colOf; rw [m.val, (m.le le2).val]
        rw [this]
    exact this _ fun p hp => (List.mem_zipIdx hp).2.2 ▸ List.getElem_mem _
  have all : ∀ u ∈ d ++ [v], ∃ y, Named w2 u y := fun u hu => by
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨y, m⟩ := hi.2 u hu; exact ⟨y, m.le le2⟩
    · simp at hu; subst hu; exact ⟨x, n⟩
  have new : ∀ a : List QTerm, a = (colOf w2.s fe (v, d.length)).map (·.2) →
      r.1 ++ a = ((d ++ [v]).zipIdx.flatMap (colOf w2.s fe)).map (·.2) := fun a ha => by
    rw [hi.1, old, ha, List.zipIdx_append]; simp
  cases l : List.lookup v fe with
  | some f => exact Run.pure h2 _ ⟨_, rfl, new _ (by simp [colOf, l, n.val]), all⟩
  | none => exact Run.pure h2 _ ⟨_, rfl, new _ (by simp [colOf, l]), all⟩

theorem entrySig_eq (n : Nat) : entrySig n = (List.range' 0 n).flatMap fun i => [.flag i, .opt i] := by
  unfold entrySig; rw [List.range_eq_range']

theorem entrySig_wf (n : Nat) : (entrySig n).Wf := by
  intro l hl
  unfold entrySig at hl ⊢
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Pos.opt.injEq] at hl ⊢
  obtain ⟨i, hi, rfl⟩ := hl
  exact ⟨l, hi, rfl⟩

/-- The clause of the entry predicate keeps its layout. -/
theorem entry_clause {w : W} (hw : w.Ok) {goals : List Goal} {fe : FEnv} (g : GR w [] goals fe) (vs : List String)
    (hn : ∀ v ∈ vs, ∃ x, Named w v x) :
    ClauseG w.sig (entrySig vs.length) ((vs.zipIdx.flatMap (colOf w.s fe)).map (·.2)) (orderGoals goals) := by
  have e1 : entrySig vs.length = (vs.zipIdx.flatMap (colOf w.s fe)).map (·.1) := by rw [entrySig_eq, cols_fst]
  rw [e1]
  refine ⟨kap w fe, by simp, fun z hz => ?_, g.nilOn.order⟩
  rw [zip_fs] at hz ⊢
  obtain ⟨⟨v, i⟩, hp, hz⟩ := List.mem_flatMap.mp hz
  have look : ∀ {u : String} {j : Nat}, (u, j) ∈ vs.zipIdx → vs[j]? = some u := fun h => List.mk_mem_zipIdx_iff_getElem?.mp h
  have hv := look hp
  -- the flag of column `i` is the one beside it
  have flagOf : ∀ t', (Pos.flag i, t') ∈ vs.zipIdx.flatMap (colOf w.s fe) → t' = (List.lookup v fe).getD ff := by
    intro t' ht'
    obtain ⟨⟨u, j⟩, hq, ht'⟩ := List.mem_flatMap.mp ht'
    have hu := look hq
    unfold colOf at ht'
    split at ht' <;> rename_i hl <;> simp only [List.mem_cons, Prod.mk.injEq, Pos.flag.injEq, reduceCtorEq, false_and,
      List.not_mem_nil, or_false] at ht' <;> obtain ⟨rfl, rfl⟩ := ht' <;> dsimp only at hl <;> rw [hv] at hu <;> cases hu <;> rw [hl] <;> rfl
  obtain ⟨x, n⟩ := hn v (List.mem_of_getElem? hv)
  unfold colOf at hz
  split at hz
  · rename_i f l
    dsimp only at l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · obtain ⟨_, _, e | ⟨b, e, k⟩⟩ := g.eo.look l
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨b, e, kap_fr k⟩)
    · intro t' ht'
      have := flagOf t' ht'
      rw [l] at this
      simp only [Option.getD_some] at this; subst this
      rw [n.val]
      obtain ⟨_, _, e | ⟨b, e, k⟩⟩ := g.eo.look l
      · subst e; exact Or.inl ⟨rfl, Or.inl (kap_tt hw n l)⟩
      · subst e; exact Or.inr (Or.inr ⟨b, x, rfl, rfl, kap_opt hw n l, (g.cov v b x l n).order⟩)
  · rename_i l
    dsimp only at l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · intro t' ht'
      have := flagOf t' ht'
      rw [l] at this
      exact Or.inr (Or.inl this)

/-- The definitions a query translates to, its entry last. -/
def queryDefs (env : Env) (q : Sparql.Query) : List PDef :=
  ((do let r ← trElts (fuelOf q) [] [] [] q.where_
       let a ← entryOf q r.2
       let _ ← newDef [(a.1, orderGoals r.1)] a.1.length
       get : TM TS).run env |>.run {}).1.defs.toList

theorem start_ok : (W.mk {} (fun _ => .real) (fun _ => [])).Ok :=
  by
  refine ⟨by simp [TableOk], fun v x h => ?_, fun v v' x h => ?_, fun j d h => ?_⟩
  · simp [Named] at h
  · simp [Named] at h
  · simp at h

/-- The definitions of a query, guarded, with the entry last. -/
theorem query_guard (env : Env) (q : Sparql.Query) (ho : AbsOk [] (patG q.where_)) :
    Run env (W.mk {} (fun _ => .real) (fun _ => []))
      (do let r ← trElts (fuelOf q) [] [] [] q.where_
          let a ← entryOf q r.2
          let _ ← newDef [(a.1, orderGoals r.1)] a.1.length
          get : TM TS) fun w s => s = w.s ∧ ∃ j, w.s.defs.size = j + 1 ∧ Def w j (entrySig (projected q).length) := by
  refine Run.bind ((translator_guard env (fuelOf q)).2.2.alone start_ok [] (Nat.le_refl _) ho) fun w1 r h1 _ t => ?_
  refine Run.bind (Run.entry h1 q r.2) fun w2 a h2 le2 ha => ?_
  refine Run.bind (Q := fun w3 _ => ∃ j, w3.s.defs.size = j + 1 ∧ Def w3 j (entrySig (projected q).length)) ?_
    fun w3 _ h3 _ h => ⟨w3.U, w3.Sg, h3, W.Le.refl _, rfl, h⟩
  have := Run.newDef (env := env) h2 (entrySig (projected q).length) (entrySig_wf _) [(a.1, orderGoals r.1)] a.1.length fun c hc => by
    rw [List.mem_singleton] at hc; subst hc
    dsimp only
    rw [ha.1]
    exact entry_clause h2 (t.gr.le h1 h2 le2) _ ha.2
  obtain ⟨U, Sg, o, l, d⟩ := this
  exact ⟨U, Sg, o, l, _, by show (w2.s.defs.push _).size = _; rw [Array.size_push]; rfl, d⟩

theorem nameDefs_entry (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef) {j : Nat} (hj : defs.size = j + 1) :
    (nameDefs H h display defs).2.1.toList[j]? = some ((nameDefs H h display defs).2.1.back?.getD 0) := by
  have hl : (nameDefs H h display defs).2.1.size = j + 1 := by
    rw [← Array.length_toList, nameDefs_eq, (named_fold H h _ _ [] #[] []).1]; simp [named_length, hj]
  generalize (nameDefs H h display defs).2.1 = ids at hl
  rw [Array.getElem?_toList, Array.back?_eq_getElem?, hl, Nat.add_sub_cancel, Array.getElem?_eq_getElem (by omega)]
  rfl

-- @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks]] {level: proof}
/-- **Every use of a maybe-unbound variable is guarded.** The program of a translated query has
layouts all its clauses keep, and the entry gives each projected column beside its flag. The query
passes the checker's test on maybe-unbound variables, and no two different definitions of it share
a hashed id. -/
theorem translate_guarded (H : Bytes → Bytes) (h : Id) (env : Env) (q : Sparql.Query) (c : Compiled)
    (hw : WellDesigned (patG q.where_)) (hn : NoClash H h (queryDefs env q)) (hc : translate H h env q = .ok c) :
    ∃ S, S c.entry (entrySig (projected q).length) ∧ GuardedBy S c.program.clauses := by
  obtain ⟨U, Sg, ok, _, _, j, hj, d⟩ := query_guard env q hw.2
  unfold queryDefs at hn
  unfold translate at hc
  simp only [run_bind, run_get, run_pure] at hc hn ok d hj
  split at hc
  · cases hc
  · cases hc
    refine ⟨_, ?_, nameDefs_guarded H h _ ok hn⟩
    exact Or.inl ⟨j, nameDefs_entry H h _ _ hj, d⟩

end Metastrudel.Frontend.Sparql
