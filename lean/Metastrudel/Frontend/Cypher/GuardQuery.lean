import Metastrudel.Frontend.Cypher.GuardClause
import Metastrudel.Frontend.Cypher.Rename

/-!
# A translated Cypher query is guarded

`add-query-frontends-proofs` 2.1, the statement for whole queries: in every clause of a
translation, a filler that stands for `null` reaches a Match, a typing atom, a comparison or a real
position of a Call only with its flag tested, and the entry gives each column beside its flag.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)

variable {env : Sparql.Env}

theorem entryArgs_guard {w : W} (hw : w.Ok) (fe : FEnv) (keys : List String) : Run env w (entryArgs fe keys) fun w1 r =>
    r.1 = (keys.zipIdx.flatMap (colOf w1.s fe)).map (·.2) ∧ ∀ v ∈ keys, ∃ x, Named w1 v x := by
  unfold entryArgs
  refine Run.bind (Q := fun w1 (r : List QTerm × List Nat) =>
    r.1 = (keys.zipIdx.flatMap (colOf w1.s fe)).map (·.2) ∧ ∀ v ∈ keys, ∃ x, Named w1 v x) ?_
    fun w1 r h1 _ h => Run.pure h1 _ h
  refine Run.forIn _ (fun d w1 (r : List QTerm × List Nat) =>
    r.1 = (d.zipIdx.flatMap (colOf w1.s fe)).map (·.2) ∧ ∀ v ∈ d, ∃ x, Named w1 v x) keys [] w ([], []) hw ⟨rfl, by simp⟩ ?_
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

/-- A part of the query is a clause that keeps the layout of its columns. -/
theorem single_guard {w : W} (hw : w.Ok) (p : Single) (hd : WellDesigned (patOfSingle p)) (ha : AnonApart p) :
    Run env w (trSingle p) fun w1 r => ClauseG w1.sig (entrySig r.2.2.1.length) r.1 r.2.1 := by
  unfold trSingle
  refine Run.bind (body_guard hw p hd ha) fun w1 q h1 _ g => ?_
  refine Run.bind (entryArgs_guard h1 q.2 _) fun w2 a h2 le2 e => Run.pure h2 _ ?_
  have := entry_clause h2 (g.le h1 h2 le2) _ e.2
  rw [← e.1, List.length_map] at this
  exact this

/-- The parts of a query, translated. -/
def partsOf (env : Sparql.Env) (q : Query) : List (List QTerm × List Goal × List Col × List Nat) :=
  ((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}).1

/-- The number of columns: that of the first part. -/
def widthOf (env : Sparql.Env) (q : Query) : Nat := ((partsOf env q).head?.map (·.2.2.1.length)).getD 0

/-- Every part of a `UNION` has as many columns as the first. -/
def SameWidth (env : Sparql.Env) (q : Query) : Prop := ∀ r ∈ partsOf env q, r.2.2.1.length = widthOf env q

instance (env : Sparql.Env) (q : Query) : Decidable (SameWidth env q) := by unfold SameWidth; infer_instance

/-- The definitions a query translates to, its entry last. -/
def queryDefs (env : Sparql.Env) (q : Query) : List PDef :=
  let a := (((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}
  let cls := a.1.map fun r => (r.1, r.2.1)
  (a.2.defs.push ⟨cls, (cls.head?.map (·.1.length)).getD 0⟩).toList

/-- What the checker ensures for a part. -/
def PartOk (p : Single) : Prop := WellDesigned (patOfSingle p) ∧ AnonApart p

instance (p : Single) : Decidable (PartOk p) := by unfold PartOk; infer_instance

theorem parts_guard : ∀ (ps : List Single), (∀ p ∈ ps, PartOk p) → ∀ {w : W}, w.Ok →
    Run env w (ps.mapM trSingle) fun w1 rs => ∀ r ∈ rs, ClauseG w1.sig (entrySig r.2.2.1.length) r.1 r.2.1
  | [], _, w, hw => by rw [List.mapM_nil]; exact Run.pure hw _ (by simp)
  | p :: ps, h, w, hw => by
    rw [List.mapM_cons]
    refine Run.bind (single_guard hw p (h p (by simp)).1 (h p (by simp)).2) fun w1 r h1 _ c => ?_
    refine Run.bind (parts_guard ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) h1) fun w2 rs h2 le2 cs => Run.pure h2 _ fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact c.mono le2.sig
    · exact cs x hx

/-- The definitions of a query, guarded, with the entry last. -/
theorem query_guard (env : Sparql.Env) (q : Query) (hp : ∀ p ∈ q.first :: q.rest.map (·.2), PartOk p) (hs : SameWidth env q) :
    ∃ w : W, w.Ok ∧ w.s.defs.toList = queryDefs env q ∧ ∃ j, w.s.defs.size = j + 1 ∧ Def w j (entrySig (widthOf env q)) := by
  obtain ⟨U, Sg, ok, _, cs⟩ := parts_guard (env := env) _ hp start_ok
  dsimp only at cs ok
  unfold SameWidth partsOf at hs
  have := Run.newDef (env := env) ok (entrySig (widthOf env q)) (entrySig_wf _)
    (((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}).1.map fun r => (r.1, r.2.1))
    (((((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}).1.map fun r => (r.1, r.2.1)).head?.map (·.1.length)).getD 0) fun c hc => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
      have := cs r hr
      rwa [hs r hr] at this
  obtain ⟨U', Sg', ok', _, d⟩ := this
  exact ⟨_, ok', rfl, _, by show (Array.push _ _).size = _; rw [Array.size_push]; rfl, d⟩

-- @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks]] {level: proof}
/-- **Every use of a maybe-null variable is guarded.** The program of a translated Cypher query has
layouts all its clauses keep, and the entry gives each column beside its flag. Every part passes
the checker's test on maybe-unbound variables and has anonymous elements at places of their own,
the parts have equally many columns, and no two different definitions share a hashed id. -/
theorem translate_guarded (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (q : Query) (c : Compiled)
    (hp : ∀ p ∈ q.first :: q.rest.map (·.2), PartOk p) (hs : SameWidth env q)
    (hn : NoClash H h (queryDefs env q)) (hc : translate H h env q = .ok c) :
    ∃ S, S c.entry (entrySig (widthOf env q)) ∧ GuardedBy S c.program.clauses := by
  obtain ⟨w, ok, e, j, hj, d⟩ := query_guard env q hp hs
  rw [← e] at hn
  have key : nameDefs H h (((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}).2.display)
      ((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {} |>.2.defs.push
        ⟨((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}).1.map fun r => (r.1, r.2.1),
          ((((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}).1.map fun r => (r.1, r.2.1)).head?.map (·.1.length)).getD 0⟩) =
      nameDefs H h (((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}).2.display) w.s.defs := by
    congr 1; exact Array.toList_inj.mp e.symm
  rw [translate_eq] at hc
  dsimp only [finish] at hc
  rw [key] at hc
  split at hc
  · cases hc
  · cases hc
    exact ⟨_, Or.inl ⟨j, nameDefs_entry H h _ _ hj, d⟩, nameDefs_guarded H h _ ok hn⟩

end Metastrudel.Frontend.Cypher
