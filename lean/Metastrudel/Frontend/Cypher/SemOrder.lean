import Metastrudel.Frontend.Cypher.SemQuery
import Metastrudel.Frontend.Sparql.SemOrder

/-!
# With `ORDER BY`, a Cypher query has the same sequence of rows

Task 4.2 (add-query-frontends-proofs). The reference binds nodes, relationships and Values of the
view, so its rows are inside the kernel bounds when the view's Values are (`evalUnmodified_ok`),
and one set of such rows sorts to one sequence (`sortRows_congr`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql

variable {c : Ref.Ctx}

/-- The Values of a row are inside the bounds. -/
def RowV (μ : Row) : Prop := ∀ v, CellOk (val μ v)
/-- The property Values of the graph are inside the bounds. -/
def PropsV (c : Ref.Ctx) : Prop := ∀ p ∈ c.pg.props, p.2.2.inBounds = true

theorem StepsHold.refs {g : String → Option Term} : ∀ (ps : List (RelPat × NodePat)) {a : Id}, StepsHold c g a ps → ∀ v ∈ stepNames ps, ∃ x, g v = some (.ref x)
  | [], _, _, v, hv => by simp [stepNames] at hv
  | (r, n) :: ps, a, h, v, hv => by
    obtain ⟨rel, b, _, _, _, _, _, e1, e2, k⟩ := h
    simp only [stepNames, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | hv
    · exact ⟨_, e1⟩
    · exact ⟨_, e2⟩
    · exact StepsHold.refs ps k v hv

theorem PathHolds.refs {g : String → Option Term} {p : PathPat} (k : PathHolds c g p) : ∀ v ∈ pathNames' p, ∃ x, g v = some (.ref x) := by
  obtain ⟨i, _, _, h3, h4⟩ := k
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨_, h3⟩
  · exact h4.refs _ v hv

theorem expandAccess_ok (hp : PropsV c) {μ : Row} (h : RowV μ) (v k : String) : ∀ μ' ∈ Ref.expandAccess c μ v k, RowV μ' := by
  have app : ∀ o, CellOk o → RowV (μ ++ [(propKey v k, o)]) := fun o ho u => by
    unfold val; rw [lookup_app]
    cases e : List.lookup u μ with
    | some x => have := h u; unfold val at this; rw [e] at this; exact this
    | none =>
      rw [Option.none_or, List.lookup_cons]
      cases u == propKey v k with
      | true => exact ho
      | false => trivial
  intro μ' hm
  unfold Ref.expandAccess at hm
  dsimp only at hm
  split at hm
  · rw [List.mem_singleton] at hm; exact hm ▸ h
  · split at hm
    · split at hm
      · rw [List.mem_singleton] at hm; exact hm ▸ app none trivial
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx
        exact app _ (hp p (List.mem_filter.mp hp').1)
    · rw [List.mem_singleton] at hm; exact hm ▸ app none trivial

theorem expandAccesses_ok (hp : PropsV c) (as : List (String × String)) {R : List Row} (h : ∀ μ ∈ R, RowV μ) : ∀ μ ∈ Ref.expandAccesses c R as, RowV μ := by
  rw [expandAccesses_eq]
  generalize as.eraseDups = es
  induction es generalizing R with
  | nil => exact h
  | cons a es ih =>
    rw [List.foldl_cons]
    exact ih fun μ hm => by obtain ⟨μ0, h0, hm⟩ := List.mem_flatMap.mp hm; exact expandAccess_ok hp (h μ0 h0) _ _ μ hm

theorem kept_ok (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) (hp : PropsV c) (m : MatchClause) {μ : Row} (h : RowV μ) : ∀ μ' ∈ keptRows c m μ, RowV μ' := by
  intro μ' hm
  obtain ⟨μ1, h1, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨x, k⟩ := matched_sound hn h1
  have r1 : RowV μ1 := fun v => by
    by_cases hv : v ∈ patNames m.pats
    · obtain ⟨p, hp, hv⟩ := List.mem_flatMap.mp hv
      obtain ⟨y, e⟩ := PathHolds.refs (k.1 p hp) v hv
      rw [e]; trivial
    · unfold val; rw [x.same v hv]; exact h v
  cases hc : m.cond with
  | none => rw [hc] at hm; simp only [List.mem_singleton] at hm; exact hm ▸ r1
  | some e =>
    rw [hc] at hm
    exact expandAccesses_ok hp _ (by simpa using r1) μ' (List.mem_filter.mp hm).1

theorem clause_ok (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) (hp : PropsV c) (m : MatchClause) {R : List Row} (h : ∀ μ ∈ R, RowV μ) :
    ∀ μ ∈ Ref.evalClause c R m, RowV μ := by
  intro μ' hm
  rw [evalClause_eq] at hm
  obtain ⟨μ, hμ, hm⟩ := List.mem_flatMap.mp hm
  split at hm
  · rw [List.mem_singleton] at hm; subst hm
    intro v
    have := h μ hμ v
    unfold val at this ⊢
    rw [look_nulls]
    cases e : List.lookup v μ with
    | some o => rw [e] at this; exact this
    | none => rw [Option.none_or]; split <;> trivial
  · exact kept_ok hn hp m (h μ hμ) μ' hm

theorem evalUnmodified_ok (hn : ∀ r ∈ c.pg.rels, r.src ∈ c.pg.nodes ∧ r.dst ∈ c.pg.nodes) (hp : PropsV c) (q : Query) : ∀ row ∈ Ref.evalUnmodified c q, Metastrudel.Frontend.RowOk row := by
  intro row hr
  obtain ⟨s, _, hr⟩ := List.mem_flatMap.mp hr
  rw [evalSingle_eq] at hr
  obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hr
  have cl : ∀ (ms : List MatchClause) (R : List Row), (∀ μ ∈ R, RowV μ) → ∀ μ ∈ ms.foldl (Ref.evalClause c) R, RowV μ := by
    intro ms
    induction ms with
    | nil => exact fun _ h => h
    | cons m ms ih => exact fun R h => ih _ (clause_ok hn hp m h)
  have ok := expandAccesses_ok hp (retAccesses s) (cl s.clauses [[]] (by intro μ h v; rw [List.mem_singleton] at h; subst h; trivial)) μ hμ
  intro o ho
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ho
  exact ok k

theorem props_ok {V : List Element} (h : ValuesOk V) (env : Sparql.Env) (s : Scope) (labels : List Id) : PropsV (refCtx env V s labels) := by
  intro p hp
  obtain ⟨e, he, hp⟩ := List.mem_filterMap.mp (show p ∈ pgProps V s from hp)
  split at hp
  · split at hp
    · rename_i sub v hl; cases hp; exact h e he sub v hl
    · cases hp
  · cases hp

-- @tg: verifies:: [[openspec:frontends#Cypher semantic preservation]] {level: proof}
/-- **With `ORDER BY`, the sequences agree too**, after `SKIP` and `LIMIT`, over a view whose
Values are inside the kernel bounds. -/
theorem cypher_translate_ordered (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (q : Query) (cq : Compiled) (labels : List Id)
    (hp : ∀ p ∈ parts q, PartOk p) (nm : ∀ p ∈ parts q, SingleNm env labels p) (hw : SameWidth env q) (hn : NoClash H h (queryDefs env q))
    (hc : translate H h env q = .ok cq) (g : Graph) (a : AsOf) (s : Scope) (hs : isContextB (Metastrudel.view g a) s = true)
    (sv : ∀ p ∈ parts q, SingleProps (refCtx env (Metastrudel.view g a) s labels) p) (hv : ValuesOk (Metastrudel.view g a)) :
    orderedRows cq.shape.lang cq.modifiers (compiledRows h cq g a s) =
      orderedRows cq.shape.lang cq.modifiers (Ref.evalUnmodified (refCtx env (Metastrudel.view g a) s labels) q) := by
  have key := cypher_translate_sound H h env q cq labels hp nm hw hn hc g a s hs sv
  have cx : CtxOk (Metastrudel.view g a) s env labels (refCtx env (Metastrudel.view g a) s labels) := ⟨rfl, fun _ => rfl, rfl⟩
  unfold orderedRows
  rw [sortRows_congr cq.shape.lang cq.modifiers.order (B := (Ref.evalUnmodified (refCtx env (Metastrudel.view g a) s labels) q).eraseDups)
    (fun r hr => evalUnmodified_ok cx.ends (props_ok hv env s labels) q r ((key r).mp (List.mem_eraseDups.mp hr)))
    (Query.nodup_eraseDups _) (Query.nodup_eraseDups _) fun r => by rw [List.mem_eraseDups, List.mem_eraseDups]; exact key r]

end Metastrudel.Frontend.Cypher
