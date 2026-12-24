import Metastrudel.Frontend.Sparql.SemQuery

/-!
# With `ORDER BY`, the same sequence of rows

Task 4.1 (add-query-frontends-proofs). `resultOrder` is a strict total order on rows whose
Values are inside the kernel bounds, so two lists with the same rows, each once, sort to one
sequence, and `OFFSET` and `LIMIT` cut it at the same places. The rows of the reference are such
rows when the Values of the view are inside the bounds (`evalRows_ok`).
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend Metastrudel.Datalog
open Metastrudel.Frontend.Sparql.Ref

/-! ## The reference binds only terms of the graph -/

/-- The Values of a graph are inside the bounds. -/
def GraphOk (g : List Triple) : Prop := ∀ t ∈ g, CellOk (some t.o)
/-- The Values of a solution are inside the bounds. -/
def SolOk (μ : Sol) : Prop := ∀ p ∈ μ, CellOk (some p.2)

theorem ref_ok (x : Id) : CellOk (some (.ref x)) := trivial

theorem SolOk.at_ {μ : Sol} (h : SolOk μ) (v : String) : CellOk (List.lookup v μ) := by
  cases e : List.lookup v μ with
  | none => trivial
  | some t => exact h (v, t) (mem_of_at e)

theorem SolOk.merge {a b : Sol} (ha : SolOk a) (hb : SolOk b) : SolOk (merge a b) := fun p hp => by
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p (List.mem_filter.mp h).1

theorem SolOk.unify {c : Ctx} {μ μ' : Sol} {n : Node} {t : Term} (h : SolOk μ) (ht : CellOk (some t)) (e : unify c μ n t = some μ') : SolOk μ' := by
  unfold Ref.unify at e
  split at e <;> split at e
  · split at e <;> cases e; exact h
  · cases e
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h p hp
    · rw [List.mem_singleton] at hp; subst hp; exact ht
  · split at e <;> cases e; exact h
  · cases e
  · split at e <;> cases e; exact h
  · cases e

theorem pairs_ok {c : Ctx} {g : List Triple} (hg : GraphOk g) : ∀ (p : Path) (x y : Term), (x, y) ∈ pathPairs c g p → CellOk (some x) ∧ CellOk (some y)
  | .iri s _, x, y, h => by
    simp only [pathPairs] at h
    split at h
    · obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp h
      split at e
      · split at e <;> cases e
        exact ⟨trivial, hg t ht⟩
      · cases e
    · simp at h
  | .inv p, x, y, h => by
    simp only [pathPairs, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨⟨a, b⟩, h, rfl, rfl⟩ := h
    exact (pairs_ok hg p _ _ h).symm
  | .seq p q, x, y, h => by
    simp only [pathPairs, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨⟨a, z⟩, h1, ⟨z', b⟩, h2, e⟩ := h
    dsimp only at e
    split at e <;> cases e
    exact ⟨(pairs_ok hg p _ _ h1).1, (pairs_ok hg q _ _ h2).2⟩
  | .alt p q, x, y, h => by
    simp only [pathPairs, List.mem_append] at h
    exact h.elim (pairs_ok hg p x y) (pairs_ok hg q x y)

theorem triple_ok {c : Ctx} {g : List Triple} (hg : GraphOk g) {μ μ' : Sol} (h : SolOk μ) {s o : Node} {v : Verb}
    (e : μ' ∈ evalTriple c g μ s v o) : SolOk μ' := by
  unfold evalTriple at e
  split at e
  · obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp e
    split at e
    · obtain ⟨μ1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
      exact (h.unify (ref_ok _) e1).unify (hg t ht) e2
    · cases e
  · obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp e
    split at e
    · obtain ⟨μ1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨μ2, e2, e3⟩ := Option.bind_eq_some_iff.mp e2
      exact ((h.unify (ref_ok _) e1).unify (ref_ok _) e2).unify (hg t ht) e3
    · cases e
  · obtain ⟨⟨x, y⟩, hp, e⟩ := List.mem_filterMap.mp e
    obtain ⟨μ1, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    have := pairs_ok hg _ _ _ hp
    exact (h.unify this.1 e1).unify this.2 e2

theorem join_ok {A B : List Sol} (ha : ∀ μ ∈ A, SolOk μ) (hb : ∀ μ ∈ B, SolOk μ) : ∀ μ ∈ joinS A B, SolOk μ := fun μ h => by
  obtain ⟨a, h1, b, h2, _, rfl⟩ := mem_joinS.mp h
  exact (ha a h1).merge (hb b h2)

theorem nil_ok : ∀ μ ∈ [([] : Sol)], SolOk μ := fun μ h => by
  rw [List.mem_singleton] at h; subst h; intro p hp; cases hp

theorem lookup_pair {α : Type} {x : Id} {y : α} : ∀ {l : List (Id × α)}, l.lookup x = some y → (x, y) ∈ l
  | [], h => by cases h
  | (k, z) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_pair h)

/-- Solutions keep to the terms of the graphs. -/
theorem eval_ok {c : Ctx} (hn : ∀ x g, (x, g) ∈ c.ds.named → GraphOk g) : ∀ n : Nat,
    (∀ g, GraphOk g → ∀ es G, (∀ μ ∈ G, SolOk μ) → ∀ μ ∈ evalElts n c g G es, SolOk μ) ∧
    (∀ g, GraphOk g → ∀ e G, (∀ μ ∈ G, SolOk μ) → ∀ μ ∈ evalElt n c g G e, SolOk μ) ∧
    (∀ g, GraphOk g → ∀ es, ∀ μ ∈ evalGroup n c g es, SolOk μ) ∧
    (∀ g, GraphOk g → ∀ gs, ∀ μ ∈ evalGroups n c g gs, SolOk μ)
  | 0 => ⟨fun _ _ es _ _ _ h => by simp [evalElts] at h, fun _ _ e _ _ _ h => by simp [evalElt] at h,
      fun _ _ es _ h => by simp [evalGroup] at h, fun _ _ gs _ h => by simp [evalGroups] at h⟩
  | n + 1 => by
    obtain ⟨hes, he, hg, hgs⟩ := eval_ok hn n
    refine ⟨fun g ok es G hG => ?_, fun g ok e G hG => ?_, fun g ok es μ h => ?_, fun g ok gs μ h => ?_⟩
    · cases es with
      | nil => simpa only [evalElts] using hG
      | cons e es => simp only [evalElts]; exact hes g ok es _ (he g ok e G hG)
    · cases e with
      | triple s v o =>
        intro μ h
        simp only [evalElt, List.mem_flatMap] at h
        obtain ⟨μ0, h0, h⟩ := h
        exact triple_ok ok (hG μ0 h0) h
      | union gs => simp only [evalElt]; exact join_ok hG (hgs g ok gs)
      | optional gp sp =>
        intro μ h
        simp only [evalElt, List.mem_flatMap] at h
        obtain ⟨a, ha, h⟩ := h
        split at h
        · rw [List.mem_singleton] at h; subst h; exact hG _ ha
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
          exact (hG a ha).merge (hes g ok gp _ nil_ok b (List.mem_filter.mp hb).1)
      | minus gp sp => intro μ h; simp only [evalElt] at h; exact hG μ (List.mem_filter.mp h).1
      | graph nd gp sp =>
        intro μ h
        cases nd with
        | iri s sp =>
          simp only [evalElt] at h
          split at h
          · split at h
            · rename_i tr e
              exact join_ok hG (hg tr (hn _ tr (lookup_pair e)) gp) μ h
            · cases h
          · cases h
        | var v sp =>
          simp only [evalElt] at h
          refine join_ok hG (fun μ h => ?_) μ h
          obtain ⟨⟨x, tr⟩, hx, h⟩ := List.mem_flatMap.mp h
          obtain ⟨m, hm, e⟩ := List.mem_filterMap.mp h
          exact (hg tr (hn x tr hx) gp m hm).unify (ref_ok _) e
        | lit l sp => simp [evalElt] at h
      | filter e => simpa only [evalElt] using hG
    · simp only [evalGroup] at h
      exact hes g ok es _ nil_ok μ (List.mem_filter.mp h).1
    · cases gs with
      | nil => simp [evalGroups] at h
      | cons gp gs =>
        simp only [evalGroups, List.mem_append] at h
        exact h.elim (hg g ok gp μ) (hgs g ok gs μ)

/-- The Values of a view are inside the kernel bounds. -/
def ValuesOk (V : List Element) : Prop := ∀ e ∈ V, ∀ x v, e.link = some (x, .val v) → v.inBounds = true

theorem triples_ok {V : List Element} (h : ValuesOk V) (s : Scope) (classes : List Id) : GraphOk (Metastrudel.Frontend.triples V s classes) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨e, he, ht⟩ := List.mem_filterMap.mp ht
    split at ht
    · obtain ⟨⟨x, o⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp ht
      cases o with
      | ref y => trivial
      | val v => exact h e he x v hl
    · cases ht
  · obtain ⟨k, _, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    trivial

theorem evalRows_ok {env : Env} {V : List Element} (h : ValuesOk V) (s : Scope) (classes : List Id) (q : Sparql.Query) :
    ∀ row ∈ evalRows (refCtx env V s classes) q, RowOk row := by
  intro row hr
  obtain ⟨μ, hm, rfl⟩ := List.mem_map.mp hr
  have ok := (eval_ok (c := refCtx env V s classes) (fun x g hx => by
    obtain ⟨_, _, e⟩ := List.mem_map.mp hx
    cases e; exact triples_ok h _ _) _).2.2.1 _ (triples_ok h s classes) _ μ hm
  intro o ho
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ho
  exact ok.at_ v

/-! ## One set of rows sorts to one sequence -/

theorem cmpRow_swap (lang : Lang) (keys : List (Nat × Dir)) (r s : ResultRow) : (cmpRow lang keys r s).swap = cmpRow lang keys s r :=
  lexD_swap lang _ _ _

theorem sortRows_congr (lang : Lang) (keys : List (Nat × Dir)) {A B : List ResultRow} (ok : ∀ r ∈ A, RowOk r)
    (hA : A.Nodup) (hB : B.Nodup) (h : ∀ r, r ∈ A ↔ r ∈ B) : sortRows lang keys A = sortRows lang keys B := by
  have okB : ∀ r ∈ B, RowOk r := fun r hr => ok r ((h r).mpr hr)
  have tr : ∀ a b c : {r : ResultRow // RowOk r}, (cmpRow lang keys a.1 b.1 != .gt) = true → (cmpRow lang keys b.1 c.1 != .gt) = true →
      (cmpRow lang keys a.1 c.1 != .gt) = true := by
    intro a b c h1 h2
    have oa := sortCells_ok (keys := keys) a.2
    have ob := sortCells_ok (keys := keys) b.2
    have oc := sortCells_ok (keys := keys) c.2
    unfold cmpRow at *
    cases e1 : lexD lang (keys.map (·.2)) (sortCells keys a.1) (sortCells keys b.1) with
    | gt => rw [e1] at h1; cases h1
    | eq => rw [lexD_eq lang _ _ _ oa ob e1]; exact h2
    | lt =>
      cases e2 : lexD lang (keys.map (·.2)) (sortCells keys b.1) (sortCells keys c.1) with
      | gt => rw [e2] at h2; cases h2
      | eq => rw [← lexD_eq lang _ _ _ ob oc e2, e1]; rfl
      | lt => rw [lexD_trans lang _ _ _ _ oa ob oc e1 e2]; rfl
  have tot : ∀ a b : {r : ResultRow // RowOk r}, (cmpRow lang keys a.1 b.1 != .gt || cmpRow lang keys b.1 a.1 != .gt) = true := by
    intro a b
    rw [← cmpRow_swap lang keys a.1 b.1]
    cases cmpRow lang keys a.1 b.1 <;> rfl
  -- sort the rows with their proofs, where the comparison is a total order
  have srt : ∀ C : List {r : ResultRow // RowOk r}, sortRows lang keys (C.map (·.1)) =
      (C.mergeSort fun a b => cmpRow lang keys a.1 b.1 != .gt).map (·.1) := fun C => by
    unfold sortRows
    exact (List.map_mergeSort (f := fun r : {r : ResultRow // RowOk r} => r.1) (r := fun a b => cmpRow lang keys a.1 b.1 != .gt)
      (s := fun a b => cmpRow lang keys a b != .gt) (fun _ _ _ _ => rfl)).symm
  have pw : ∀ C : List {r : ResultRow // RowOk r}, (C.mergeSort fun a b => cmpRow lang keys a.1 b.1 != .gt).Pairwise
      fun a b => (cmpRow lang keys a.1 b.1 != .gt) = true := fun C => List.pairwise_mergeSort tr tot C
  have eA : A = (A.attachWith RowOk ok).map (·.1) := by simp
  have eB : B = (B.attachWith RowOk okB).map (·.1) := by simp
  have perm : (A.attachWith RowOk ok).Perm (B.attachWith RowOk okB) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun ⟨r, hr⟩ => by simpa [List.mem_attachWith] using h r
    · rw [eA] at hA; exact List.Pairwise.of_map _ (fun _ _ hne e => hne (congrArg _ e)) hA
    · rw [eB] at hB; exact List.Pairwise.of_map _ (fun _ _ hne e => hne (congrArg _ e)) hB
  rw [eA, eB, srt, srt]
  congr 1
  refine ((List.mergeSort_perm _ _).trans (perm.trans (List.mergeSort_perm _ _).symm)).eq_of_pairwise ?_ (pw _) (pw _)
  intro a b _ _ h1 h2
  apply Subtype.ext
  have oa := sortCells_ok (keys := keys) a.2
  have ob := sortCells_ok (keys := keys) b.2
  rw [← cmpRow_swap lang keys a.1 b.1] at h2
  have : cmpRow lang keys a.1 b.1 = .eq := by
    revert h1 h2; cases cmpRow lang keys a.1 b.1 <;> decide
  exact (List.append_inj (lexD_eq lang _ _ _ oa ob this) (by simp)).2

/-- The rows a request returns when it has `ORDER BY`: each row once, sorted, then cut. -/
def orderedRows (lang : Lang) (m : Modifiers) (rows : List ResultRow) : List ResultRow :=
  let sorted := (sortRows lang m.order rows.eraseDups).drop m.offset
  match m.limit with
  | some k => sorted.take k
  | none => sorted

-- @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: proof}
/-- **With `ORDER BY`, the sequences agree too**, after `OFFSET` and `LIMIT`, over a view whose
Values are inside the kernel bounds. -/
theorem sparql_translate_ordered (H : Bytes → Bytes) (h : Id) (env : Env) (q : Sparql.Query) (cq : Compiled) (classes : List Id)
    (hw : WellDesigned (patG q.where_)) (nm : NmG env.nt classes false q.where_) (hn : NoClash H h (queryDefs env q))
    (hc : translate H h env q = .ok cq) (g : Graph) (a : AsOf) (s : Scope) (hs : isContextB (view g a) s = true)
    (ht : ContextsTyped (view g a) s) (hv : ValuesOk (view g a)) :
    orderedRows cq.shape.lang cq.modifiers (compiledRows h cq g a s) =
      orderedRows cq.shape.lang cq.modifiers (evalRows (refCtx env (view g a) s classes) q) := by
  have key := sparql_translate_sound H h env q cq classes hw nm hn hc g a s hs ht
  unfold orderedRows
  rw [sortRows_congr cq.shape.lang cq.modifiers.order (B := (evalRows (refCtx env (view g a) s classes) q).eraseDups)
    (fun r hr => evalRows_ok hv s classes q r ((key r).mp (List.mem_eraseDups.mp hr)))
    (Query.nodup_eraseDups _) (Query.nodup_eraseDups _) fun r => by rw [List.mem_eraseDups, List.mem_eraseDups]; exact key r]

end Metastrudel.Frontend.Sparql
