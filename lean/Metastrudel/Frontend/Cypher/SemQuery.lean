import Metastrudel.Frontend.Cypher.SemKeys
import Metastrudel.Frontend.Cypher.GuardQuery
import Metastrudel.Frontend.Cypher.CoverQuery

/-!
# A translated Cypher query has the rows of the reference

Task 4.2 (add-query-frontends-proofs). The clauses of a part give the reference's rows
(`clauses_sem`), its entry clause gives them as columns (`single_sem`), and the answers of the
program are the rows of all parts (`cypher_translate_sound`).
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend Metastrudel.Datalog Metastrudel.Frontend.Sparql
open Metastrudel.Query (Goal Slot Clause)

variable {env : Sparql.Env} {V : List Element} {D : Den} {F : List PDef} {sc : Scope} {labels : List Id} {c : Ref.Ctx}

theorem Run.val {α : Type} {w : W} {m : TM α} {Q : W → α → Prop} {P : α → Prop} (h : Run env w m Q) (p : Post P m) : Run env w m fun w1 a => Q w1 a ∧ P a :=
  (Run.exact h).post fun w1 a _ _ ⟨q, e⟩ => ⟨q, by have := p env w.s; rwa [e] at this⟩

/-- The keys of the clauses' patterns. -/
def msNames (ms : List MatchClause) : List String := ms.flatMap fun m => patNames m.pats

/-- The property accesses of a part's filters. -/
def condAccesses (ms : List MatchClause) : List (String × String) := ms.flatMap fun m => ((m.cond.map exprAccesses).getD [])

/-- The property accesses of a part's columns and sort keys. -/
def retAccesses (s : Single) : List (String × String) := (s.items.flatMap (operandAccess ·.e)) ++ s.order.flatMap (operandAccess ·.e)

/-- The names and literals of a part are known, its variables are defined before they are used and
it returns no literal: what the checker ensures. -/
structure SingleNm (env : Sparql.Env) (labels : List Id) (s : Single) : Prop where
  pats : ∀ m ∈ s.clauses, ∀ p ∈ m.pats, PathNm env labels p
  cond : ∀ m ∈ s.clauses, ∀ e, m.cond = some e → ExprNm env labels e
  props : ∀ a ∈ condAccesses s.clauses ++ retAccesses s, Resolves env a.2
  scope : ∀ l m r, s.clauses = l ++ m :: r → ∀ e, m.cond = some e → ∀ a ∈ exprAccesses e, a.1 ∈ msNames (l ++ [m])
  ret : ∀ a ∈ retAccesses s, a.1 ∈ msNames s.clauses
  items : s.star = false → ∀ i ∈ s.items, ∀ l sp, i.e ≠ .lit l sp

/-- Every property the query reads has at most one Value on each node and relationship. -/
def SingleProps (c : Ref.Ctx) (s : Single) : Prop := ∀ a ∈ condAccesses s.clauses ++ retAccesses s, SingleValued c a.2

theorem clauses_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c) :
    ∀ (ms : List MatchClause) {w : W} {acc : List Goal} {fe : FEnv} {P : Pat} {seen : List String} {R : List Row}, w.Ok →
    GI w [] acc fe → Plain P → Env' P seen fe → WD [] (ms.foldl patOfClause P) → AbsOk [] (ms.foldl patOfClause P) →
    (∀ v ∈ seen, isBlank v = true → ∀ m ∈ ms, v ∉ clauseVars m) →
    (ms.Pairwise fun a b => ∀ v ∈ a.pats.flatMap pathNames', isBlank v = true → v ∉ clauseVars b) →
    (∀ v ∈ seen, isPropKey v = false ∧ fe.has v = true) → (∀ m ∈ ms, ∀ p ∈ m.pats, PathNm env labels p) → (∀ m ∈ ms, ∀ e, m.cond = some e → ExprNm env labels e) →
    (∀ a ∈ condAccesses ms, Resolves env a.2 ∧ SingleValued c a.2) →
    (∀ l m r, ms = l ++ m :: r → ∀ e, m.cond = some e → ∀ a ∈ exprAccesses e, a.1 ∈ seen ++ msNames (l ++ [m])) →
    (w.s.defs.toList <+: F → CS c V D sc w acc fe R) →
    Run env w (forIn ms (acc, fe) fun m (r : List Goal × FEnv) => do let q ← trClause r.2 r.1 m; pure (ForInStep.yield (q.1, q.2)))
      fun w1 q => GI w1 [] q.1 q.2 ∧ (∀ v ∈ seen ++ msNames ms, isPropKey v = false ∧ q.2.has v = true) ∧ (w1.s.defs.toList <+: F → CS c V D sc w1 q.1 q.2 (ms.foldl (Ref.evalClause c) R))
  | [], w, acc, fe, P, seen, R, hw, g, _, _, _, _, _, _, hh, _, _, _, _, cs => by rw [List.forIn_nil]; exact Run.pure hw _ ⟨g, by simpa [msNames] using hh, cs⟩
  | m :: ms, w, acc, fe, P, seen, R, hw, g, hP, h, hwd, hab, hs, hpw, hh, np, ne, na, ns, cs => by
    obtain ⟨_, _, pl, wd, ab⟩ := clause_facts P m hP
    have ch : CH P m := ⟨(wd (foldl_wd ms _ pl hwd)).2, (ab (foldl_abs ms _ pl hab)).2⟩
    obtain ⟨hpw1, hpw2⟩ := List.pairwise_cons.mp hpw
    have hm : MatchNm env labels c fe m := ⟨np m (by simp), fun e he => ⟨ne m (by simp) e he, fun a ha => by
      have ha' : a ∈ condAccesses (m :: ms) := List.mem_flatMap.mpr ⟨m, by simp, by rw [he]; exact ha⟩
      obtain ⟨x, _, ex⟩ := access_vars e a ha
      refine ⟨has_addCertain.mpr ?_, by rw [ex]; exact isPropKey_var _, na a ha'⟩
      rcases List.mem_append.mp (ns [] m ms rfl e he a ha) with k | k
      · exact Or.inl (hh _ k).2
      · exact Or.inr (by simpa [msNames] using k)⟩⟩
    have sb : ∀ v ∈ seen, isBlank v = true → v ∉ clauseVars m := fun v hv hb => hs v hv hb m (by simp)
    rw [List.forIn_cons]
    refine Run.bind (Q := fun w1 r => ∃ q : List Goal × FEnv, r = .yield q ∧ GI w1 [] q.1 q.2 ∧ Env' (patOfClause P m) (seen ++ m.pats.flatMap pathNames') q.2 ∧
        (∀ v ∈ seen ++ patNames m.pats, isPropKey v = false ∧ q.2.has v = true) ∧ (w1.s.defs.toList <+: F → CS c V D sc w1 q.1 q.2 (Ref.evalClause c R m)))
      (Run.bind (Run.val (Run.both (clause_guard hw g hP h m ch sb) (clause_sem hD hsc hf hc hw g h m ch sb hm cs)) (clause_keys fe acc m))
        fun w1 q h1 _ ⟨⟨r, w2, es, _, _, k⟩, ky⟩ => Run.pure h1 _ ⟨_, rfl, r.1, r.2, fun v hv => ?_, fun hF => (k (by rw [es]; exact hF)).world es⟩) fun w1 r h1 _ hr => ?_
    · have np : isPropKey v = false := (List.mem_append.mp hv).elim (fun h => (hh v h).1) pats_np
      refine ⟨np, (mem_npk np).mp ?_⟩
      rw [ky]
      exact (mem_addKeys _ _ _).mpr ((List.mem_append.mp hv).imp (fun hv => (mem_npk np).mpr (hh v hv).2) id)
    · obtain ⟨⟨a, f⟩, rfl, r1, r2, r3, r4⟩ := hr
      refine (clauses_sem hD hsc hf hc ms h1 r1 pl r2 hwd hab (fun v hv hb m' hm => ?_) hpw2 r3 (fun m' h => np m' (List.mem_cons_of_mem _ h))
        (fun m' h => ne m' (List.mem_cons_of_mem _ h)) (fun a ha => na a ?_) (fun l m' r e x hx a ha => ?_) r4).post fun w2 q _ _ ⟨k1, k2, k3⟩ => ⟨k1, fun v hv => k2 v ?_, k3⟩
      · rcases List.mem_append.mp hv with hv | hv
        · exact hs v hv hb m' (List.mem_cons_of_mem _ hm)
        · exact hpw1 m' hm v hv hb
      · unfold condAccesses; rw [List.flatMap_cons]; exact List.mem_append_right _ ha
      · have := ns (m :: l) m' r (by rw [e]; rfl) x hx a ha
        simpa [msNames, patNames] using this
      · simpa [msNames, patNames] using hv

/-- The rows of a part, with the properties its columns read. -/
def bodyRows (c : Ref.Ctx) (s : Single) : List Row := Ref.expandAccesses c (s.clauses.foldl (Ref.evalClause c) [[]]) (retAccesses s)

theorem retAccesses_np (s : Single) : ∀ a ∈ retAccesses s, isPropKey a.1 = false := by
  have op : ∀ o : Operand, ∀ a ∈ operandAccess o, isPropKey a.1 = false := fun o a h => by
    cases o with
    | prop v k => simp [operandAccess] at h; subst h; exact isPropKey_var _
    | var v => simp [operandAccess] at h
    | lit l s => simp [operandAccess] at h
  intro a h
  rcases List.mem_append.mp h with h | h <;> (obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h; exact op _ a h)

theorem CS.nil {w : W} : CS c V D sc w [] [] [[]] :=
  ⟨GS.nil, fun μ h => by
    rw [List.mem_singleton] at h; subst h
    exact ⟨fun v h => by simp [FEnv.has] at h, fun v h _ => by simp [key] at h, fun v k o h => by simp at h⟩⟩

theorem body_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w : W} (hw : w.Ok) (s : Single) (hp : PartOk s) (nm : SingleNm env labels s) (sv : SingleProps c s) :
    Run env w (trBody s) fun w1 q => GR w1 [] q.1 q.2 ∧ (∀ a ∈ retAccesses s, q.2.has (propKey a.1 a.2) = true) ∧ npk q.2 = Ref.boundNames s ∧
      (w1.s.defs.toList <+: F → CS c V D sc w1 q.1 q.2 (bodyRows c s)) := by
  refine (Run.val (P := fun r : List Goal × FEnv => npk r.2 = Ref.boundNames s) (Q := fun w1 q => GR w1 [] q.1 q.2 ∧ (∀ a ∈ retAccesses s, q.2.has (propKey a.1 a.2) = true) ∧
      (w1.s.defs.toList <+: F → CS c V D sc w1 q.1 q.2 (bodyRows c s))) ?_ (body_keys s)).post fun w1 q _ _ ⟨⟨a, b, d⟩, e⟩ => ⟨a, b, e, d⟩
  unfold trBody
  have g0 : GI w [] [] [] := ⟨FeOk.nil w, On.nil, On.nil, Vs.nil, Vs.nil, fun v b x l _ => by simp at l⟩
  refine Run.bind (clauses_sem hD hsc hf hc s.clauses (P := .empty) (seen := []) (R := [[]]) hw g0 trivial ⟨by simp [Pat.certain], fun v b l => by simp at l⟩
    hp.1.1 hp.1.2 (by simp) hp.2 (by simp) nm.pats nm.cond (fun a ha => ⟨nm.props a (List.mem_append_left _ ha), sv a (List.mem_append_left _ ha)⟩)
    (fun l m r e x hx a ha => by simpa using nm.scope l m r e x hx a ha) (fun _ => CS.nil)) fun w1 q h1 _ ⟨g1, k1, k2⟩ => ?_
  have acc : AccFe env c q.2 (retAccesses s) := fun a ha =>
    ⟨(k1 _ (by simpa using nm.ret a ha)).2, retAccesses_np s a ha, nm.props a (List.mem_append_right _ ha), sv a (List.mem_append_right _ ha)⟩
  refine (accessAll_sem hD hsc hf hc h1 (pre := []) g1 acc (by simpa using k2)).post fun w2 r _ _ a =>
    ⟨a.ap.gi.done, fun x hx => a.has x (List.mem_eraseDups.mpr hx), fun hF => ?_⟩
  have := a.sem hF
  unfold bodyRows; rw [expandAccesses_eq]; exact this

/-! ## The entry -/

/-- The keys of a part's columns in the reference. -/
def refKeys (s : Single) : List String :=
  if s.star then (Ref.boundNames s).filter fun v => !Sparql.isBlank v
  else s.items.map fun i => match i.e with
    | .var v => varKey v.name
    | .prop v k => propKey (varKey v.name) k.name
    | .lit .. => ""

theorem evalSingle_eq (s : Single) : Ref.evalSingle c s = (bodyRows c s).map fun μ => (refKeys s).map fun k => val μ k := rfl

theorem cols_keys {s : Single} (hi : s.star = false → ∀ i ∈ s.items, ∀ l sp, i.e ≠ .lit l sp) {fe : FEnv} (h : npk fe = Ref.boundNames s) :
    (colsOf s fe).map (·.key) = refKeys s := by
  unfold colsOf refKeys
  cases hs : s.star with
  | true =>
    simp only [ite_true]
    rw [List.map_map, ← h]
    unfold npk
    rw [List.filter_filter]
    exact List.map_id _
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.map_map]
    refine List.map_congr_left fun i hm => ?_
    have := hi hs i hm
    show (itemCol i).key = _
    unfold itemCol
    cases e : i.e with
    | var v => rfl
    | prop v k => rfl
    | lit l sp => exact absurd e (this l sp)

theorem entryArgs_len (fe : FEnv) (keys : List String) : Post (fun r => r.2.length = keys.length) (entryArgs fe keys) := by
  unfold entryArgs
  refine Post.bind (P := fun r : List QTerm × List Nat => r.2.length = keys.length)
    (Post.forIn _ (fun d (r : List QTerm × List Nat) => r.2.length = d.length) (fun d k r h => ?_) _ _ rfl) fun r h => Post.pure h
  refine (Post.any _).bind fun x _ => ?_
  dsimp only
  split <;> exact Post.pure ⟨_, rfl, by simp [h]⟩

/-- What the entry clause of a part is. -/
structure SingleS (V : List Element) (D : Den) (sc : Scope) (rows : List ResultRow) (r : List QTerm × List Goal × List Col × List Nat) : Prop where
  sound : ∀ ρ, GSatL V D sc ρ r.2.1 → decodeRow (r.1.map (tval ρ)) ∈ rows
  compl : ∀ row ∈ rows, ∃ ρ, GSatL V D sc ρ r.2.1 ∧ decodeRow (r.1.map (tval ρ)) = row

structure SingleF (r : List QTerm × List Goal × List Col × List Nat) : Prop where
  arg : ∀ t ∈ r.1, Arg t
  len : r.1.length = 2 * r.2.2.1.length
  xs : r.2.2.2.length = r.2.2.1.length

theorem single_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c)
    {w : W} (hw : w.Ok) (s : Single) (hp : PartOk s) (nm : SingleNm env labels s) (sv : SingleProps c s) :
    Run env w (trSingle s) fun w1 r => ClauseG w1.sig (entrySig r.2.2.1.length) r.1 r.2.1 ∧ SingleF r ∧
      (w1.s.defs.toList <+: F → SingleS V D sc (Ref.evalSingle c s) r) := by
  unfold trSingle
  refine Run.bind (body_sem hD hsc hf hc hw s hp nm sv) fun w1 q h1 _ ⟨g, b1, b2, b3⟩ => ?_
  refine Run.bind (Run.val (entryArgs_guard h1 q.2 _) (entryArgs_len q.2 _)) fun w2 a h2 le2 ⟨e, el⟩ => Run.pure h2 _ ?_
  have g2 := g.le h1 h2 le2
  refine ⟨?_, ⟨?_, ?_, ?_⟩, fun hF => ?_⟩
  · have := entry_clause h2 g2 _ e.2
    rw [← e.1, List.length_map] at this
    exact this
  · dsimp only; rw [e.1]; exact cols_arg g2.eo _
  · dsimp only; rw [e.1, cols_len, List.length_map]
  · dsimp only; rw [el, List.length_map]
  · have cs := (b3 (le2.grows.defs.trans hF)).le le2
    have hk := cols_keys nm.items b2
    have row : ∀ ρ, ∀ μ ∈ bodyRows c s, Rep w2 q.2 ρ (view q.2 μ) → decodeRow (a.1.map (tval ρ)) = (refKeys s).map fun k => val μ k := fun ρ μ hμ r => by
      rw [e.1, decode_cols r _ _ e.2, hk]
      refine List.map_congr_left fun k hkm => ?_
      show Sparql.at_ _ _ = _
      have ro := cs.rows μ hμ
      unfold refKeys at hkm
      cases hs : s.star with
      | true =>
        rw [hs] at hkm; simp only [ite_true] at hkm
        have := (List.mem_filter.mp hkm).1
        rw [← b2] at this
        exact ro.at_ (by simpa using (List.mem_filter.mp this).2)
      | false =>
        rw [hs] at hkm; simp only [Bool.false_eq_true, ite_false] at hkm
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hkm
        cases ei : i.e with
        | var v => exact ro.at_ (isPropKey_var _)
        | prop v k =>
          exact at_view_has (b1 (varKey v.name, k.name) (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, by rw [ei]; simp [operandAccess]⟩)))
        | lit l sp => exact absurd ei (nm.items hs i hi l sp)
    refine ⟨fun ρ hρ => ?_, fun x hx => ?_⟩
    · obtain ⟨m, hm, r⟩ := cs.gs.sound ρ ((gsatL_order _).mp hρ)
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hm
      rw [evalSingle_eq]
      exact List.mem_map.mpr ⟨μ, hμ, (row ρ μ hμ r).symm⟩
    · rw [evalSingle_eq] at hx
      obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ρ, h, r⟩ := cs.gs.compl _ (List.mem_map.mpr ⟨μ, hμ, rfl⟩)
      exact ⟨ρ, (gsatL_order _).mpr h, row ρ μ hμ r⟩

theorem parts_sem (hD : DefEq V D F) (hsc : isContextB V sc = true) (hf : ∀ s ts, ¬ D Eval.Builtin.fail s ts) (hc : CtxOk V sc env labels c) :
    ∀ (ps : List Single), (∀ p ∈ ps, PartOk p ∧ SingleNm env labels p ∧ SingleProps c p) → ∀ {w : W}, w.Ok →
    Run env w (ps.mapM trSingle) fun w1 rs => (∀ r ∈ rs, ClauseG w1.sig (entrySig r.2.2.1.length) r.1 r.2.1 ∧ SingleF r) ∧
      (w1.s.defs.toList <+: F → ∀ row, (∃ r ∈ rs, ∃ ρ, GSatL V D sc ρ r.2.1 ∧ decodeRow (r.1.map (tval ρ)) = row) ↔ row ∈ ps.flatMap (Ref.evalSingle c))
  | [], _, w, hw => by rw [List.mapM_nil]; exact Run.pure hw _ ⟨by simp, by simp⟩
  | p :: ps, h, w, hw => by
    rw [List.mapM_cons]
    obtain ⟨p1, p2, p3⟩ := h p (by simp)
    refine Run.bind (single_sem hD hsc hf hc hw p p1 p2 p3) fun w1 r h1 _ ⟨c1, c2, c3⟩ => ?_
    refine Run.bind (parts_sem hD hsc hf hc ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) h1) fun w2 rs h2 le2 ⟨d1, d2⟩ => Run.pure h2 _ ⟨fun x hx => ?_, fun hF row => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨c1.mono le2.sig, c2⟩
      · exact d1 x hx
    · have s1 := c3 (le2.grows.defs.trans hF)
      rw [List.flatMap_cons, List.mem_append, ← d2 hF row]
      constructor
      · rintro ⟨x, hx, ρ, k1, k2⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl (k2 ▸ s1.sound ρ k1)
        · exact Or.inr ⟨x, hx, ρ, k1, k2⟩
      · rintro (k | ⟨x, hx, k⟩)
        · obtain ⟨ρ, k⟩ := s1.compl row k; exact ⟨r, by simp, ρ, k⟩
        · exact ⟨x, List.mem_cons_of_mem _ hx, k⟩

/-! ## The query -/

/-- What the reference reads of the view: the names of the query, the supertypes and the property
graph of the scope. -/
def refCtx (env : Sparql.Env) (V : List Element) (s : Scope) (labels : List Id) : Ref.Ctx :=
  { nt := env.nt, supers := PS.supers V, pg := pgProj V s labels }

/-- The parts of a query. -/
def parts (q : Query) : List Single := q.first :: q.rest.map (·.2)

theorem query_defsFine (env : Sparql.Env) (q : Query) (hp : ∀ p ∈ parts q, PartOk p) (hs : SameWidth env q) : DefsFine (queryDefs env q) := by
  have key := query_defs_ok q (fun cls => (cls.head?.map (·.1.length)).getD 0) env {} (by intro d hd; simp at hd) (by simp [TableOk])
  obtain ⟨w, ok, e, _⟩ := query_guard env q hp hs
  rw [← e]
  refine defsFine_of ok fun d hd c hc => key.1 d ?_ c hc
  have : d ∈ queryDefs env q := by rw [← e]; simpa using hd
  exact this

-- @tg: verifies:: [[openspec:frontends#Cypher semantic preservation]] {level: proof}
/-- **A translated Cypher query has the rows of the reference.** The answers of the translated
program over a view, in a scope, are as a set the rows of `Cypher.Ref` on the property graph of
that scope. The query passes the checker's tests (`PartOk`, `SingleNm`, `SameWidth`), every
property it reads has at most one Value on an element, and no two different definitions share a
hashed id. -/
theorem cypher_translate_sound (H : Bytes → Bytes) (h : Id) (env : Sparql.Env) (q : Query) (cq : Compiled) (labels : List Id)
    (hp : ∀ p ∈ parts q, PartOk p) (nm : ∀ p ∈ parts q, SingleNm env labels p) (hw : SameWidth env q) (hn : NoClash H h (queryDefs env q))
    (hc : translate H h env q = .ok cq) (g : Graph) (a : AsOf) (s : Scope) (hs : isContextB (Metastrudel.view g a) s = true)
    (sv : ∀ p ∈ parts q, SingleProps (refCtx env (Metastrudel.view g a) s labels) p) :
    ∀ row, row ∈ compiledRows h cq g a s ↔ row ∈ Ref.evalUnmodified (refCtx env (Metastrudel.view g a) s labels) q := by
  rw [translate_eq] at hc
  dsimp only [finish] at hc
  split at hc
  · cases hc
  · cases hc
    generalize hrun : ((((q.first :: q.rest.map (·.2)).mapM trSingle).run env).run {}) = run at *
    obtain ⟨rs, st⟩ := run
    dsimp only at *
    generalize hdefs : (st.defs.push _ : Array PDef) = defs at *
    have e : defs.toList = queryDefs env q := by unfold queryDefs; dsimp only; rw [hrun, ← hdefs]
    generalize st.display = display at *
    have hn' : NoClash H h defs.toList := e ▸ hn
    have fine : DefsFine defs.toList := e ▸ query_defsFine env q hp hw
    obtain ⟨I, hI, hD⟩ := program_model H h display defs hn' fine g a
    have hR := program_runs H h display defs hn' fine h
    have hf : ∀ s ts, ¬ denIds (nameDefs H h display defs).2.1 I Eval.Builtin.fail s ts := fun s ts hh => by
      have hb : isBuiltin Eval.Builtin.fail := by unfold isBuiltin; decide
      simp only [denIds, subId_small _ hb] at hh
      obtain ⟨_, dc, hdc, hh, _⟩ := (perfect_eq hR hI s _ ts).mp hh
      exact near_not_builtin (hh ▸ program_near H h display defs hn' h dc hdc) hb
    obtain ⟨w, ew, _, _, d1, d2⟩ := (parts_sem (env := env) (labels := labels) hD hs hf (c := refCtx env (Metastrudel.view g a) s labels) ⟨rfl, fun _ => rfl, rfl⟩ (parts q)
      (fun p hm => ⟨hp p hm, nm p hm, sv p hm⟩) start_ok).at_ (a := rs) (t := st) hrun
    have hF : w.s.defs.toList <+: defs.toList := by rw [ew, ← hdefs, Array.toList_push]; exact List.prefix_append _ _
    have rows := d2 hF
    have wd : ∀ r ∈ rs, r.2.2.1.length = widthOf env q := fun r hr => hw r (by unfold partsOf; rw [hrun]; exact hr)
    have shape : (firstPart (q.first :: q.rest.map (·.2)) rs).1.length = widthOf env q := by
      cases rs with
      | nil =>
        have : widthOf env q = 0 := by unfold widthOf partsOf; rw [hrun]; rfl
        rw [this]; rfl
      | cons r rs =>
        obtain ⟨x1, x2, x3, x4⟩ := r
        have k := (d1 _ (List.mem_cons_self ..)).2.xs
        have k' := wd _ (List.mem_cons_self ..)
        dsimp only at k k'
        simp only [firstPart, List.length_zipIdx, List.length_map]; omega
    have hj : st.defs.size < defs.size := by rw [← hdefs, Array.size_push]; omega
    have sz : defs.size = st.defs.size + 1 := by rw [← hdefs, Array.size_push]
    have hent := nameDefs_entry H h display defs sz
    have hnear : Near ((nameDefs H h display defs).2.1.back?.getD 0) := by
      have hm := List.mem_of_getElem? hent
      generalize (nameDefs H h display defs).2.1.back?.getD 0 = y at hm
      rw [nameDefs_eq, (named_fold H h display defs.toList [] #[] []).1] at hm
      obtain ⟨x, hx, e⟩ := List.mem_map.mp (by simpa using hm : y ∈ (namedFrom H h #[] defs.toList).map (·.1))
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨_, _, _, ex, _⟩ := named_get H h _ _ i x hi
      rw [← e, ex]; exact auxPred_near _ _ _ _
    have hden : ∀ ts, denIds (nameDefs H h display defs).2.1 I (ph st.defs.size) s ts ↔ (s, (nameDefs H h display defs).2.1.back?.getD 0, ts) ∈ I := fun ts => by
      simp only [denIds, subId_ph _ hent]
    have hof : (nameDefs H h display defs).2.1.back?.getD 0 ≠ Eval.Builtin.of := fun e => by
      refine near_not_builtin hnear ?_; rw [e]; unfold isBuiltin; decide
    have look : defs.toList[st.defs.size]? = some ⟨rs.map fun r => (r.1, r.2.1), ((rs.map fun r => (r.1, r.2.1)).head?.map (·.1.length)).getD 0⟩ := by
      rw [Array.getElem?_toList, ← hdefs, Array.getElem?_push_size]
    have eq := hD st.defs.size _ look s
    simp only [List.mem_map, Derives] at eq
    intro row
    unfold compiledRows
    simp only [List.mem_map, shape]
    show _ ↔ row ∈ (parts q).flatMap _
    rw [← rows row]
    constructor
    · rintro ⟨ts, hts, rfl⟩
      obtain ⟨_, hi⟩ := (mem_answers_read hR hI hs h hof _ ts).mp hts
      obtain ⟨_, _, ⟨r, hr, rfl⟩, ρ, sat, av⟩ := (eq ts).mp ((hden ts).mpr hi)
      rw [arg_vals (d1 r hr).2.arg] at av; subst av
      exact ⟨r, hr, ρ, sat, rfl⟩
    · rintro ⟨r, hr, ρ, sat, rfl⟩
      refine ⟨r.1.map (tval ρ), (mem_answers_read hR hI hs h hof _ _).mpr ⟨?_, (hden _).mp ((eq _).mpr ⟨hs, _, ⟨r, hr, rfl⟩, ρ, sat, (arg_vals (d1 r hr).2.arg _).mpr rfl⟩)⟩, rfl⟩
      rw [List.length_map, (d1 r hr).2.len, wd r hr]

end Metastrudel.Frontend.Cypher
