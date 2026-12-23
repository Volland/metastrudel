import Metastrudel.Frontend.Sparql.Fragment

/-!
# A translated SPARQL query is not recursive

`add-query-frontends-proofs` 1.1. `sparql_translate_nonrecursive` ranks the predicates of a
translation so that every Call goes to a lower one. It needs no hypothesis on the hash:
`nameDefs` adds the clauses of a definition only when its id is new, and a body calls only ids
given before it, or ids no definition can have.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal Clause)

/-- Some ranking of the predicates decreases along every Call from one clause to another. -/
def NonRecursive (cs : List Clause) : Prop :=
  ∃ rank : Id → Nat, ∀ c ∈ cs, ∀ p ∈ clauseCalls c, (∃ d ∈ cs, d.pred = p) → rank p < rank c.pred

/-! ## Calls under renaming and substitution -/

mutual
theorem goalCalls_rename (r : Nat → Nat) : ∀ g : Goal, goalCalls (Query.Goal.rename r g) = goalCalls g
  | .match_ _ | .call _ _ => rfl
  | .or a b => by simp only [Query.Goal.rename, goalCalls, goalsCalls_rename r a, goalsCalls_rename r b]
  | .not b | .pi _ b | .sigma _ b | .within _ b => by simp only [Query.Goal.rename, goalCalls, goalsCalls_rename r b]
  | .hyp a b => by simp only [Query.Goal.rename, goalCalls, clausesCalls_rename r a, goalsCalls_rename r b]
theorem goalsCalls_rename (r : Nat → Nat) : ∀ gs : List Goal, goalsCalls (Query.Goal.renameL r gs) = goalsCalls gs
  | [] => rfl
  | g :: gs => by simp only [Query.Goal.renameL, goalsCalls, goalCalls_rename r g, goalsCalls_rename r gs]
theorem clausesCalls_rename (r : Nat → Nat) : ∀ cs : List Clause, clausesCalls (Query.Clause.renameL r cs) = clausesCalls cs
  | [] => rfl
  | .mk _ _ b :: cs => by
    simp only [Query.Clause.renameL, Query.Clause.rename, clausesCalls, goalsCalls_rename r b, clausesCalls_rename r cs]
end

mutual
theorem goalCalls_subst (f : Id → Id) : ∀ (g : Goal) (p : Id), p ∈ goalCalls (substG f g) →
    p ∈ goalCalls g ∨ ∃ q ∈ goalCalls g, p = f q
  | .match_ _, p, h => by simp [substG, goalCalls] at h
  | .call q _, p, h => by simp [substG, goalCalls] at h; exact Or.inr ⟨q, by simp [goalCalls], h⟩
  | .or a b, p, h => by
    simp only [substG, goalCalls, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases goalsCalls_subst f a p h with h | ⟨q, h, e⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨q, Or.inl h, e⟩
    · rcases goalsCalls_subst f b p h with h | ⟨q, h, e⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨q, Or.inr h, e⟩
  | .not b, p, h | .pi _ b, p, h | .sigma _ b, p, h | .within _ b, p, h => by
    simp only [substG, goalCalls] at h ⊢; exact goalsCalls_subst f b p h
  | .hyp a b, p, h => by
    simp only [substG, goalCalls, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases goalsCalls_subst f b p h with h | ⟨q, h, e⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨q, Or.inr h, e⟩
theorem goalsCalls_subst (f : Id → Id) : ∀ (gs : List Goal) (p : Id), p ∈ goalsCalls (substL f gs) →
    p ∈ goalsCalls gs ∨ ∃ q ∈ goalsCalls gs, p = f q
  | [], p, h => by simp [substL, goalsCalls] at h
  | g :: gs, p, h => by
    simp only [substL, goalsCalls, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases goalCalls_subst f g p h with h | ⟨q, h, e⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨q, Or.inl h, e⟩
    · rcases goalsCalls_subst f gs p h with h | ⟨q, h, e⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨q, Or.inr h, e⟩
end

/-! ## The ids of definitions -/

/-- An id no definition gets: a builtin or a placeholder. -/
def Far (p : Id) : Prop := p.raw < 2 ^ 127 ∨ 2 ^ 128 ≤ p.raw

def Near (p : Id) : Prop := 2 ^ 127 ≤ p.raw ∧ p.raw < 2 ^ 128

theorem Near.not_far {p : Id} (h : Near p) : ¬ Far p := by
  unfold Near at h; unfold Far; omega

theorem auxPred_near (H : Bytes → Bytes) (h : Id) (d : AuxDef) (k : Nat) : Near (auxPred H h d k) := by
  refine ⟨auxPred_ge H h d k, ?_⟩
  unfold auxPred Query.localId contentId
  exact hashToId_lt _

theorem phBase_far {p : Id} (h : phBase ≤ p.raw) : Far p := by
  have : 2 ^ 128 ≤ phBase := by unfold phBase; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact Or.inr (by omega)

/-- After naming, a body calls an id given before, or one no definition gets. -/
theorem sub_calls (ids : Array Id) (body : List Goal) (hb : CallsOk body) (p : Id)
    (hp : p ∈ goalsCalls (substL (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) body)) :
    Far p ∨ p ∈ ids := by
  have far : ∀ q, CallOk q → Far q := fun q hq => hq.elim phBase_far Or.inl
  rcases goalsCalls_subst _ body p hp with h | ⟨q, h, e⟩
  · exact Or.inl (far p (hb p h))
  · by_cases hq : phBase ≤ q.raw
    · simp only [hq, ite_true] at e
      rcases getD_mem_or ids (q.raw - phBase) q with g | g
      · rw [e, g]; exact Or.inl (phBase_far hq)
      · rw [e]; exact Or.inr g
    · simp only [hq, ite_false] at e
      rw [e]; exact Or.inl (far q (hb q h))

/-- What `nameDefs` keeps: the clauses so far call lower ids, in the order the ids were given. -/
def Ranked (ids : Array Id) (cls : List Clause) : Prop :=
  (∀ x ∈ ids, Near x) ∧ ∀ c ∈ cls, c.pred ∈ ids ∧
    ∀ p ∈ clauseCalls c, Far p ∨ (p ∈ ids ∧ ids.toList.idxOf p < ids.toList.idxOf c.pred)

theorem idxOf_push {ids : Array Id} {x p : Id} (h : p ∈ ids) : (ids.push x).toList.idxOf p = ids.toList.idxOf p := by
  rw [Array.toList_push, List.idxOf_append, if_pos (Array.mem_toList_iff.mpr h)]

theorem Ranked.push {ids : Array Id} {cls : List Clause} (h : Ranked ids cls) (x : Id) (hx : Near x) :
    Ranked (ids.push x) cls := by
  refine ⟨fun y hy => ?_, fun c hc => ?_⟩
  · rcases Array.mem_push.mp hy with hy | rfl
    · exact h.1 y hy
    · exact hx
  · obtain ⟨h1, h2⟩ := h.2 c hc
    refine ⟨Array.mem_push.mpr (Or.inl h1), fun p hp => (h2 p hp).imp id fun ⟨a, b⟩ => ⟨Array.mem_push.mpr (Or.inl a), ?_⟩⟩
    rw [idxOf_push a, idxOf_push h1]; exact b

theorem nameStep_ranked (H : Bytes → Bytes) (h : Id) (display : List (Nat × String))
    (st : List Clause × Array Id × List Query.Local) (d : PDef) (hst : Ranked st.2.1 st.1)
    (hd : ∀ c ∈ d.clauses, CallsOk c.2) :
    Ranked (nameStep H h display st d).2.1 (nameStep H h display st d).1 := by
  obtain ⟨cls, ids, ls⟩ := st
  simp only at hst
  unfold nameStep
  simp only
  generalize hcan : (d.clauses.map fun (args, body) =>
    match (Metastrudel.Query.canonClause display (Clause.mk auxSelf args
      (substL (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) body))).1 with
    | .mk _ a b => (a, b)).eraseDups = canon
  have near := auxPred_near H h canon d.arity
  split
  · exact hst.push _ near
  · rename_i hnew
    have hnew : auxPred H h canon d.arity ∉ ids := by simpa using hnew
    have old := hst.push _ near
    refine ⟨old.1, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact old.2 c hc
    · simp only [auxClauses, AuxDef.clauses, List.mem_map] at hc
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := hc
      refine ⟨Array.mem_push.mpr (Or.inr rfl), fun p hp => ?_⟩
      rw [← hcan, List.mem_eraseDups, List.mem_map] at hab
      obtain ⟨⟨args, body⟩, hcl, e⟩ := hab
      have hb : b = Query.Goal.renameL (Query.renum (Query.sites (Clause.mk auxSelf args
          (substL (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) body)).evs))
          (substL (fun p : Id => if phBase ≤ p.raw then ids.getD (p.raw - phBase) p else p) body) := (congrArg Prod.snd e).symm
      have hp' : p ∈ goalsCalls b := hp
      rw [hb, goalsCalls_rename] at hp'
      refine (sub_calls ids body (hd _ hcl) p hp').imp id fun hm => ⟨Array.mem_push.mpr (Or.inl hm), ?_⟩
      show _ < (ids.push _).toList.idxOf (auxPred H h canon d.arity)
      rw [idxOf_push hm, Array.toList_push, List.idxOf_append, if_neg (fun h => hnew (Array.mem_toList_iff.mp h))]
      have := List.idxOf_lt_length_iff.mpr (Array.mem_toList_iff.mpr hm)
      omega

theorem nameDefs_nonrecursive (H : Bytes → Bytes) (h : Id) (display : List (Nat × String)) (defs : Array PDef)
    (hd : ∀ d ∈ defs.toList, ∀ c ∈ d.clauses, CallsOk c.2) : NonRecursive (nameDefs H h display defs).1 := by
  rw [nameDefs_eq]
  have key : ∀ (ds : List PDef) (st : List Clause × Array Id × List Query.Local), Ranked st.2.1 st.1 →
      (∀ d ∈ ds, ∀ c ∈ d.clauses, CallsOk c.2) →
      Ranked (ds.foldl (nameStep H h display) st).2.1 (ds.foldl (nameStep H h display) st).1 := by
    intro ds
    induction ds with
    | nil => intro st hst _; exact hst
    | cons d ds ih =>
      intro st hst hd
      exact ih _ (nameStep_ranked H h display st d hst (hd d (by simp))) fun x hx => hd x (List.mem_cons_of_mem _ hx)
  have r := key defs.toList ([], #[], []) ⟨by simp, by simp⟩ hd
  refine ⟨fun p => (defs.toList.foldl (nameStep H h display) ([], #[], [])).2.1.toList.idxOf p, fun c hc p hp hdef => ?_⟩
  obtain ⟨d, hd, rfl⟩ := hdef
  rcases (r.2 c hc).2 _ hp with far | ⟨_, lt⟩
  · exact absurd far (r.1 _ (r.2 d hd).1).not_far
  · exact lt

-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: proof}
/-- A successful translation is not recursive, so no negation is part of a cycle. -/
theorem sparql_translate_nonrecursive (H : Bytes → Bytes) (h : Id) (env : Env) (q : Sparql.Query) (c : Compiled)
    (hc : translate H h env q = .ok c) : NonRecursive c.program.clauses := by
  have key := query_defs_ok (fuelOf q) env q env {} (by intro d hd; simp at hd) ⟨by simp [TableOk], by simp [EnvOk]⟩
  unfold translate at hc
  simp only [run_bind, run_get, run_pure] at hc key
  split at hc
  · cases hc
  · cases hc
    refine nameDefs_nonrecursive H h _ _ fun d hd c hc => ?_
    obtain ⟨_, _, _, ⟨_, _, _, hk⟩, _⟩ := key.1 d hd c hc
    exact hk

end Metastrudel.Frontend.Sparql
