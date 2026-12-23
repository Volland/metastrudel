import Metastrudel.Datalog.SccWise

/-!
# The perfect model is supported

A fact is in the perfect model exactly when a clause of its predicate derives it from the
model itself. The stratum-by-stratum definition is what makes the model exist and unique;
this equation is what a proof about a particular program reads (`sparql_translate_sound`).
-/
namespace Metastrudel.Datalog

open AdomProof FuelProof PerfProof DemandProof ClosureProof SccProof

/-- A stratum's facts are derived in one step from themselves and the lower strata. -/
theorem step_supported {P : List DClause} {V : List Element} {dom : List Term} {D : List (Scope × Id)}
    {ps : List Id} {lower H : FactSet}
    (hc : FSub (tpOn (clausesOn ps P) V dom (pairsOn ps D) lower (lower ++ H)) H)
    (hl : ∀ K, FSub (tpOn (clausesOn ps P) V dom (pairsOn ps D) lower (lower ++ K)) K → FSub H K) :
    FSub H (tpOn (clausesOn ps P) V dom (pairsOn ps D) lower (lower ++ H)) := by
  apply hl
  apply tpOn_mono
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact List.mem_append.2 (Or.inl h)
  · exact List.mem_append.2 (Or.inr (hc x h))

theorem perfect_supported {P : List DClause} {g : Graph} {a : AsOf} {I : FactSet}
    (hOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of) (hI : IsPerfect P g a I)
    (s : Scope) (p : Id) (ts : List Term) :
    (s, p, ts) ∈ I ↔ isContextB (view g a) s = true ∧
      ∃ c ∈ P, c.head = p ∧ ts ∈ evalClause ⟨view g a, adom P (view g a), I, I⟩ s c := by
  obtain ⟨S, hS, hD, hk⟩ := hI
  -- one stratum's step reads what the model says
  have key : ∀ k (_ : k < S.length), p ∈ (S.getD k []).flatten → ∀ c ∈ P, c.head = p →
      (ts ∈ evalClause ⟨view g a, adom P (view g a),
          onPreds (S.take k).flatten.flatten I ++ onPreds (S.getD k []).flatten I,
          onPreds (S.take k).flatten.flatten I⟩ s c ↔
        ts ∈ evalClause ⟨view g a, adom P (view g a), I, I⟩ s c) := by
    intro k hkl hp c hc hh
    refine evalClause_loc2 ⟨view g a, adom P (view g a),
          onPreds (S.take k).flatten.flatten I ++ onPreds (S.getD k []).flatten I,
          onPreds (S.take k).flatten.flatten I⟩ ⟨view g a, adom P (view g a), I, I⟩
      (fun q => q ∈ (S.getD k []).flatten ∨ q ∈ (S.take k).flatten.flatten)
      (fun q => q ∈ (S.take k).flatten.flatten) ⟨rfl, rfl, ?_, ?_⟩ s c ?_ ts
    · intro f hf
      simp only [List.mem_append, mem_onPreds]
      constructor
      · intro h; exact hf.elim (fun h' => Or.inr ⟨h, h'⟩) (fun h' => Or.inl ⟨h, h'⟩)
      · rintro (h | h) <;> exact h.1
    · intro f hf
      simp only [mem_onPreds]
      exact ⟨fun h => ⟨h, hf⟩, fun h => h.1⟩
    · intro q n hqn _
      exact stratum_dep P S hS hOf hkl hc (hh ▸ hp) q n hqn
  have hstr : p ∈ nodes P → ∃ k, ∃ (_ : k < S.length), p ∈ (S.getD k []).flatten := by
    intro hp
    obtain ⟨k, hkl, hpk⟩ := node_stratum P S hS hp
    exact ⟨k, hkl, by rwa [getD_of_lt _ _ hkl]⟩
  constructor
  · intro hf
    have hpair := hD _ hf
    have hctx := allPairs_ctx P (view g a) _ hpair
    refine ⟨hctx, ?_⟩
    have hpn : p ∈ nodes P := by
      unfold allPairs at hpair
      obtain ⟨s', _, h⟩ := List.mem_flatMap.1 hpair
      obtain ⟨q, hq, he⟩ := List.mem_map.1 h
      cases he
      exact hq
    obtain ⟨k, hkl, hp⟩ := hstr hpn
    obtain ⟨hc, hl⟩ := hk k hkl
    have h := step_supported hc hl _ (mem_onPreds.2 ⟨hf, hp⟩)
    obtain ⟨_, _, c, hcP, hh, hev⟩ := mem_tpOn_cl.1 h
    exact ⟨c, hcP, hh, (key k hkl hp c hcP hh).1 hev⟩
  · rintro ⟨hctx, c, hcP, hh, hev⟩
    have hpn : p ∈ nodes P := hh ▸ head_mem_nodes hcP (hOf c hcP)
    obtain ⟨k, hkl, hp⟩ := hstr hpn
    obtain ⟨hc, _⟩ := hk k hkl
    have h := hc (s, p, ts) (mem_tpOn_cl.2
      ⟨hp, mem_allPairs (ctx_mem_universe hctx) hpn, c, hcP, hh, (key k hkl hp c hcP hh).2 hev⟩)
    exact (mem_onPreds.1 h).1

end Metastrudel.Datalog
