import Metastrudel.Frontend.Sparql.CoverAll
import Metastrudel.Frontend.Sparql.SubstSafe
import Metastrudel.Frontend.Sparql.OkWalk

/-!
# A translated SPARQL query is safe Datalog

`add-query-frontends-proofs` 1.1. `sparql_translate_fragment`: every clause of a successful
translation is in the Datalog fragment, so it is ordered safe (ADR 0054). That the program is
not recursive is a separate statement, still open.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Datalog
open Metastrudel.Query (Goal Clause)

/-- A definition the translator closes is a clause of the fragment. -/
theorem ClauseOk.inFragment {c : List QTerm × List Goal} (h : ClauseOk c) (home p : Id) :
    InFragment home (Clause.mk p c.1 c.2) := by
  obtain ⟨as, B', h1, h2, h3⟩ := h
  exact inFragment_of_GOk home p c.1 c.2 as B' h1 h2 h3

/-! ## The entry -/

theorem entryOf_ok {goals : List Goal} {fe : FEnv} (q : Sparql.Query) :
    HoareS (fun s => GroupOk [] s (goals, fe)) (entryOf q fe)
      (fun _ r => (∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) := by
  unfold entryOf
  have hG : ∀ s t, Grows s t → GroupOk [] s (goals, fe) → GroupOk [] t (goals, fe) := fun s t hg h => h.grows s t hg
  refine HoareS.bind (Q := fun s (r : List QTerm × List (Name × Nat)) =>
    ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) ∧ GroupOk [] s (goals, fe)) ?_ fun r => HoareS.pure _ fun _ h => h.1
  refine HoareS.pre (HoareS.forIn (Inv := fun s (r : List QTerm × List (Name × Nat)) =>
    ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) ∧ GroupOk [] s (goals, fe)) _ (projected q) ([], []) ?_)
    fun s h => And.intro ⟨by simp, by simp [tvars]⟩ h
  intro v _ r
  refine HoareS.bind (HoareS.varOf' (F := fun s => ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) ∧
    GroupOk [] s (goals, fe)) (fun s t hg h => ⟨h.1, hG s t hg h.2⟩) v) fun x => ?_
  -- two more arguments over the group
  have add : ∀ a b : QTerm, NoFn a → NoFn b → termVars a ⊆ goalsBinds goals → termVars b ⊆ goalsBinds goals →
      ((∀ t ∈ r.1, NoFn t) ∧ tvars r.1 ⊆ goalsBinds goals) →
      (∀ t ∈ r.1 ++ [a, b], NoFn t) ∧ tvars (r.1 ++ [a, b]) ⊆ goalsBinds goals := by
    intro a b ha hb va vb h
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact h.1 t ht
      · simp at ht; rcases ht with rfl | rfl <;> assumption
    · rw [tvars_append]
      refine List.append_subset.mpr ⟨h.2, ?_⟩
      rw [show tvars [a, b] = termVars a ++ (termVars b ++ []) from rfl, List.append_nil]
      exact List.append_subset.mpr ⟨va, vb⟩
  dsimp only
  split
  · rename_i f hf
    refine HoareS.pure _ fun s h => ⟨?_, h.2.2⟩
    obtain ⟨h1, h2, y, h3, h4⟩ := h.2.2.env _ (lookup_mem _ _ _ hf)
    rw [h.1] at h3; cases h3
    exact add f (.var x) h1 trivial (by simpa [goalsBinds] using h2) (by simpa [goalsBinds, termVars] using h4) h.2.1
  · exact HoareS.pure _ fun s h => ⟨add ff ff trivial trivial (by simp [ff, termVars]) (by simp [ff, termVars]) h.2.1, h.2.2⟩

/-! ## The query -/

/-- Every definition of a translated query, its entry included, is fine. -/
theorem query_defs_ok (n : Nat) (env : Env) (q : Sparql.Query) :
    HoareS (fun s => TableOk s ∧ EnvOk s [] (goalsBinds []))
      (do let r ← trElts n [] [] [] q.where_
          let a ← entryOf q r.2
          let _ ← newDef [(a.1, orderGoals r.1)] a.1.length
          get : TM TS) (fun s t => t = s) := by
  refine HoareS.bind ((translator_ok n).2.2 [] [] [] q.where_ (Cover.nil _)) fun r => ?_
  refine HoareS.use fun s0 h0 => ?_
  refine HoareS.bind (entryOf_ok q) fun a => ?_
  refine HoareS.bind (HoareS.newDef' (F := fun _ => (∀ t ∈ a.1, NoFn t) ∧ tvars a.1 ⊆ goalsBinds r.1) (fun _ _ _ h => h) _ _
    fun s h c hc => ?_) fun _ => fun env s hs _ => ⟨hs, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
  exact ClauseOk.of_cover h.1 h0.cover h.2

-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: proof}
/-- Every clause of a successful translation is in the Datalog fragment: it lowers and is safe
in stored order. -/
theorem sparql_translate_fragment (H : Bytes → Bytes) (h : Id) (env : Env) (q : Sparql.Query) (c : Compiled)
    (hc : translate H h env q = .ok c) : ∀ cl ∈ c.program.clauses, InFragment h cl := by
  have key := query_defs_ok (fuelOf q) env q env {} (by intro d hd; simp at hd) ⟨by simp [TableOk], by simp [EnvOk]⟩
  unfold translate at hc
  simp only [run_bind, run_get, run_pure] at hc key
  split at hc
  · cases hc
  · cases hc
    refine nameDefs_fragment H h _ _ fun d hd c hc => ?_
    exact ClauseOk.inFragment (key.1 d hd c hc) h auxSelf

end Metastrudel.Frontend.Sparql
