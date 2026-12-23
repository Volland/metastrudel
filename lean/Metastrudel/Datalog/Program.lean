import Metastrudel.Datalog.Supported
import Metastrudel.Datalog.Sat

/-!
# The equation of a safe program

`perfect_eq`: in the perfect model of a safe stratified program a predicate holds of a tuple
in a scope exactly when some clause of it has a valuation that satisfies its body in that
model and gives the tuple. Neither strata, nor the fixpoint, nor the order of a body is left.
-/
namespace Metastrudel.Datalog

open AdomProof FuelProof PerfProof SatProof

/-- A clause whose body passes the binding check and binds its head. -/
def DClause.Runs (c : DClause) : Prop :=
  ∃ B, Lit.okAfterL [] c.body = some B ∧ ∀ i ∈ c.args.flatMap DTerm.vars, i ∈ B

/-- What a program must satisfy for its equation. -/
structure Runs (P : List DClause) : Prop where
  arity : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length
  noOf : ∀ c ∈ P, c.head ≠ Eval.Builtin.of
  clause : ∀ c ∈ P, c.Runs

/-- The model as an environment: positive and negative reads see the same facts. -/
def modelEnv (P : List DClause) (V : List Element) (I : FactSet) : Env := ⟨V, adom P V, I, I⟩

theorem perfect_factsIn {P : List DClause} {g : Graph} {a : AsOf} {I : FactSet}
    (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.head = c'.head → c.args.length = c'.args.length) (hI : IsPerfect P g a I) :
    ∀ f ∈ I, ∀ t ∈ f.2.2, t ∈ adom P (view g a) := by
  obtain ⟨S, hS, _⟩ := id hI
  have hP := naive_isPerfect P g a h1 (stratify_stratified P S hS)
  intro f hf
  have hf' := (perfect_unique P g a I _ hI hP f).1 hf
  exact (naiveWith_ok P g a (allPairs P (view g a)) (naiveFuel P g a (allPairs P (view g a)))
    (setup_el P g a) (fun _ h => h) (setup_Ds P g a (allPairs P (view g a)) (allPairs_ctx P (view g a)))
    (setup_P P g a) f hf').2

theorem modelEnv_ok {P : List DClause} {g : Graph} {a : AsOf} {I : FactSet} (hR : Runs P) (hI : IsPerfect P g a I) :
    EOK (adom P (view g a)) (modelEnv P (view g a) I) where
  v := vok_of_el (setup_el P g a)
  dom := fun _ h => h
  pos := perfect_factsIn hR.arity hI
  neg := perfect_factsIn hR.arity hI

theorem perfect_eq {P : List DClause} {g : Graph} {a : AsOf} {I : FactSet} (hR : Runs P) (hI : IsPerfect P g a I)
    (s : Scope) (p : Id) (ts : List Term) :
    (s, p, ts) ∈ I ↔ isContextB (view g a) s = true ∧ ∃ c ∈ P, c.head = p ∧
      ∃ ρ : Nat → Term, Lit.SatL (modelEnv P (view g a) I) false s (tot ρ) c.body ∧
        c.args.mapM (·.get s (tot ρ)) = some ts := by
  rw [perfect_supported hR.noOf hI]
  refine and_congr_right fun hs => exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  obtain ⟨B, hB, hv⟩ := hR.clause c hc
  refine mem_evalClause (E := modelEnv P (view g a) I) (modelEnv_ok hR hI) ?_ ?_ hB hv ts
  · exact setup_Ds P g a [(s, p)] (by simpa using hs) (s, p) (by simp)
  · intro u hu
    exact setup_P P g a c hc u (by simp only [DClause.consts, List.mem_append]; exact Or.inr hu)

end Metastrudel.Datalog
