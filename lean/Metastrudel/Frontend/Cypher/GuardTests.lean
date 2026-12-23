import Metastrudel.Frontend.Cypher.GuardQuery
import Metastrudel.Frontend.Cypher.TranslateTests

/-!
# The Cypher `translate_guarded` says something

`add-query-frontends-proofs` 2.1. Its hypotheses hold for every query of the golden file and of the
accepted corpus. `Sparql/GuardTests.lean` proves that a program that uses a filler without its flag
test keeps no layouts at all.
-/
namespace Metastrudel.Frontend.Cypher.GuardTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Cypher
  Metastrudel.Frontend.Cypher.TranslateTests Metastrudel.Frontend.Cypher.CheckTests
open Metastrudel.Frontend.Sparql.TranslateTests (home)

/-- The hypotheses of `translate_guarded` for the query `src`. -/
def hypsHold (src : String) : Option Bool :=
  let env := corpusEnv src
  (Cypher.check env src).toOption.map fun (q : Cypher.Query) =>
    (q.first :: q.rest.map (·.2)).all (fun p => decide (PartOk p)) && decide (SameWidth env q) && decide (NoClash blake3 home (Cypher.queryDefs env q))

#guard queries.all fun s => (hypsHold s).getD true
#guard (lines acceptedCorpus).all fun s => hypsHold s == some true

-- Optional parts that read an optional variable, a path predicate in one, and a union.
#guard ["MATCH (a:Person) OPTIONAL MATCH (a)-[:knows]->(b) OPTIONAL MATCH (a)<-[:knows]-(c) WHERE b.age > 1 RETURN a, b.age, c",
  "MATCH (a:Person) OPTIONAL MATCH (a)-[:knows]->(b) WHERE NOT (b)-[:knows]->(:Person) RETURN *",
  "MATCH (a)-[:knows]->(b) RETURN a.age AS x UNION MATCH (a:Person) OPTIONAL MATCH (a)-->(c) RETURN c AS x"].all
    fun s => hypsHold s == some true

-- A path predicate over a variable that may be null does not pass.
#guard hypsHold "MATCH (a) OPTIONAL MATCH (a)-[:knows]->(b) MATCH (c) WHERE (b)-[:knows]->(c) RETURN a" == none

end Metastrudel.Frontend.Cypher.GuardTests
