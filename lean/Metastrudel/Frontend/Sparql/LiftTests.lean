import Metastrudel.Frontend.Sparql.Lift
import Metastrudel.Frontend.Sparql.TranslateTests

/-!
# Lifting: round trips over the corpus

Task 3.4 (add-query-frontends). `translate (lift c) = c` for every query of the translation
corpus that `lift` reads, and `lift` reads the flat queries. The rest of the corpus is outside
the first stage of `lift` and gives `none`.
-/
namespace Metastrudel.Frontend.Sparql.LiftTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Sparql.Tests
open Metastrudel.Frontend.Sparql.TranslateTests

/-- `translate` of the lifted query equals the compiled query. -/
def roundTrips (src : String) : Bool :=
  match compileSrc src with
  | .error _ => true
  | .ok c =>
    match lift c with
    | none => true
    | some q => match translate blake3 home (corpusEnv src) q with
      | .ok c' => c' == c
      | .error _ => false

/-- The queries `lift` reads. -/
def lifted (src : String) : Bool := (compileSrc src).toOption.bind lift |>.isSome

-- @tg: verifies:: [[openspec:frontends#Printing back]] {level: unit}
#guard queries.all roundTrips
#guard (queries.filter lifted).length ≥ 3

def flat : List String := [
  PFX ++ "SELECT ?x WHERE { ?x ms:owner ?y }",
  PFX ++ "SELECT ?x ?y WHERE { ?x ms:owns ?y }",
  PFX ++ "SELECT ?x WHERE { ?x a ms:Person }",
  PFX ++ "SELECT ?x ?p WHERE { ?x ?p ms:o }",
  PFX ++ "SELECT ?x ?y WHERE { ?x ms:a ?y FILTER(?y > 3) } ORDER BY DESC(?y) LIMIT 5 OFFSET 2",
  PFX ++ "SELECT ?x WHERE { ?x ms:a \"s\" . ?x ms:b true }",
  PFX ++ "ASK { ms:alice a ms:Person }"]

#guard flat.all lifted
#guard flat.all roundTrips

-- Programs outside the stage are not lifted.
#guard !lifted (PFX ++ "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }")
#guard !lifted (PFX ++ "SELECT ?x WHERE { { ?x ms:a ?y } UNION { ?x ms:b ?z } }")

end Metastrudel.Frontend.Sparql.LiftTests
