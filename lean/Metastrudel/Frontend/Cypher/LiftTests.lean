import Metastrudel.Frontend.Cypher.Lift
import Metastrudel.Frontend.Cypher.TranslateTests

/-!
# Printing back Cypher: round trips

Task 4.4 of `add-query-frontends`. Every query of the golden translation corpus and of the
accepted grammar corpus, and the extra queries below, is translated, lifted, and translated
again from the lifted AST and from its printed text; each must give the same Compiled query
(`sameCompiled`).
-/
namespace Metastrudel.Frontend.Cypher.LiftTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Cypher Metastrudel.Frontend.Cypher.CheckTests
open Metastrudel.Frontend.Cypher.TranslateTests (compileSrc queries)
open Metastrudel.Frontend.Sparql.TranslateTests (home)

def nm (x : Id) : String := "i" ++ Query.idHex x

def viaAst (src : String) : Bool :=
  match compileSrc src with
  | .error _ => false
  | .ok c =>
    match Lift.lift nm c with
    | none => false
    | some (q, nt) =>
      match translate blake3 home { nt } q with
      | .ok c2 => Lift.sameCompiled c c2
      | .error _ => false

def viaText (src : String) : Bool :=
  match compileSrc src with
  | .error _ => false
  | .ok c =>
    match Lift.lift nm c with
    | none => false
    | some (q, nt) =>
      match check { nt } (print q) with
      | .error _ => false
      | .ok q' =>
        match translate blake3 home { nt } q' with
        | .ok c2 => Lift.sameCompiled c c2
        | .error _ => false

/-- Programs of several plain clauses, filters that mix classes, undirected and multi-type
relationships, aliases and unions. -/
def extra : List String := [
  "MATCH (a) WHERE a.x = 1 MATCH (a)-[:t]->(b) RETURN b",
  "MATCH (a)-[:t]->(b) MATCH (b)-[:u]->(c) RETURN c",
  "MATCH (a)-[:t]->(b), (b)-[:u]->(c) RETURN c",
  "MATCH (a:Person) MATCH (b:Person) RETURN a, b",
  "MATCH (a)-[:t {w: 1}]->(b:Person {name: 'x'}) RETURN a, b",
  "MATCH (a)-[r]->(b) RETURN r",
  "MATCH (a)<-[:t|u]-(b) RETURN a",
  "MATCH (a) WHERE a.x > 1 AND (a.y = 2 OR a.z = 3) RETURN a",
  "MATCH (a) WHERE NOT (a.x = 1 OR a.y = 2) RETURN a",
  "MATCH (a:Person) RETURN a.x AS z, a ORDER BY z",
  "MATCH (a:Person) RETURN a UNION MATCH (a:Person) WHERE a.x = 1 RETURN a"]

-- @tg: verifies:: [[openspec:frontends#Printing back#Round trip through text]] {level: unit}
#guard viaText "MATCH (p:Person) WHERE p.age > 30 RETURN p, p.name"
#guard viaAst "MATCH (p:Person) WHERE p.age > 30 RETURN p, p.name"

#guard queries.all viaAst
#guard queries.all viaText
#guard (lines acceptedCorpus).all viaAst
#guard (lines acceptedCorpus).all viaText
#guard extra.all viaAst
#guard extra.all viaText

-- a lifted query keeps the modifiers and the aliases
#guard match compileSrc "MATCH (a:Person) RETURN a.x AS z, a ORDER BY z DESC SKIP 1 LIMIT 2" with
  | .ok c => (Lift.lift nm c).any fun (q, _) =>
      q.first.skip.map (·.1) == some 1 && q.first.limit.map (·.1) == some 2 &&
      q.first.items.map (fun i => i.alias.map (·.name)) == [some "z", none]
  | .error _ => false

end Metastrudel.Frontend.Cypher.LiftTests
