import Metastrudel.Frontend.Sparql.Ref
import Metastrudel.Frontend.Sparql.Translate
import Metastrudel.Frontend.Cypher.Translate
import Metastrudel.Frontend.Cypher.Ref
import Metastrudel.Datalog.Semantics

/-!
# Translation against the reference evaluators, inside Lean

A differential test of design D7 without Rust: build a view (a list of Elements), run
the translated program through the M4 Datalog semantics (`tpOn` stratum by stratum, as
`naive` does, over the view), and compare its rows, as sets, with the rows the reference
evaluator gives on the projection of the same view.
-/
namespace Metastrudel.Frontend.DiffTests

open Metastrudel Metastrudel.Frontend Metastrudel.Datalog

def el (i h t : Nat) (link : Option (Nat × Term)) : Element :=
  ⟨⟨i⟩, ⟨h⟩, ⟨t⟩, link.map (fun (a, o) => (⟨a⟩, o)), default, default⟩

def person : Id := ⟨2000⟩
def knowsT : Id := ⟨2010⟩
def nameT : Id := ⟨2011⟩
def ageT : Id := ⟨2012⟩
def friendT : Id := ⟨2013⟩
def alice : Id := ⟨1001⟩
def bob : Id := ⟨1002⟩
def carol : Id := ⟨1003⟩

/-- The example view: Person, four link types (friend `sub_of` knows), three persons and
their Links. Everything is homed in Root, and evaluated in scope All. -/
def view : List Element :=
  [el 1 1 2 none,
   el 2000 1 2 none, el 2010 1 3 none, el 2011 1 7 none, el 2012 1 7 none, el 2013 1 3 none,
   el 3100 1 12 (some (2013, .ref ⟨2010⟩)),
   el 1001 1 2000 none, el 1002 1 2000 none, el 1003 1 2000 none,
   el 3001 1 2010 (some (1001, .ref ⟨1002⟩)), el 3002 1 2010 (some (1002, .ref ⟨1003⟩)),
   el 3003 1 2011 (some (1001, .val (.int 100))), el 3004 1 2011 (some (1002, .val (.int 200))),
   el 3005 1 2012 (some (1001, .val (.int 30))), el 3006 1 2012 (some (1002, .val (.int 15))),
   el 3007 1 2013 (some (1001, .ref ⟨1003⟩))]

def nt : Query.NameTable :=
  [("Person", person, ⟨0⟩), ("knows", knowsT, ⟨0⟩), ("name", nameT, ⟨0⟩), ("age", ageT, ⟨0⟩),
   ("friend", friendT, ⟨0⟩), ("alice", alice, ⟨0⟩), ("bob", bob, ⟨0⟩), ("carol", carol, ⟨0⟩)]

def env : Sparql.Env := { nt }

def home : Id := ⟨1⟩

/-- The goal clause that reads the entry predicate. -/
def goalClause (entry : Id) (n : Nat) : DClause :=
  ⟨⟨999999⟩, (List.range n).map DTerm.var, [.call entry ((List.range n).map DTerm.var)], home⟩

/-- The rows of a compiled query: its program evaluated over the view in scope All. -/
def runProgram (c : Compiled) : Option (List ResultRow) :=
  let lowered := c.program.clauses.map fun cl => (lower home cl).toOption
  if lowered.any Option.isNone then none else
  let P := lowered.filterMap id
  let n := 2 * c.shape.columns.length
  let D := (nodes P).map fun p => (Scope.all, p)
  let M : FactSet := match stratify P with
    | .ok S => S.foldl (fun low st =>
        let ps := st.flatten
        normFacts (low ++ iter (fun J => tpOn (clausesOn ps P) view (adom P view) (pairsOn ps D) low (low ++ J)) 60 []))
        []
    | .error _ => []
  let tuples := normTuples (evalClause ⟨view, adom P view, M, M⟩ .all (goalClause c.entry n))
  let rec cells : List Term → List (Option Term)
    | f :: x :: rest => (match f with | .val (.bool true) => some x | _ => none) :: cells rest
    | _ => []
  some (tuples.map cells)

def sameSet (a b : List ResultRow) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- The reference rows of a SPARQL query on the projection of the view. -/
def sparqlRef (q : Sparql.Query) (classes : List Id) : List ResultRow :=
  Sparql.Ref.evalRows
    { nt, supers := PS.supers view, ds := rdfProj view .all classes } q

def sparqlCompare (src : String) : Option (List ResultRow × List ResultRow) :=
  match Sparql.check env src with
  | .error _ => none
  | .ok q =>
    match Sparql.translate blake3 home env q with
    | .error _ => none
    | .ok c =>
      match runProgram c with
      | none => none
      | some rows => some (rows, sparqlRef q [person])

/-- The translated program and the reference evaluator agree on the rows, as sets. -/
def sparqlAgrees (src : String) : Bool :=
  match sparqlCompare src with
  | some (a, b) => sameSet a b
  | none => false

def sparqlQueries : List String := [
  "SELECT ?x ?y WHERE { ?x ms:name ?y }",
  "SELECT ?z WHERE { ms:alice ms:knows ?y . ?y ms:knows ?z }",
  "SELECT ?x WHERE { ?x a ms:Person }",
  "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }",
  "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a FILTER(?a > 17) } }",
  "SELECT ?x WHERE { { ?x ms:name ?n } UNION { ?x ms:age ?n } }",
  "SELECT ?x WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } FILTER(!BOUND(?a)) }",
  "SELECT ?x WHERE { ?x a ms:Person MINUS { ?x ms:age ?a } }",
  "SELECT ?z WHERE { ms:alice ms:knows/ms:knows ?z }",
  "SELECT ?x WHERE { ms:carol ^ms:knows ?x }",
  "SELECT ?o WHERE { ms:alice (ms:name|ms:age) ?o }",
  "SELECT ?p WHERE { ms:alice ?p ms:carol }",
  "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a < ?x) }",
  "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a < ?x || ?a > 20) }",
  "SELECT ?x WHERE { ?x a ms:Person FILTER EXISTS { ?x ms:age ?a } }",
  "SELECT ?x WHERE { ?x a ms:Person FILTER NOT EXISTS { ?x ms:age ?a } }",
  "SELECT ?x ?y WHERE { ?x ms:age ?a . ?x ms:name ?y FILTER(?a > 20) }",
  "SELECT ?x ?y WHERE { ?x ms:knows ?y OPTIONAL { ?y ms:age ?a } FILTER(?a < 20) }",
  -- a variable bound before a UNION and left unbound by one branch keeps the outside value
  "SELECT ?x ?y ?w WHERE { ?x ms:age ?y . { ?x ms:name ?y } UNION { ?x ms:knows ?w } }"]

-- @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: differential}
#guard sparqlQueries.all sparqlAgrees

/-- The reference rows of a Cypher query on the property-graph projection of the view. -/
def cypherRef (q : Cypher.Query) (labels : List Id) : List ResultRow :=
  Cypher.Ref.evalUnmodified { nt, supers := PS.supers view, pg := pgProj view .all labels } q

def cypherCompare (src : String) : Option (List ResultRow × List ResultRow) :=
  match Cypher.check env src with
  | .error _ => none
  | .ok q =>
    match Cypher.translate blake3 home env q with
    | .error _ => none
    | .ok c =>
      match runProgram c with
      | none => none
      | some rows => some (rows, cypherRef q [person])

def cypherAgrees (src : String) : Bool :=
  match cypherCompare src with
  | some (a, b) => sameSet a b
  | none => false

def cypherQueries : List String := [
  "MATCH (p:Person) RETURN p",
  "MATCH (a:Person)-[:knows]->(b) RETURN a, b",
  "MATCH (a)-[r:knows]-(b) RETURN a, b",
  "MATCH (p:Person) RETURN p, p.name",
  "MATCH (p:Person) RETURN p, p.name, p.age",
  "MATCH (p:Person {name: 100}) RETURN p",
  "MATCH (p:Person) WHERE p.age > 20 RETURN p",
  "MATCH (p:Person) WHERE p.age > 20 OR p.name = 200 RETURN p",
  "MATCH (p:Person) WHERE NOT p.age > 20 RETURN p",
  "MATCH (p:Person) OPTIONAL MATCH (p)-[:knows]->(q) RETURN p, q",
  "MATCH (p:Person) OPTIONAL MATCH (p)-[:knows]->(q) WHERE q.age < 20 RETURN p, q",
  "MATCH (a:Person), (b:Person) WHERE NOT (a)-[:knows]->(b) RETURN a, b",
  "MATCH (a)-[r1:knows]-(b)-[r2:knows]-(c) RETURN a, c",
  "MATCH (p:Person) WHERE p.age IS NULL OR p.name IS NOT NULL RETURN p",
  "MATCH (a:Person)-[:knows|friend]->(b) RETURN b",
  "MATCH (p:Person) RETURN p.age AS z",
  "MATCH (p:Person) OPTIONAL MATCH (p)-[:knows]->(q) RETURN p, q.name",
  "MATCH (p:Person) RETURN p UNION MATCH (p:Person) RETURN p",
  "MATCH (a:Person)-[:friend]->(b) RETURN a, b",
  "MATCH (a)-->(b)<--(c) RETURN a, c"]

-- @tg: verifies:: [[openspec:frontends#Cypher semantic preservation]] {level: differential}
#guard cypherQueries.all cypherAgrees

end Metastrudel.Frontend.DiffTests
