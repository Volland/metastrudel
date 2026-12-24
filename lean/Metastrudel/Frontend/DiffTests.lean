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

/-- The reference's fuel grows with the query: a group of 5000 patterns has the rows of one. -/
def longGroupKept : Bool :=
  match Sparql.check env "SELECT ?x WHERE { ?x a ms:Person }" with
  | .ok q => sparqlRef { q with where_ := (List.replicate 5000 q.where_).flatten } [person] == sparqlRef q [person] &&
      (sparqlRef q [person]).length == 3
  | .error _ => false

#guard longGroupKept

/-! ## Nested groups, with named graphs -/

/-- The view with two Contexts, each with its own Links. -/
def graphView : List Element := DiffTests.view ++
  [el 4000 1 10 none, el 4001 1 10 none,
   el 3101 4000 2010 (some (1001, .ref ⟨1002⟩)), el 3102 4000 2010 (some (1002, .ref ⟨1003⟩)),
   el 3103 4000 2012 (some (1002, .val (.int 15))), el 3104 4001 2012 (some (1001, .val (.int 30)))]

/-- The rows of a compiled query over `graphView`, its predicates evaluated in scope All and
in each Context (a Call inside a `within` runs in that scope). -/
def runInGraphs (c : Compiled) : Option (List ResultRow) :=
  let lowered := c.program.clauses.map fun cl => (lower home cl).toOption
  if lowered.any Option.isNone then none else
  let P := lowered.filterMap id
  let dom := adom P graphView
  let D := (nodes P).flatMap fun p => [Scope.all, .ctx ⟨4000⟩, .ctx ⟨4001⟩].map fun s => (s, p)
  let M : FactSet := match stratify P with
    | .ok S => S.foldl (fun low st =>
        let ps := st.flatten
        normFacts (low ++ iter (fun J => tpOn (clausesOn ps P) graphView dom (pairsOn ps D) low (low ++ J)) 30 []))
        []
    | .error _ => []
  let tuples := normTuples (evalClause ⟨graphView, dom, M, M⟩ .all (goalClause c.entry (2 * c.shape.columns.length)))
  let rec cells : List Term → List (Option Term)
    | f :: x :: rest => (match f with | .val (.bool true) => some x | _ => none) :: cells rest
    | _ => []
  some (tuples.map cells)

/-- The program and the reference agree, and the reference has a row if `rows` says so. -/
def agreesInGraphs (rows : Bool) (src : String) : Bool :=
  match Sparql.check env src with
  | .error _ => false
  | .ok q =>
    match Sparql.translate blake3 home env q with
    | .error _ => false
    | .ok c =>
      let ref := Sparql.Ref.evalRows
        { nt, supers := PS.supers graphView, ds := rdfProj graphView .all [person] } q
      match runInGraphs c with
      | some a => sameSet a ref && ref.isEmpty != rows
      | none => false

-- A nested group is evaluated on its own and then joined: what is bound further out is not
-- visible to its `MINUS`, nor to a filter that is not the direct condition of an `OPTIONAL`,
-- while an `EXISTS` group reads the solution it is tested on.
-- @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: differential}
#guard [ "SELECT * WHERE { ?x ms:age ?w OPTIONAL { ?q ms:knows ?z MINUS { ?x ms:friend ?k } } }",
         "SELECT * WHERE { ?x ms:age ?w OPTIONAL { ?q ms:knows ?z MINUS { ?x ms:friend ?k } OPTIONAL { ?z ms:age ?v } } }",
         "SELECT * WHERE { ?x ms:age ?w OPTIONAL { ?q ms:knows ?s OPTIONAL { ?s ms:age ?u FILTER(?w > 20) } } }",
         "SELECT * WHERE { ?x ms:age ?w OPTIONAL { ?q ms:knows ?s FILTER(?w > 20 || ?s > 1) } }",
         "SELECT * WHERE { ?x ms:age ?w GRAPH ?g { ?q ms:knows ?z FILTER(!BOUND(?w)) } }",
         "SELECT * WHERE { ?x ms:age ?w GRAPH ?g { ?q ms:knows ?z MINUS { ?x ms:knows ?k } } }",
         "SELECT * WHERE { ?x ms:age ?w GRAPH ?g { ?x ms:knows ?z OPTIONAL { ?z ms:age ?v FILTER(?w > 20) } } }",
         "SELECT * WHERE { ?x ms:age ?w FILTER EXISTS { ?x ms:knows ?z . ?z ms:age ?v FILTER(?v < ?w) } }",
         "SELECT * WHERE { ?x ms:age ?w FILTER NOT EXISTS { ?x ms:knows ?z FILTER(?w > 20) } }",
         "SELECT * WHERE { ?x ms:age ?w FILTER EXISTS { FILTER(?w > 20) } }" ].all (agreesInGraphs true)
#guard [ "SELECT * WHERE { ?x ms:age ?w GRAPH ?g { ?q ms:knows ?z FILTER(?w > 20) } }",
         "SELECT * WHERE { ?x ms:age ?w GRAPH ?g { ?q ms:knows ?z FILTER(?w > 20 || ?z > 1) } }" ].all
  (agreesInGraphs false)

-- An `EXISTS` group whose nested `UNION` may leave a shared variable unbound takes its value from
-- the solution it is tested on, however deep the `UNION` is.
-- @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: differential}
#guard [ "SELECT * WHERE { ?x ms:age ?y FILTER EXISTS { GRAPH ?g { { ?x ms:friend ?y } UNION { ?x ms:knows ?z } } } }",
         "SELECT * WHERE { ?x ms:age ?y FILTER EXISTS { GRAPH ?g { ?x ms:knows ?w . { ?x ms:friend ?y } UNION { ?x ms:knows ?z } } } }",
         "SELECT * WHERE { ?x ms:age ?y FILTER EXISTS { { ?x ms:friend ?y } UNION { ?x ms:knows ?z } } }" ].all
  (agreesInGraphs true)
#guard agreesInGraphs false
  "SELECT * WHERE { ?x ms:age ?y FILTER NOT EXISTS { GRAPH ?g { { ?x ms:friend ?y } UNION { ?x ms:knows ?z } } } }"

-- The patterns of an optional part are evaluated alone and then joined, so a variable that a
-- `UNION` in it leaves unbound does not take its outside value before a nested `OPTIONAL` is tried.
-- In an `EXISTS` group an optional part stays when a later pattern uses what it may bind first.
-- @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: differential}
-- @tg: verifies:: [[openspec:frontends#Existence patterns#Optional inside EXISTS is kept when a later pattern reads it]] {level: differential}
#guard [ "SELECT * WHERE { ?x ms:knows ?w OPTIONAL { { ?w ms:age ?y } UNION { ?x ms:age ?u } OPTIONAL { ?w ms:knows ?t } } }",
         "SELECT * WHERE { ?z ms:knows ?w OPTIONAL { { ?w ms:knows ?y } UNION { ?z ms:knows ?w } OPTIONAL { ?y ms:knows ?t } } }",
         "SELECT * WHERE { ?q ms:age ?v FILTER EXISTS { { ?q ms:age ?b } UNION { ?q ms:knows ?y } OPTIONAL { ?y ms:knows ?q } ?y ms:age ?b } }",
         "SELECT * WHERE { ?q ms:age ?v FILTER NOT EXISTS { { ?q ms:age ?b } UNION { ?q ms:knows ?y } OPTIONAL { ?y ms:knows ?q } ?y ms:age ?b } }" ].all
  (agreesInGraphs true)

-- `q.here` names the scope, not an Element, so neither language has a word for it.
-- @tg: verifies:: [[openspec:frontends#IRIs denote Elements]]
#guard [idIri Eval.Builtin.here, namePrefix ++ "q.here"].all fun s =>
  (match Sparql.check env ("SELECT * WHERE { ?x ms:age ?y FILTER(?x != <" ++ s ++ ">) }") with
    | .error e => e.kind == .unknownName | .ok _ => false) &&
  (match Cypher.check { nt } ("MATCH (a)-[:`" ++ s ++ "`]->(b) RETURN a") with
    | .error e => e.kind == .unknownName | .ok _ => false)

-- A Cypher name in backticks may be a literal id; it means the same as the name of that Element.
-- @tg: verifies:: [[openspec:frontends#Names resolve to one Element]]
#guard
  let compile (src : String) := match Cypher.check { nt } src with
    | .error _ => none
    | .ok q => (Cypher.translate blake3 home { nt } q).toOption.map Compiled.entry
  let byId := compile ("MATCH (a:`" ++ idIri person ++ "`)-[:`" ++ idIri knowsT ++ "`]->(b) RETURN a, b")
  byId.isSome && byId == compile "MATCH (a:Person)-[:knows]->(b) RETURN a, b"

-- Two paths from the same written subject (`;` and `,`) go through nodes of their own.
-- @tg: verifies:: [[openspec:frontends#Property paths expand into patterns]] {level: differential}
#guard [ "SELECT * WHERE { ?x ms:knows/ms:age ?y ; ms:friend/^ms:knows ?z }",
         "SELECT * WHERE { ?x ms:knows/ms:age ?y , ?w ; ms:friend/^ms:knows ?z }",
         "SELECT * WHERE { ?x ms:knows/ms:age ?y FILTER EXISTS { ?x ms:friend/^ms:knows ?z ; ms:knows/ms:age ?y } }" ].all
  (agreesInGraphs true)

-- A variable a `UNION` branch leaves unbound joins with whatever binds it before or after.
-- @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: differential}
#guard [ "SELECT * WHERE { { ?x ms:age ?w } UNION { ?y ms:name ?w } OPTIONAL { ?x ms:knows ?u } }",
         "SELECT * WHERE { { ?x ms:age ?w } UNION { ?y ms:name ?w } ?x ms:knows ?u }",
         "SELECT * WHERE { { ?x ms:age ?w } UNION { ?y ms:name ?w } GRAPH ?g { ?x ms:knows ?u } }",
         "SELECT * WHERE { ?x ms:age ?w GRAPH ?g { { ?x ms:knows ?u } UNION { ?u ms:age ?k } } }",
         "SELECT * WHERE { ?x ms:age ?w OPTIONAL { { ?x ms:knows ?u } UNION { ?u ms:friend ?k } } }",
         "SELECT * WHERE { ?w ms:knows ?y . { ?x ms:friend ?y } UNION { ?x ms:knows ?y { ?x ms:age ?w } UNION { ?x ms:name ?z } } }",
         "SELECT * WHERE { ?z ms:knows ?y MINUS { { ?z ms:friend ?w } UNION { ?x ms:knows ?x . ?y ms:knows ?y } } }" ].all
  (agreesInGraphs true)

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
  "MATCH (a)-->(b)<--(c) RETURN a, c",
  -- a quoted name that looks like an internal key
  "MATCH (a:Person)-[:knows]->(`a\x01age`) RETURN a, a.age",
  "MATCH (`_:1.35`:Person)-[:knows]->() RETURN *"]

-- @tg: verifies:: [[openspec:frontends#Cypher semantic preservation]] {level: differential}
#guard cypherQueries.all cypherAgrees
#guard (cypherCompare "MATCH (a:Person)-[:knows]->(`a\x01age`) RETURN a, a.age").map (·.1) ==
  (cypherCompare "MATCH (a:Person)-[:knows]->(b) RETURN a, a.age").map (·.1)

end Metastrudel.Frontend.DiffTests
