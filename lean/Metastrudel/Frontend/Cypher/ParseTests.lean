import Metastrudel.Frontend.Cypher.Print

/-!
# Cypher grammar tests

`#guard`s for the scenarios of the spec requirements Cypher subset and First
fault is reported that the parser decides (phases 1 and 2), and an accepted and
a rejected query per production.
-/
namespace Metastrudel.Frontend.Cypher.Tests

open Metastrudel.Frontend Metastrudel.Frontend.Cypher

def accepts (src : String) : Bool :=
  match parse src with
  | .ok ⟨some _, []⟩ => true
  | _ => false

/-- The construct names the parser found (phase 2), or `none` when it did not parse. -/
def constructsOf (src : String) : Option (List String) :=
  match parse src with
  | .ok p => some (p.constructs.map fun e => (e.construct.map Construct.name).getD "?")
  | .error _ => none

def kindsOf (src : String) : Option (List ErrorKind) :=
  match parse src with
  | .ok p => some (p.constructs.map (·.kind))
  | .error e => some [e.kind]

def syntaxError (src : String) : Bool :=
  match parse src with
  | .error e => e.kind == .syntax
  | _ => false

def spanOfConstruct (src : String) : Option (Pos × Pos) :=
  match parse src with
  | .ok p => p.constructs.head?.map fun e => (e.span.start, e.span.stop)
  | .error _ => none

-- @tg: verifies:: [[openspec:frontends#Cypher subset#A two-hop pattern is accepted]] {level: unit}
#guard accepts "MATCH (a:Person)-[:knows]->(b)<-[r:owner]-(e) WHERE b.age >= 18 RETURN a, e.since ORDER BY a SKIP 1 LIMIT 5"

-- @tg: verifies:: [[openspec:frontends#Cypher subset#Variable-length relationship is rejected]] {level: unit}
#guard constructsOf "MATCH (a)-[:knows*1..3]->(b) RETURN b" == some ["variable-length"]
#guard spanOfConstruct "MATCH (a)-[:knows*1..3]->(b) RETURN b" == some (⟨1, 18⟩, ⟨1, 23⟩)

-- @tg: verifies:: [[openspec:frontends#Cypher subset#WITH is rejected]] {level: unit}
#guard constructsOf "MATCH (a) WITH a RETURN a" == some ["WITH"]

-- @tg: verifies:: [[openspec:frontends#Cypher subset#EXPLAIN is rejected]] {level: unit}
#guard constructsOf "EXPLAIN MATCH (a) RETURN a" == some ["EXPLAIN"]
#guard constructsOf "PROFILE MATCH (a) RETURN a" == some ["PROFILE"]

-- @tg: verifies:: [[openspec:frontends#Cypher subset#NOT binds tighter than AND]] {level: unit}
#guard match parse "MATCH (p) WHERE NOT p.a = 1 AND p.b = 2 RETURN p" with
  | .ok ⟨some q, _⟩ =>
    match q.first.clauses with
    | [m] => match m.cond with
      | some (.and (.not (.cmp .eq _ _ _)) (.cmp .eq _ _ _)) => true
      | _ => false
    | _ => false
  | _ => false

-- precedence: AND binds tighter than OR; OR and AND associate to the left
#guard match parse "MATCH (p) WHERE p.a = 1 OR p.b = 2 AND p.c = 3 OR p.d = 4 RETURN p" with
  | .ok ⟨some q, _⟩ =>
    match q.first.clauses with
    | [m] => match m.cond with
      | some (.or (.or (.cmp ..) (.and (.cmp ..) (.cmp ..))) (.cmp ..)) => true
      | _ => false
    | _ => false
  | _ => false

-- the read-only and excluded clauses
#guard kindsOf "MATCH (a) DETACH DELETE a" == some [.readOnly]
#guard constructsOf "MATCH (a) DETACH DELETE a" == some ["DETACH"]
#guard constructsOf "CREATE (a)" == some ["CREATE"]
#guard constructsOf "MATCH (a) SET a.x = 1" == some ["SET"]
#guard constructsOf "MATCH (a) MERGE (b)" == some ["MERGE"]
#guard constructsOf "MATCH (a) REMOVE a.x" == some ["REMOVE"]
#guard constructsOf "LOAD CSV FROM 'f' AS r RETURN r" == some ["LOAD CSV"]
#guard constructsOf "UNWIND [1] AS x RETURN x" == some ["UNWIND"]
#guard constructsOf "CALL db.labels()" == some ["CALL"]
-- @tg: verifies:: [[openspec:frontends#Default graph and dataset clauses#Dataset clauses are rejected]] {level: unit}
#guard constructsOf "USE g MATCH (a) RETURN a" == some ["USE"]
#guard kindsOf "MATCH (a) WITH a RETURN a" == some [.unsupported]

-- named paths, labels, parameters, lists, maps, functions, aggregates, operators
#guard constructsOf "MATCH p = (a)-->(b) RETURN a" == some ["named-path"]
#guard constructsOf "MATCH (n:A|B) RETURN n" == some ["label-expression"]
#guard constructsOf "MATCH (a) WHERE a.x = $p RETURN a" == some ["parameter"]
#guard constructsOf "MATCH (a) WHERE a.x = [1] RETURN a" == some ["list"]
#guard constructsOf "MATCH (a) WHERE a.x = {k: 1} RETURN a" == some ["map-expression"]
#guard constructsOf "MATCH (a) WHERE toString(a.x) = 'q' RETURN a" == some ["function"]
-- @tg: verifies:: [[openspec:frontends#Aggregation is rejected#count is rejected]] {level: unit}
#guard constructsOf "MATCH (a) RETURN count(a)" == some ["count"]
#guard constructsOf "MATCH (a) RETURN collect(a.x)" == some ["collect"]
#guard constructsOf "MATCH (a) RETURN sum(a.x)" == some ["sum"]
#guard constructsOf "MATCH (a) RETURN avg(a.x)" == some ["avg"]
#guard constructsOf "MATCH (a) RETURN min(a.x)" == some ["min"]
#guard constructsOf "MATCH (a) RETURN max(a.x)" == some ["max"]
#guard constructsOf "MATCH (a) WHERE a.x IN [1] RETURN a" == some ["IN"]
#guard constructsOf "MATCH (a) WHERE a.x + 1 = 2 RETURN a" == some ["arithmetic"]
#guard constructsOf "MATCH (a) WHERE a.x - 1 = 2 RETURN a" == some ["arithmetic"]
-- @tg: verifies:: [[openspec:frontends#Cypher operator precedence#Minus on a Cypher property is rejected]] {level: unit}
#guard constructsOf "MATCH (a) WHERE a.x = -a.y RETURN a" == some ["unary-minus"]
#guard constructsOf "MATCH (a) WHERE a.x =~ 'q' RETURN a" == some ["regex"]
#guard constructsOf "MATCH (a) WHERE a.x STARTS WITH 'q' RETURN a" == some ["string-predicate"]
#guard constructsOf "MATCH (a) WHERE a.x = 1 XOR a.y = 2 RETURN a" == some ["XOR"]
#guard constructsOf "MATCH (a) WHERE CASE WHEN true THEN 1 END = 1 RETURN a" == some ["CASE"]
#guard constructsOf "MATCH (a) WHERE exists { (a)-->() } RETURN a" == some ["exists-subquery"]
#guard constructsOf "MATCH (a) WHERE a:Person RETURN a" == some ["label-expression"]
#guard constructsOf "MATCH p = shortestPath((a)-[*]-(b)) RETURN p" == some ["named-path"]
#guard constructsOf "MATCH (a) RETURN 1" == some ["return-expression"]
#guard constructsOf "MATCH (a) RETURN a.x + 1" == some ["arithmetic"]

-- accepted forms, one per production
#guard accepts "MATCH (a) RETURN a"
#guard accepts "MATCH (a:A:B {k: 1, j: 'x', f: 1.5, b: true, n: -3})-[r:T|U {w: 2}]-(b) RETURN DISTINCT *"
#guard accepts "MATCH (a)-->(b)<--(c)--(d) RETURN a"
#guard accepts "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) RETURN a, b.k AS k"
#guard accepts "MATCH (a), (b) WHERE (a)-->(b) RETURN a"
#guard accepts "MATCH (a), (b) WHERE NOT (a)-[:t]->(b) RETURN a"
#guard accepts "MATCH (a) WHERE (a.x = 1 OR a.y = 2) AND a.z <> 3 RETURN a"
#guard accepts "MATCH (a) WHERE a.x IS NULL OR a.y IS NOT NULL RETURN a"
#guard accepts "MATCH (a) WHERE true AND NOT false RETURN a"
#guard accepts "MATCH (a) WHERE a.t = datetime('2020-01-01T00:00:00Z') RETURN a"
#guard accepts "MATCH (a) RETURN a ORDER BY a.x DESC, a ASC SKIP 2 LIMIT 3"
#guard accepts "MATCH (a) RETURN a UNION MATCH (a) RETURN a"
#guard accepts "MATCH (a) RETURN a UNION ALL MATCH (a) RETURN a;"
-- @tg: verifies:: [[openspec:frontends#Cypher terminals#Lower-case keywords, quoted names and comments]] {level: unit}
#guard accepts "match (a) return a"
#guard accepts "MATCH (`my node`) RETURN `my node` // c"
#guard accepts "MATCH (a)\n  /* c */ RETURN a"

-- syntax faults (phase 1)
#guard syntaxError "MATCH (a RETURN a"
#guard syntaxError "RETURN a"
#guard syntaxError "MATCH (a)"
#guard syntaxError "MATCH (a) RETURN"
#guard syntaxError "MATCH (a)-[r->(b) RETURN a"
#guard syntaxError "MATCH (a)<-[r]->(b) RETURN a"
#guard syntaxError "MATCH (a) WHERE RETURN a"
#guard syntaxError "MATCH (a) RETURN a LIMIT x"
#guard syntaxError "MATCH (a) RETURN a extra"
#guard syntaxError "MATCH (a {k}) RETURN a"
#guard syntaxError "MATCH (a) WHERE a.x RETURN a"
#guard syntaxError "MATCH (a) WHERE (a) RETURN a"
#guard syntaxError "MATCH (a) RETURN a SKIP -1"

-- printing then parsing gives the same text again (the property test of design D9)
def roundTrips (src : String) : Bool :=
  match parse src with
  | .ok ⟨some q, _⟩ =>
    match parse (print q) with
    | .ok ⟨some q', _⟩ => print q' == print q
    | _ => false
  | _ => false

#guard roundTrips "MATCH (a:Person)-[:knows]->(b)<-[r:owner]-(e) WHERE b.age >= 18 RETURN a, e.since ORDER BY a SKIP 1 LIMIT 5"
#guard roundTrips "MATCH (a:A:B {k: 1, j: 'x', f: 1.5, b: true, n: -3})-[r:T|U {w: 2}]-(b) RETURN DISTINCT *"
#guard roundTrips "MATCH (a)-->(b)<--(c)--(d) RETURN a"
#guard roundTrips "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) RETURN a, b.k AS k"
#guard roundTrips "MATCH (a), (b) WHERE NOT (a)-[:t]->(b) RETURN a"
#guard roundTrips "MATCH (a) WHERE (a.x = 1 OR a.y = 2) AND a.z <> 3 RETURN a"
#guard roundTrips "MATCH (a) WHERE a.x IS NULL OR a.y IS NOT NULL RETURN a"
#guard roundTrips "MATCH (a) WHERE NOT a.a = 1 AND a.b = 2 OR a.c = 3 RETURN a"
#guard roundTrips "MATCH (a) WHERE a.t = datetime('2020-01-01T00:00:00Z') RETURN a"
#guard roundTrips "MATCH (a) RETURN a ORDER BY a.x DESC, a SKIP 2 LIMIT 3"
#guard roundTrips "MATCH (a) RETURN a UNION ALL MATCH (a) RETURN a"
#guard roundTrips "MATCH (`my node`:`my label`) WHERE `my node`.`a``b` = 'it\\'s' RETURN `my node`"
#guard print (match parse "MATCH (a) WHERE NOT p.a = 1 AND p.b = 2 RETURN a" with
  | .ok ⟨some q, _⟩ => q | _ => default) == "MATCH (a) WHERE NOT p.a = 1 AND p.b = 2 RETURN a"

end Metastrudel.Frontend.Cypher.Tests
