import Metastrudel.Frontend.Cypher.Translate
import Metastrudel.Frontend.Cypher.CheckTests
import Metastrudel.Frontend.Sparql.TranslateTests

/-!
# Cypher translation: golden DSL text and structural checks

`#guard`s over `Cypher.translate` (task 4.2). Each query of
`testvectors/frontends/cypher/translate/queries.txt` is translated and its program
printed as DSL text, with the entry named `ans` and the auxiliary predicates `aux1`,
`aux2`, … in definition order; the text of all of them must equal `golden.txt`. The
queries are the scenarios of the spec requirements Patterns map to Links, Cypher
relationship patterns, Class and label patterns are derived typing and Cypher
properties are Attribute links, and one query per construct of design D4/D5.
-/
namespace Metastrudel.Frontend.Cypher.TranslateTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Cypher Metastrudel.Frontend.Cypher.CheckTests
open Metastrudel.Frontend.Sparql.TranslateTests (ppProgram ppGoals namer ppTerm home callsL)
open Metastrudel.Query (Clause)

def compileSrc (src : String) : Except FrontendError Compiled := do
  let env := corpusEnv src
  translate blake3 home env (← check env src)

def render (src : String) : String :=
  match compileSrc src with
  | .ok c => s!"-- {src}\n{ppProgram c}\n"
  | .error e => s!"-- {src}\nerror {e.kind.name}\n"

def queriesText : String := include_str "../../../../testvectors/frontends/cypher/translate/queries.txt"
def goldenText : String := include_str "../../../../testvectors/frontends/cypher/translate/golden.txt"

def queries : List String := (queriesText.splitOn "\n").filter (!·.isEmpty)

def rendered : String := "\n".intercalate (queries.map render)

#guard queries.length == 20
#guard rendered == goldenText

def okOf (src : String) : Option Compiled := (compileSrc src).toOption

#guard queries.all fun s => (okOf s).isSome

/-- Positive goals, then comparisons, then negations, in every clause. -/
def ordered (c : Compiled) : Bool :=
  c.program.clauses.all fun | .mk _ _ b => (b.map Sparql.goalRank).Pairwise (· ≤ ·) |> decide

#guard queries.all fun s => (okOf s).all ordered

-- The entry is the last predicate of the program.
#guard queries.all fun s => (okOf s).all fun c =>
  (c.program.clauses.getLast?.map Clause.pred) == some c.entry

-- Every clause is in the Datalog fragment of M4, and the program is non-recursive.
def safeProgram (c : Compiled) : Bool :=
  let heads := c.program.clauses.map Clause.pred
  (c.program.clauses.zipIdx.all fun (cl, i) =>
    (Metastrudel.Datalog.reason home cl).isNone &&
    (callsL cl.body).all fun p => !(heads.drop i).contains p)

#guard queries.all fun s => (okOf s).all safeProgram
#guard (lines acceptedCorpus).all fun s => match compileSrc s with | .ok c => safeProgram c | .error _ => false

-- Shapes the golden corpus does not cover (an optional part that reads an outer property,
-- negated patterns over typed ends, optional parts under filters): every one stays in the fragment.
-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: unit}
#guard [ "MATCH (a) WHERE NOT (a)-[:t]->(:X) RETURN a",
         "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) WHERE b.x > a.y RETURN a, b",
         "MATCH (a) OPTIONAL MATCH (b)-[:t]->(c) RETURN a, b, c",
         "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) WHERE NOT (b)-[:u]->(a) RETURN a, b",
         "MATCH (a), (b) WHERE a.x = b.y RETURN a",
         "MATCH (a) WHERE a.x = a.y OR a.z IS NULL RETURN a",
         "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) RETURN b.x ORDER BY b.x",
         "MATCH (a) WHERE NOT (a)-[:t]->(a) RETURN a",
         "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) WHERE b.x > 1 OR a.y = 2 RETURN a, b",
         "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) WHERE a.y = 2 OR a.z = 3 RETURN a, b",
         "MATCH (a) OPTIONAL MATCH (b)-[:t]->(c) WHERE a.y = 2 OR c.z = 3 RETURN a, b",
         "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) WHERE (a.y = 2 OR b.z = 3) AND NOT (b)-[:u]->(a) RETURN a, b" ].all fun s =>
  (okOf s).all safeProgram && (okOf s).isSome

-- @tg: verifies:: [[openspec:frontends#Cypher node patterns#A lone node is an Atom]] {level: unit}
#guard (okOf "MATCH (a) RETURN a").any fun c => c.program.clauses.any fun | .mk _ _ b => b.any fun
  | .match_ ⟨some _, none, none, none, none, false, some .atom⟩ => true
  | _ => false

-- Columns and modifiers.
#guard (okOf "MATCH (p:Person) RETURN p, p.age ORDER BY p.age LIMIT 1").all fun c =>
  c.shape.columns.map (·.1) == ["p", "p.age"] && c.modifiers == { order := [(1, .asc)], offset := 0, limit := some 1 }
#guard (okOf "MATCH (a)-[:knows]-(b) RETURN a, b ORDER BY b DESC SKIP 1 LIMIT 2").all fun c =>
  c.modifiers == { order := [(1, .desc)], offset := 1, limit := some 2 }
#guard (okOf "MATCH (a) RETURN a.x AS z ORDER BY z").all fun c =>
  c.shape.columns.map (·.1) == ["z"] && c.modifiers.order == [(0, .asc)]

-- A sort key names a variable or an alias, not a column that happens to be shown under that name.
-- @tg: verifies:: [[openspec:frontends#Result order]] {level: unit}
#guard (okOf "MATCH (a)-[:knows]->(`a.age`) RETURN a.age, `a.age` ORDER BY `a.age`").all fun c =>
  c.modifiers.order == [(1, .asc)]
#guard (okOf "MATCH (a)-[:knows]->(b) RETURN a.age AS b, b AS c ORDER BY b").all fun c =>
  c.modifiers.order == [(0, .asc)]

-- A backtick-quoted name never meets the key of an anonymous element or of a property value, and
-- `*` returns it under its own name.
#guard (okOf "MATCH (a)-[:knows]->(`a\x01age`) RETURN a.age").map (·.program) ==
  (okOf "MATCH (a)-[:knows]->(b) RETURN a.age").map (·.program)
#guard (okOf "MATCH (`_:1.28`)-[:knows]->() RETURN *").map (·.program) ==
  (okOf "MATCH (a)-[:knows]->() RETURN *").map (·.program)
#guard (okOf "MATCH (`_:x`)-[:knows]->(`\x02y`) RETURN *").all fun c =>
  c.shape.columns.map (·.1) == ["_:x", "\x02y"]

-- Renaming every variable consistently does not change the program (D8).
#guard (okOf "MATCH (a:Person)-[r:knows]->(b) WHERE b.age > 3 RETURN a, b.age").map (·.program) ==
  (okOf "MATCH (x:Person)-[q:knows]->(y) WHERE y.age > 3 RETURN x, y.age").map (·.program)

-- One access to a property is shared by every use of it.
#guard (okOf "MATCH (p) WHERE p.a = 1 RETURN p.a").map (·.program.clauses.length) ==
  (okOf "MATCH (p) WHERE p.a = 1 AND p.a = 1 RETURN p.a, p.a").map (·.program.clauses.length)

-- A program past the clause limit is a `limit` error naming it.
#guard match translate blake3 home
    { corpusEnv "MATCH (a:Person) OPTIONAL MATCH (a)-[:knows]->(b) RETURN a, b" with
      limits := { clauses := 2 } }
    (match check (corpusEnv "MATCH (a:Person) OPTIONAL MATCH (a)-[:knows]->(b) RETURN a, b")
      "MATCH (a:Person) OPTIONAL MATCH (a)-[:knows]->(b) RETURN a, b" with
     | .ok q => q
     | .error _ => default) with
  | .error e => e.kind == .limit && e.limit == some ("program-clauses", 2)
  | .ok _ => false

end Metastrudel.Frontend.Cypher.TranslateTests
