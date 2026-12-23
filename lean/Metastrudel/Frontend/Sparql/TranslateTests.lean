import Metastrudel.Frontend.Sparql.Guarded
import Metastrudel.Frontend.Sparql.ParseTests
import Metastrudel.Datalog

/-!
# SPARQL translation: golden DSL text and structural checks

`#guard`s over `translate` (task 3.2). Each query of
`testvectors/frontends/sparql/translate/queries.txt` is translated and its program
printed as DSL text, with the entry named `ans` and the auxiliary predicates
`aux1`, `aux2`, … in definition order (the hashed names are not stable text);
the text of all of them must equal `golden.txt`. The queries are the scenarios
of the spec requirements Front-ends translate into the DSL, Optional patterns
compile to presence masks and Absence and existence are scoped, and one query
per construct of design D4/D5.
-/
namespace Metastrudel.Frontend.Sparql.TranslateTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Sparql.Tests
open Metastrudel.Query (Slot Goal Clause)

def ppValue : Value → String
  | .bool b => toString b
  | .int n => toString n
  | v => reprStr v

def ppTerm (nm : Id → String) : Query.Term → String
  | .var i => s!"V{i}"
  | .const x => nm x
  | .val v => ppValue v
  | .app f _ => s!"({nm f} …)"
  | .lam _ _ => "λ"

def ppSlot (nm : Id → String) : Option Slot → String
  | none => "_"
  | some (.var i) => s!"V{i}"
  | some (.const x) => nm x
  | some (.val v) => ppValue v

def ppShape : Option Query.Shape → String
  | some .link => " link"
  | some .atom => " atom"
  | none => ""

mutual
def ppGoal (nm : Id → String) : Goal → String
  | .match_ m =>
    s!"match[{ppSlot nm m.id} {ppSlot nm m.home} {ppSlot nm m.ty}{if m.withSubtypes then "+" else ""} {ppSlot nm m.subject} {ppSlot nm m.object}{ppShape m.shape}]"
  | .call p as => s!"{nm p}({", ".intercalate (as.map (ppTerm nm))})"
  | .or l r => s!"({ppGoals nm l} ; {ppGoals nm r})"
  | .not b => s!"not ({ppGoals nm b})"
  | .pi _ b => s!"pi ({ppGoals nm b})"
  | .sigma _ b => s!"sigma ({ppGoals nm b})"
  | .hyp _ b => s!"hyp ({ppGoals nm b})"
  | .within s b => s!"{ppSlot nm (some s)} |- ({ppGoals nm b})"
def ppGoals (nm : Id → String) : List Goal → String
  | [] => "true"
  | gs => ", ".intercalate (gs.map (ppGoal nm))
end

/-- The names of a Compiled query's predicates: `ans`, then `aux1`, … in order. -/
def namer (c : Compiled) : Id → String := fun x =>
  let preds := (c.program.clauses.map Clause.pred).eraseDups
  if x == c.entry then "ans" else
  match preds.idxOf? x with
  | some i => s!"aux{i + 1}"
  | none => s!"#{x.raw}"

def ppProgram (c : Compiled) : String :=
  let nm := namer c
  "\n".intercalate (c.program.clauses.map fun
    | .mk p a b => s!"{nm p}({", ".intercalate (a.map (ppTerm nm))}) :- {ppGoals nm b}.")

def home : Id := ⟨5000⟩

def compileSrc (src : String) : Except FrontendError Compiled := do
  let env := corpusEnv src
  translate blake3 home env (← check env src)

def render (src : String) : String :=
  match compileSrc src with
  | .ok c => s!"-- {src}\n{ppProgram c}\n"
  | .error e => s!"-- {src}\nerror {e.kind.name}\n"

def queriesText : String := include_str "../../../../testvectors/frontends/sparql/translate/queries.txt"
def goldenText : String := include_str "../../../../testvectors/frontends/sparql/translate/golden.txt"

def queries : List String := (queriesText.splitOn "\n").filter (!·.isEmpty)

def rendered : String := "\n".intercalate (queries.map render)

-- @tg: verifies:: [[openspec:frontends#Front-ends translate into the DSL]] {level: unit}
#guard queries.length == 15
#guard rendered == goldenText

/-! ## Structure -/

def okOf (src : String) : Option Compiled := (compileSrc src).toOption

def PFX : String := "PREFIX ms: <https://metastrudel.dev/ms#> "

/-- Positive goals, then comparisons, then negations, in every clause. -/
def ordered (c : Compiled) : Bool :=
  c.program.clauses.all fun | .mk _ _ b => (b.map goalRank).Pairwise (· ≤ ·) |> decide

#guard queries.all fun s => (okOf s).all ordered

-- The entry is the last predicate of the program, and its arity is two per projected column.
#guard queries.all fun s => (okOf s).all fun c =>
  (c.program.clauses.getLast?.map Clause.pred) == some c.entry
#guard (okOf (PFX ++ "SELECT ?x ?y WHERE { ?x ms:owns ?y }")).all fun c =>
  c.shape.columns == [("x", 0), ("y", 1)]

-- Modifiers are positions in the projection.
#guard (okOf (PFX ++ "SELECT ?x ?y WHERE { ?x ms:a ?y } ORDER BY DESC(?y) LIMIT 5 OFFSET 2")).all fun c =>
  c.modifiers == { order := [(1, .desc)], offset := 2, limit := some 5 }

-- @tg: verifies:: [[openspec:frontends#Existence patterns#Optional inside EXISTS is dropped]] {level: unit}
-- An optional part inside EXISTS no filter reads is dropped: the auxiliary predicate has one goal.
#guard (okOf (PFX ++ "ASK { ms:alice a ms:Person FILTER EXISTS { ms:alice ms:age ?a OPTIONAL { ?a ms:unit ?u } } }")).all fun c =>
  let aux := c.program.clauses.filter fun cl => cl.pred != c.entry
  aux.length == 1 && aux.all fun cl => cl.body.length == 1

-- @tg: verifies:: [[openspec:frontends#Existence patterns#Optional inside EXISTS is kept when a later pattern reads it]] {level: unit}
-- An optional part a later pattern of the EXISTS group reads is kept: without it the program is another one.
#guard
  let q := fun opt => PFX ++ "SELECT * WHERE { ?q ms:age ?v FILTER EXISTS { { ?q ms:age ?b } UNION { ?q ms:knows ?y } " ++ opt ++ " ?y ms:age ?b } }"
  match okOf (q "OPTIONAL { ?y ms:knows ?q }"), okOf (q "") with
  | some a, some b => a.program.clauses.length > b.program.clauses.length
  | _, _ => false
-- and kept when a filter of the group mentions its variable.
#guard ((okOf (PFX ++ "ASK { ms:alice a ms:Person FILTER EXISTS { ms:alice ms:age ?a OPTIONAL { ?a ms:unit ?u } FILTER(!BOUND(?u)) } }")).map
    fun c => c.program.clauses.length).getD 0 > 2

-- Renaming every variable consistently does not change the program (D8).
#guard (okOf (PFX ++ "SELECT ?x ?a WHERE { ?x ms:min ?m OPTIONAL { ?x ms:age ?a FILTER(?a > ?m) } }")).map
    (·.program) ==
  (okOf (PFX ++ "SELECT ?p ?q WHERE { ?p ms:min ?r OPTIONAL { ?p ms:age ?q FILTER(?q > ?r) } }")).map (·.program)

-- Auxiliary predicates are named by their clauses, so another query with the same
-- optional part shares the names (and differs in nothing else but the entry).
#guard (okOf (PFX ++ "SELECT ?x WHERE { ?x ms:a ?y }")).map (·.entry) !=
  (okOf (PFX ++ "SELECT ?x WHERE { ?x ms:a ?y . ?y ms:a ?z }")).map (·.entry)

-- A program past the clause limit is a `limit` error naming it.
#guard match translate blake3 home
    { corpusEnv (PFX ++ "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }") with
      limits := { clauses := 2 } }
    (match check (corpusEnv (PFX ++ "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }"))
      (PFX ++ "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }") with
     | .ok q => q
     | .error _ => default) with
  | .error e => e.kind == .limit && e.limit == some ("program-clauses", 2)
  | .ok _ => false

/-! ## The Datalog fragment (a corpus check, not yet the proof of `sparql_translate_fragment`) -/

mutual
def callsG : Goal → List Id
  | .call p _ => [p]
  | .or l r => callsL l ++ callsL r
  | .not b | .pi _ b | .sigma _ b | .hyp _ b | .within _ b => callsL b
  | .match_ _ => []
def callsL : List Goal → List Id
  | [] => []
  | g :: gs => callsG g ++ callsL gs
end

/-- Every clause is in the Datalog fragment of M4, and no clause calls a predicate
that the program defines at or after its own position (so it is non-recursive). -/
def safeProgram (c : Compiled) : Bool :=
  let heads := c.program.clauses.map Clause.pred
  (c.program.clauses.zipIdx.all fun (cl, i) =>
    (Metastrudel.Datalog.reason home cl).isNone &&
    (callsL cl.body).all fun p => !(heads.drop i).contains p)

-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: unit}
#guard queries.all fun s => (okOf s).all safeProgram
#guard (lines acceptedCorpus).all fun s => match compileSrc s with | .ok c => safeProgram c | .error _ => false

-- @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks]] {level: unit}
#guard queries.all fun s => (okOf s).all (guardedProgram ·.program.clauses)
#guard (lines acceptedCorpus).all fun s => (okOf s).all (guardedProgram ·.program.clauses)

/-- A program without its flag tests. -/
def unguard (c : Compiled) : List Clause := c.program.clauses.map fun
  | .mk p a b => .mk p a (b.filter fun
    | .call q [_, t] => !(q == Eval.Builtin.eq && t == tt)
    | _ => true)

-- Queries that use a maybe-unbound variable again: guarded, and without the flag tests not.
#guard [ "SELECT ?x WHERE { ?x ms:p ?y OPTIONAL { ?x ms:q ?z } FILTER(?z > 1 || ?y > 2) }",
         "SELECT ?x WHERE { ?x ms:p ?y OPTIONAL { ?x ms:q ?z } FILTER(?z > ?y) }",
         "SELECT ?x WHERE { { ?x ms:p ?y } UNION { ?z ms:q ?w } FILTER(?x > 1) }" ].all fun s =>
  (okOf (PFX ++ s)).any fun c => guardedProgram c.program.clauses && !guardedProgram (unguard c)

-- An inverse path ends at a literal: the literal becomes a subject, which is never a match, but
-- the other end must still be bound so that the clause is safe.
-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: unit}
#guard [ "SELECT ?x WHERE { ?x ^ms:p \"a\" }", "SELECT ?x WHERE { ?x ^ms:p 5 }",
         "SELECT ?x ?y WHERE { ?x ^ms:p \"a\" ?y ms:q ?x }",
         "SELECT ?x WHERE { ?x (^ms:p/ms:q) \"a\" }",
         "SELECT ?x WHERE { ?x ms:p/^ms:q \"a\" }" ].all fun s =>
  match compileSrc (PFX ++ s) with | .ok c => safeProgram c | .error _ => true

-- A variable an `EXISTS` or `MINUS` group only mentions in a filter is not an argument of its
-- definition (no goal of the group binds it), so these stay in the fragment.
-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: unit}
#guard [ "SELECT ?x WHERE { ?x ms:p ?y FILTER EXISTS { FILTER(?x > 1) } }",
         "SELECT ?x WHERE { ?x ms:p ?y FILTER EXISTS { ?z ms:q ?w FILTER(?x > ?z) } }",
         "SELECT ?x WHERE { ?x ms:p ?y FILTER NOT EXISTS { FILTER(?x > 1) } }",
         "SELECT ?x WHERE { ?x ms:p ?y MINUS { FILTER(?x > 1) } }" ].all fun s =>
  (okOf (PFX ++ s)).all safeProgram && (okOf (PFX ++ s)).isSome

-- Shapes the golden corpus does not cover (union with an outside variable, nested optionals,
-- disjunctive filters, GRAPH with an optional part, paths, EXISTS over EXISTS): every accepted
-- one stays in the fragment.
-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: unit}
#guard [ "SELECT ?x WHERE { ?x ms:p ?y . { ?x ms:q ?z } UNION { ?x ms:r ?w } }",
         "SELECT ?x WHERE { ?x ms:p ?y OPTIONAL { ?x ms:q ?z } FILTER(!BOUND(?z)) }",
         "SELECT ?x WHERE { ?x ms:p ?y OPTIONAL { ?x ms:q ?z OPTIONAL { ?z ms:r ?w } } }",
         "SELECT ?x WHERE { { ?x ms:p ?y } UNION { ?z ms:q ?w } FILTER(?x > 1) }",
         "SELECT ?x WHERE { ?x ms:p ?y OPTIONAL { ?x ms:q ?z } FILTER(?z > 1 || ?y > 2) }",
         "SELECT ?x WHERE { ?x ms:p ?y FILTER EXISTS { ?x ms:q ?z OPTIONAL { ?z ms:r ?w } FILTER(!BOUND(?w)) } }",
         "SELECT ?x WHERE { ?x ms:p ?y FILTER NOT EXISTS { ?x ms:q ?z FILTER(?z > ?y) } }",
         "SELECT ?x WHERE { ?x ms:p ?y MINUS { ?x ms:q ?z FILTER(?z > ?y) } }",
         "SELECT ?x WHERE { GRAPH ?g { ?x ms:p ?y } FILTER(?y > 1) }",
         "SELECT ?x WHERE { ?x ms:p ?y . GRAPH ?g { ?x ms:q ?z OPTIONAL { ?z ms:r ?w } } }",
         "SELECT ?x WHERE { ?x ms:p/ms:q|ms:r ?y OPTIONAL { ?y ^ms:s ?z } }",
         "SELECT ?x WHERE { OPTIONAL { ?x ms:p ?y } FILTER(?y > 1) }",
         "SELECT ?x WHERE { { OPTIONAL { ?x ms:p ?y } } UNION { ?x ms:q ?y } }",
         "SELECT ?x WHERE { ?x ms:p ?y FILTER(?q > 1) }",
         "SELECT ?x WHERE { ?x ms:p ?y FILTER EXISTS { ?x ms:q ?z FILTER NOT EXISTS { FILTER(?y > 1) } } }" ].all fun s =>
  (okOf (PFX ++ s)).all safeProgram && (okOf (PFX ++ s)).isSome

-- A disjunctive filter in an `OPTIONAL` or `GRAPH` group that reads a variable the group does
-- not bind: its binder definition calls the left side (or the filter moves after the scope).
-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: unit}
#guard [ "SELECT ?x WHERE { ?x ms:p ?w OPTIONAL { ?q ms:r ?s FILTER(?x > 1 || ?w > 2) } }",
         "SELECT ?x WHERE { ?x ms:p ?w OPTIONAL { ?x ms:r ?s FILTER(?x > 1 || ?w > 2) } }",
         "SELECT ?x WHERE { ?x ms:p ?w OPTIONAL { FILTER(?x > 1 || ?w > 2) } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { FILTER(?x > 1 || ?w > 2) } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { ?q ms:r ?s FILTER(?x > 1 || ?w > 2) } }",
         "SELECT ?x WHERE { ?x ms:p ?w OPTIONAL { ?q ms:r ?s FILTER(EXISTS { ?q ms:t ?u } || ?x > 1) } }",
         "SELECT ?x WHERE { ?x ms:p ?w OPTIONAL { ?q ms:r ?s OPTIONAL { ?s ms:t ?u FILTER(?x > 1 || ?u > 2) } } }",
         "SELECT ?x WHERE { ?x ms:p ?w OPTIONAL { GRAPH ?g { ?q ms:r ?s FILTER(?x > 1 || ?w > 2) } } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { ?q ms:r ?s FILTER(?g > 1 || ?w > 2) } }",
         "SELECT ?x WHERE { ?x ms:p ?w { ?x ms:q ?z OPTIONAL { ?z ms:r ?v FILTER(?w > 1 || ?v > 2) } } UNION { ?x ms:s ?z } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { ?q ms:r ?s FILTER(EXISTS { ?q ms:t ?u } || ?x > 1) } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { FILTER(EXISTS { ?x ms:t ?u } || ?w > 1) } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { ?q ms:r ?s OPTIONAL { ?s ms:t ?u FILTER(?x > 1 || ?u > 2) } } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { GRAPH ?g { FILTER(EXISTS { ?q ms:t ?u } || ?x > 1) } } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ms:c { GRAPH ?g { ?q ms:r ?s FILTER(NOT EXISTS { ?s ms:t ?x } || ?w > 2) } } }",
         "SELECT ?x WHERE { ?x ms:p ?w GRAPH ?g { ?q ms:r ?s . { ?q ms:r ?s . } UNION { ?x ms:r ?s . FILTER(?x > 1 || ?w > 2) } } }" ].all fun s =>
  (okOf (PFX ++ s)).all safeProgram && (okOf (PFX ++ s)).isSome

-- A `GRAPH` whose own `UNION` leaves the graph variable or a joined variable unbound, and a
-- `UNION` variable bound again by a later element.
-- @tg: verifies:: [[openspec:frontends#Translations are safe Datalog]] {level: unit}
#guard [ "SELECT * WHERE { GRAPH ?x { ?w ms:age ?w . { ?z ms:knows ?y . ?w ms:knows ?x } UNION { ?w ms:name ?z } } }",
         "SELECT * WHERE { ?z ms:name ?z . GRAPH ?x { ?z ms:knows ?w . { ?y ms:knows ?x } UNION { ?z ms:name ?w } } GRAPH ?g { } }",
         "SELECT * WHERE { ?w ms:knows ?z . { ?x ms:age ?y } UNION { ?w ms:q ?z } GRAPH ?g { ?w ms:knows ?x MINUS { ?w ms:age ?z } } }",
         "SELECT * WHERE { { ?z ms:knows ?x } UNION { ?x ms:knows ?y } OPTIONAL { ?y ms:age ?w FILTER(BOUND(?z)) } }" ].all fun s =>
  (okOf (PFX ++ s)).all safeProgram && (okOf (PFX ++ s)).isSome

end Metastrudel.Frontend.Sparql.TranslateTests
