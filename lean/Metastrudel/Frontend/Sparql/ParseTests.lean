import Metastrudel.Frontend.Sparql.Check

/-!
# SPARQL grammar corpus and phase tests

`#guard`s over the accepted and rejected corpus of
`testvectors/frontends/sparql/grammar/` (task 3.1) and the spec scenarios of
SPARQL subset, First fault is reported, Front-ends are read-only, Unsupported
literals, Names resolve to one Element, Optional patterns are well-designed and
Front-end limits that compilation decides.

The corpus store names every IRI a query uses except `ms:Unicorn`, and knows
`ms:Age` as a value class.
-/
namespace Metastrudel.Frontend.Sparql.Tests

open Metastrudel.Frontend Metastrudel.Frontend.Sparql

def acceptedCorpus : String := include_str "../../../../testvectors/frontends/sparql/grammar/accepted.rq"
def rejectedCorpus : String := include_str "../../../../testvectors/frontends/sparql/grammar/rejected.tsv"

def lines (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)

def leafIri : Leaf → Option String
  | .node (.iri s _) | .cls (.iri s _) | .pathIri s _ => some s
  | _ => none

/-- A store that names every IRI of `src` (but `Unicorn`), with `Age` a value class. -/
def corpusEnv (src : String) : Env :=
  match parse src with
  | .ok ⟨some q, _⟩ =>
    let iris := ((leavesG q.where_).filterMap leafIri).eraseDups.filter (literalId? · |>.isNone)
    let nt := (iris.zipIdx 80000).filterMap fun (s, i) =>
      if iriName s == "Unicorn" then none else some (iriName s, Id.mk i, Id.mk 0)
    let ages := nt.filterMap fun (n, x, _) => if n == "Age" then some x else none
    { nt, valueClasses := ages }
  | _ => {}

def run (src : String) : Except FrontendError Query := check (corpusEnv src) src

def errOf (src : String) : Option FrontendError :=
  match run src with
  | .error e => some e
  | .ok _ => none

def kindIs (src : String) (k : ErrorKind) : Bool := (errOf src).any (·.kind == k)

def rejectedOk (line : String) : Bool :=
  match line.splitOn "\t" with
  | [k, c, src] =>
    match errOf src with
    | some e => e.kind.name == k && (c == "-" || e.construct.map Construct.name == some c)
    | none => false
  | _ => false

-- @tg: verifies:: [[openspec:frontends#SPARQL subset#Every listed form is accepted]] {level: unit}
#guard (lines acceptedCorpus).length == 40
-- @tg: verifies:: [[openspec:frontends#SPARQL terminals#Keywords, strings and signed numbers]] {level: unit}
#guard (lines acceptedCorpus).all fun src => (run src).toBool

#guard (lines rejectedCorpus).length == 56
-- @tg: verifies:: [[openspec:frontends#Default graph and dataset clauses#Dataset clauses are rejected]] {level: unit}
-- @tg: verifies:: [[openspec:frontends#Possibly unbound variables stay out of absence patterns#Optional variable in a MINUS pattern]] {level: unit}
#guard (lines rejectedCorpus).all rejectedOk

-- @tg: verifies:: [[openspec:frontends#SPARQL subset#A recursive property path is rejected]] {level: unit}
#guard (errOf "SELECT ?y WHERE { ms:a ms:knows+ ?y }").any fun e =>
  e.kind == .unsupported && e.construct == some .pathPlus && e.span.start == ⟨1, 32⟩ &&
  e.span.stop == ⟨1, 33⟩

-- @tg: verifies:: [[openspec:frontends#SPARQL subset#A variable class is rejected]] {level: unit}
#guard (errOf "SELECT ?c WHERE { ms:alice a ?c }").any fun e =>
  e.kind == .unsupported && e.construct == some .variableClass

-- @tg: verifies:: [[openspec:frontends#SPARQL subset#AND binds tighter than OR]] {level: unit}
#guard match run "SELECT ?x WHERE { ?x ms:a ?a ; ms:b ?b ; ms:c ?c FILTER(?a = 1 || ?b = 2 && ?c = 3) }" with
  | .ok q =>
    match q.where_.getLast? with
    | some (.filter (.or (.cmp .eq (.var "a" _) _ _) (.and (.cmp .eq (.var "b" _) _ _) (.cmp .eq (.var "c" _) _ _)))) => true
    | _ => false
  | .error _ => false

-- @tg: verifies:: [[openspec:frontends#SPARQL operator precedence#Minus on a SPARQL variable is rejected]] {level: unit}
#guard (errOf "SELECT ?x WHERE { ?x ms:p ?y FILTER(-?y < 2) }").any fun e =>
  e.kind == .unsupported && e.construct.map Construct.name == some "unary-minus"

-- @tg: verifies:: [[openspec:frontends#SPARQL subset#xsd and rdf are predeclared]] {level: unit}
#guard (run "SELECT ?x WHERE { ?x rdf:type ms:Person ; ms:born \"2000-01-01T00:00:00Z\"^^xsd:dateTime }").toBool

-- @tg: verifies:: [[openspec:frontends#Front-ends are read-only#SPARQL INSERT DATA is rejected]] {level: unit}
#guard (errOf "INSERT DATA { ms:a ms:p ms:b }").any fun e =>
  e.kind == .readOnly && e.construct == some .insert_ && e.span.start == ⟨1, 1⟩

-- @tg: verifies:: [[openspec:frontends#First fault is reported#An earlier phase wins over an earlier span]] {level: unit}
#guard (errOf "SELECT ?x WHERE { ?x ms:p \"a\"@en . ?x ms:q+ ?y }").any fun e =>
  e.kind == .unsupported && e.construct == some .pathPlus

-- @tg: verifies:: [[openspec:frontends#First fault is reported#First fault in source order within a phase]] {level: unit}
#guard (errOf "SELECT ?x WHERE { ?x ms:p \"a\"@en . ?x ms:q 1e3 }").any fun e =>
  e.kind == .unsupportedLiteral && e.span.start == ⟨1, 27⟩ && e.span.stop == ⟨1, 33⟩

-- @tg: verifies:: [[openspec:frontends#First fault is reported#Known keyword outside the subset]] {level: unit}
#guard (errOf "SELECT ?x WHERE { ?x ms:p ?y } GROUP BY ?x").any fun e =>
  e.kind == .unsupported && e.construct == some .groupBy

-- @tg: verifies:: [[openspec:frontends#Unsupported literals are rejected#Double rejected]] {level: unit}
#guard kindIs "SELECT ?x WHERE { ?x ms:p 1e3 }" .unsupportedLiteral

-- @tg: verifies:: [[openspec:frontends#Names resolve to one Element#Unknown name]] {level: unit}
#guard (errOf "SELECT ?x WHERE { ?x a ms:Unicorn }").any fun e =>
  e.kind == .unknownName && e.span.start == ⟨1, 24⟩ && e.subject.map iriName == some "Unicorn"

-- @tg: verifies:: [[openspec:frontends#Class and label patterns are derived typing#Value class is rejected]] {level: unit}
#guard (errOf "SELECT ?n WHERE { ?n a ms:Age FILTER(?n >= 18) }").any fun e =>
  e.kind == .valueClass && e.subject == some "Age"

-- @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed#Not well-designed]] {level: unit}
#guard (errOf "SELECT * WHERE { ?x ms:p ?y OPTIONAL { ?y ms:q ?z } OPTIONAL { ?z ms:r ?w } }").any fun e =>
  e.kind == .notWellDesigned && e.subject == some "z" && e.span.start == ⟨1, 53⟩

-- @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed#Optional variable in an absence pattern]] {level: unit}
#guard (errOf "SELECT ?x WHERE { ?x a ms:Person OPTIONAL { ?x ms:flag ?f } FILTER NOT EXISTS { ?y ms:flag ?f } }").any
  fun e => e.kind == .optionalVarInAbsence && e.subject == some "f"

-- @tg: verifies:: [[openspec:frontends#Aggregation is rejected#COUNT in a select expression is rejected]] {level: unit}
#guard (errOf "SELECT (COUNT(?x) AS ?n) WHERE { ?x a ms:Person }").any fun e =>
  e.kind == .unsupported && e.construct == some .selectExpression

def nested (k : Nat) : String :=
  "SELECT ?x WHERE " ++ String.join (List.replicate k "{ ") ++ "?x ms:p ?y " ++
    String.join (List.replicate k "} ")

-- @tg: verifies:: [[openspec:frontends#Front-end limits#Deep nesting is rejected]] {level: unit}
#guard (errOf (nested 65)).any fun e => e.kind == .limit && e.limit == some ("depth", 64)
#guard (run (nested 64)).toBool

-- the source-size limit is checked before phase 1
-- @tg: verifies:: [[openspec:frontends#Compile phases#Source size comes before syntax]] {level: unit}
#guard (errOf (String.join (List.replicate 70000 " "))).any fun e =>
  e.kind == .limit && e.limit == some ("source-size", 65536)

-- printing then parsing gives the same text again
#guard (lines acceptedCorpus).all fun src =>
  match run src with
  | .ok q => match run (print q) with
    | .ok q' => print q' == print q
    | .error _ => false
  | .error _ => false

end Metastrudel.Frontend.Sparql.Tests
