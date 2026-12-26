import Metastrudel.Frontend.Cypher.Check
import Metastrudel.Frontend.Cypher.ParseTests

/-!
# Cypher corpus and phase tests

`#guard`s over the accepted and rejected corpus of
`testvectors/frontends/cypher/grammar/` (task 4.1) and the spec scenarios of
Cypher subset, Compile errors, First fault is reported, Unsupported literals,
Names resolve to one Element, Optional patterns are well-designed and Front-end
limits that compilation decides.

The corpus store names every label, relationship type and property key a query
uses except `Unicorn`, and knows `Age` as a value class.
-/
namespace Metastrudel.Frontend.Cypher.CheckTests

open Metastrudel.Frontend Metastrudel.Frontend.Cypher Metastrudel.Frontend.Cypher.Tests
open Metastrudel.Frontend.Sparql (Env)

def acceptedCorpus : String := include_str "../../../../testvectors/frontends/cypher/grammar/accepted.cypher"
def rejectedCorpus : String := include_str "../../../../testvectors/frontends/cypher/grammar/rejected.tsv"

def lines (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)

def leafName : NameLeaf → String
  | .label i | .other i => i.name

/-- A store that names every name of `src` (but `Unicorn`), with `Age` a value class. -/
def corpusEnv (src : String) : Env :=
  match parse src with
  | .ok ⟨some q, _⟩ =>
    let ns := ((queryNames q).map leafName).eraseDups
    let nt := (ns.zipIdx 80000).filterMap fun (n, i) =>
      if n == "Unicorn" then none else some (n, Id.mk i, Id.mk 0)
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

-- every form of the grammar listed in the corpus is accepted
#guard (lines acceptedCorpus).length == 30
#guard (lines acceptedCorpus).all fun src => (run src).toBool

#guard (lines rejectedCorpus).length == 69
#guard (lines rejectedCorpus).all rejectedOk

-- @tg: verifies:: [[openspec:frontends#Compile errors#Undefined Cypher variable]] {level: unit}
#guard (errOf "MATCH (a) RETURN b").any fun e =>
  e.kind == .undefinedVariable && e.span.start == ⟨1, 18⟩ && e.span.stop == ⟨1, 19⟩ && e.subject == some "b"

-- @tg: verifies:: [[openspec:frontends#Cypher subset#Variable-length relationship is rejected]] {level: unit}
#guard (errOf "MATCH (a)-[:knows*1..3]->(b) RETURN b").any fun e =>
  e.kind == .unsupported && e.construct == some .variableLength && e.span.start == ⟨1, 18⟩ &&
  e.span.stop == ⟨1, 23⟩

-- @tg: verifies:: [[openspec:frontends#First fault is reported#An earlier phase wins over an earlier span]] {level: unit}
#guard (errOf "MATCH (a {k: 1.5e3}) WHERE a.x = $p RETURN a").any fun e =>
  e.kind == .unsupported && e.construct == some .parameter

-- @tg: verifies:: [[openspec:frontends#First fault is reported#First fault in source order within a phase]] {level: unit}
#guard (errOf "MATCH (a {k: 1}) WHERE a.x = 0x1F AND a.y = 1.5e3 RETURN a").any fun e =>
  e.kind == .unsupportedLiteral && e.span.start == ⟨1, 30⟩

-- @tg: verifies:: [[openspec:frontends#Compile phases#Names come before structure]] {level: unit}
#guard (errOf "MATCH (a:Unicorn) RETURN b").any fun e => e.kind == .unknownName
-- names (phase 4) come before undefined variables (phase 5)
#guard (errOf "MATCH (a:Unicorn) RETURN b").any fun e => e.span.start == ⟨1, 10⟩

-- @tg: verifies:: [[openspec:frontends#Unsupported literals are rejected#Double rejected]] {level: unit}
#guard kindIs "MATCH (a) WHERE a.x = 1e3 RETURN a" .unsupportedLiteral

-- @tg: verifies:: [[openspec:frontends#Names resolve to one Element#Unknown name]] {level: unit}
#guard (errOf "MATCH (a:Unicorn) RETURN a").any fun e =>
  e.kind == .unknownName && e.subject == some "Unicorn" && e.span.start == ⟨1, 10⟩

-- @tg: verifies:: [[openspec:frontends#Class and label patterns are derived typing#Value class is rejected]] {level: unit}
#guard (errOf "MATCH (n:Age) RETURN n").any fun e => e.kind == .valueClass && e.subject == some "Age"

-- the projected sort key rule
-- @tg: verifies:: [[openspec:frontends#Result order#Sort key not projected]] {level: unit}
#guard kindIs "MATCH (p:Person) RETURN p ORDER BY p.age" .orderByUnprojected
#guard (run "MATCH (p:Person) RETURN p, p.age ORDER BY p.age").toBool
-- @tg: verifies:: [[openspec:frontends#Sort keys are projected columns#An alias is a sort key]] {level: unit}
#guard (run "MATCH (a) RETURN a.k AS z ORDER BY z").toBool
#guard (run "MATCH (a) RETURN * ORDER BY a").toBool
#guard kindIs "MATCH (a) RETURN a ORDER BY zz" .undefinedVariable

-- @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed#Not well-designed]] {level: unit}
-- @tg: verifies:: [[openspec:frontends#Occurrences that count#Cypher pattern on an optional variable]] {level: unit}
#guard (errOf "MATCH (a)-[:p]->(b) OPTIONAL MATCH (b)-[:q]->(c) OPTIONAL MATCH (c)-[:r]->(d) RETURN a").any fun e =>
  e.kind == .notWellDesigned && e.subject == some "c"

-- @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed#Optional variable in an absence pattern]] {level: unit}
#guard (errOf "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) MATCH (x) WHERE NOT (b)-->(x) RETURN a").any fun e =>
  e.kind == .optionalVarInAbsence && e.subject == some "b"

-- an OPTIONAL MATCH on a variable the first MATCH binds is well-designed
#guard (run "MATCH (a) OPTIONAL MATCH (a)-[:t]->(b) RETURN a, b").toBool

-- @tg: verifies:: [[openspec:frontends#Front-end limits#Deep nesting is rejected]] {level: unit}
def nestedParens (k : Nat) : String :=
  "MATCH (a) WHERE " ++ String.join (List.replicate k "(") ++ "a.x = 1" ++
    String.join (List.replicate k ")") ++ " RETURN a"
#guard (errOf (nestedParens 65)).any fun e => e.kind == .limit && e.limit == some ("depth", 64)
#guard (run (nestedParens 64)).toBool

-- the source-size limit is checked before phase 1
-- @tg: verifies:: [[openspec:frontends#Compile phases#Source size comes before syntax]] {level: unit}
#guard (errOf (String.join (List.replicate 70000 " "))).any fun e =>
  e.kind == .limit && e.limit == some ("source-size", 65536)

-- the optional-part limit counts property accesses
def manyProps (k : Nat) : String :=
  "MATCH (a) RETURN " ++ ", ".intercalate ((List.range k).map fun i => s!"a.k{i}")
#guard (errOf (manyProps 65)).any fun e => e.kind == .limit && e.limit == some ("optional-parts", 64)
#guard (run (manyProps 64)).toBool

-- printing then parsing gives the same text again
#guard (lines acceptedCorpus).all fun src =>
  match run src with
  | .ok q => match run (print q) with
    | .ok q' => print q' == print q
    | .error _ => false
  | .error _ => false

end Metastrudel.Frontend.Cypher.CheckTests
