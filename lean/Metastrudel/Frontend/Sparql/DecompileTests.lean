import Metastrudel.Frontend.Bridge
import Metastrudel.Frontend.DiffTests
import Metastrudel.Frontend.Sparql.TranslateTests

/-!
# Printing back: the corpora

Every accepted SPARQL query of the corpora is compiled, rendered and compiled again, and gives the
same Compiled query. `renderFor_compile` proves that of any text that is rendered, so what these
tests measure is that a text is found.
-/
namespace Metastrudel.Frontend.Sparql.DecompileTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Sparql.Tests
open Metastrudel.Frontend.Sparql.TranslateTests

/-- The rendered text of a query, `none` when it does not compile. -/
def rendered (env : Env) (src : String) : Option (Except FrontendError String) :=
  match Bridge.compileFor .sparql env blake3 home src with
  | .error _ => none
  | .ok c => some (Bridge.renderFor .sparql blake3 home env.nt c)

/-- The query compiles, renders, and the text compiles to the same query. -/
def back (env : Env) (src : String) : Bool :=
  match rendered env src with
  | some (.ok t) =>
    match Bridge.compileFor .sparql env blake3 home src, Bridge.compileFor .sparql env blake3 home t with
    | .ok c, .ok c' => c == c'
    | _, _ => false
  | some (.error _) => false
  | none => true

-- @tg: verifies:: [[openspec:frontends#Printing back]] {level: unit}
#guard queries.all fun s => back (corpusEnv s) s
#guard (lines acceptedCorpus).all fun s => back (corpusEnv s) s
#guard DiffTests.sparqlQueries.all (back DiffTests.env)

-- @tg: verifies:: [[openspec:frontends#Printing back#Round trip through text]] {level: unit}
#guard
  let s := "SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }"
  let env := corpusEnv s
  match rendered env s with
  | some (.ok t) => back env s && (t.splitOn "ms:name").length == 2 && (t.splitOn idPrefix).length == 1
  | _ => false

-- @tg: verifies:: [[openspec:frontends#A query with no text found is refused#Nested unions that do not read back]] {level: unit}
#guard
  match rendered DiffTests.env ("SELECT * WHERE { ?w ms:age ?w . ?x ms:knows ?x . FILTER EXISTS { " ++
      "{ ?w ms:friend ?z . } UNION { ?y ms:friend ?w . } { ?z ms:friend ?w . } UNION { ?w ms:friend ?w . } } }") with
  | some (.error e) => e.kind == .notExpressible && e.construct == none
  | _ => false

/-- The construct a program is refused with. -/
def refused (q : Metastrudel.Query.Program) (p : Id) : Option Construct :=
  match Bridge.renderFor .sparql blake3 home [] ⟨q, p, ⟨[("x", 0)], .sparql⟩, {}, []⟩ with
  | .error e => if e.kind == .notExpressible then e.construct else none
  | .ok _ => none

-- a recursive program and one with `pi` are not read back, and say why
#guard refused ⟨[.mk ⟨90001⟩ [.val (.bool true), .var 0] [.call ⟨90001⟩ [.val (.bool true), .var 0]]]⟩ ⟨90001⟩ == some .recursion
#guard refused ⟨[.mk ⟨90001⟩ [.val (.bool true), .var 0] [.pi 1 [.call ⟨90002⟩ [.var 0]]]]⟩ ⟨90001⟩ == some .pi

/-- Two texts compile to the same Compiled query. -/
def sameQuery (a b : String) : Bool :=
  match Bridge.compileFor .sparql DiffTests.env blake3 home a, Bridge.compileFor .sparql DiffTests.env blake3 home b with
  | .ok c, .ok c' => c == c'
  | _, _ => false

-- a column is stored by its position, so text that leaves no trace in the program leaves none in the shape
#guard sameQuery "SELECT ?z WHERE { ?x ms:knows ?y }" "SELECT ?z WHERE { ?x ms:knows ?y FILTER(!BOUND(?w)) }"
#guard sameQuery "SELECT ?c WHERE { { ?a ms:knows/ms:knows ?b } UNION { ?a ms:knows/ms:knows ?b } ?b ms:age ?c }"
  "SELECT ?c WHERE { { ?a ms:knows/ms:knows ?b } UNION { ?a ms:knows/ms:knows ?b } UNION { ?a ms:knows/ms:knows ?b } ?b ms:age ?c }"
#guard !sameQuery "SELECT ?x WHERE { ?x ms:knows ?y }" "SELECT ?y WHERE { ?x ms:knows ?y }"

end Metastrudel.Frontend.Sparql.DecompileTests
