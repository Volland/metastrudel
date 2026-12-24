import Metastrudel.Frontend.Bridge
import Metastrudel.Frontend.DiffTests
import Metastrudel.Frontend.Cypher.TranslateTests

/-!
# Printing back as Cypher: the corpora

Every accepted Cypher query of the corpora is compiled, rendered and compiled again, and gives the
same Compiled query (`renderFor_compile` proves it of any text that is rendered; these tests
measure that a text is found).
-/
namespace Metastrudel.Frontend.Cypher.DecompileTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Cypher Metastrudel.Frontend.Cypher.CheckTests
open Metastrudel.Frontend.Cypher.TranslateTests
open Metastrudel.Frontend.Sparql.TranslateTests (home)

/-- The query compiles, renders, and the text compiles to the same query. -/
def back (env : Sparql.Env) (src : String) : Bool :=
  match Bridge.compileFor .cypher env blake3 home src with
  | .error _ => true
  | .ok c => match Bridge.renderFor .cypher blake3 home env.nt c with
    | .error _ => false
    | .ok t => match Bridge.compileFor .cypher env blake3 home t with
      | .ok c' => c == c'
      | .error _ => false

-- @tg: verifies:: [[openspec:frontends#Printing back]] {level: unit}
#guard queries.all fun s => back (corpusEnv s) s
#guard (lines acceptedCorpus).all fun s => back (corpusEnv s) s
#guard DiffTests.cypherQueries.all (back DiffTests.env)

/-- The construct a program is refused with. -/
def refused (q : Metastrudel.Query.Program) (p : Id) : Option Construct :=
  match Bridge.renderFor .cypher blake3 home [] ⟨q, p, ⟨[("x", 0)], .cypher⟩, {}, []⟩ with
  | .error e => if e.kind == .notExpressible then e.construct else none
  | .ok _ => none

-- a recursive program and one with `pi` are not read back, and say why
#guard refused ⟨[.mk ⟨90001⟩ [.val (.bool true), .var 0] [.call ⟨90001⟩ [.val (.bool true), .var 0]]]⟩ ⟨90001⟩ == some .recursion
#guard refused ⟨[.mk ⟨90001⟩ [.val (.bool true), .var 0] [.pi 1 [.call ⟨90002⟩ [.var 0]]]]⟩ ⟨90001⟩ == some .pi

end Metastrudel.Frontend.Cypher.DecompileTests
