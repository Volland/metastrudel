import Metastrudel.Frontend.Sparql.Lift
import Metastrudel.Frontend.Sparql.TranslateTests

/-!
# Printing back SPARQL: round trips

Task 3.4 of `add-query-frontends`. Every query of the golden translation corpus and of the
accepted grammar corpus is translated, lifted, translated again (from the lifted AST, and from
its printed text), and must give the same Compiled query (`sameCompiled`).
-/
namespace Metastrudel.Frontend.Sparql.LiftTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Sparql.Tests
open Metastrudel.Frontend.Sparql.TranslateTests (compileSrc home queries)

/-- Translate, lift, and translate the lifted AST. -/
def viaAst (src : String) : Bool :=
  match compileSrc src with
  | .error _ => false
  | .ok c =>
    match Lift.lift c with
    | none => false
    | some q =>
      match translate blake3 home {} q with
      | .ok c2 => Lift.sameCompiled c c2
      | .error _ => false

/-- Translate, lift, print, parse and check the text, and translate it. -/
def viaText (src : String) : Bool :=
  match compileSrc src with
  | .error _ => false
  | .ok c =>
    match Lift.lift c with
    | none => false
    | some q =>
      match check {} (print q) with
      | .error _ => false
      | .ok q' =>
        match translate blake3 home {} q' with
        | .ok c2 => Lift.sameCompiled c c2
        | .error _ => false

-- @tg: verifies:: [[openspec:frontends#Printing back#Round trip through text]] {level: unit}
#guard viaText "SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }"
#guard viaAst "SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }"

#guard queries.all viaAst
#guard queries.all viaText
#guard (lines acceptedCorpus).all viaAst
#guard (lines acceptedCorpus).all viaText

-- a lifted query keeps the columns and the modifiers
#guard match compileSrc "SELECT ?x ?y WHERE { ?x ms:a ?y } ORDER BY DESC(?y) LIMIT 5 OFFSET 2" with
  | .ok c => (Lift.lift c).any fun q =>
      q.limit == some 5 && q.offset == some 2 && q.order.map (·.var) == ["y"] && q.order.map (·.dir) == [.desc]
  | .error _ => false

-- ASK has no columns
#guard match compileSrc "ASK { ?x ms:a ?y }" with
  | .ok c => (Lift.lift c).any fun q => q.form == .ask
  | .error _ => false

end Metastrudel.Frontend.Sparql.LiftTests
