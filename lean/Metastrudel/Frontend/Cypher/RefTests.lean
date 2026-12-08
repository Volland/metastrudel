import Metastrudel.Frontend.Cypher.Ref
import Metastrudel.Frontend.Cypher.Parse

/-!
# Cypher reference evaluator: examples

`#guard`s pinning `Cypher.Ref` on a small property graph: the reference keeps a bag of
rows, and the duplicate-free form is the set of them.
-/
namespace Metastrudel.Frontend.Cypher.RefTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Cypher Metastrudel.Frontend.Cypher.Ref

def alice : Id := ⟨1⟩
def laptop1 : Id := ⟨2⟩
def laptop2 : Id := ⟨3⟩
def owner : Id := ⟨10⟩

/-- Alice owns two laptops. -/
def ctx : Ctx :=
  { nt := [("owner", owner, ⟨0⟩), ("alice", alice, ⟨0⟩)]
    supers := fun x => [x]
    pg := { nodes := [alice, laptop1, laptop2]
            rels := [⟨⟨20⟩, owner, laptop1, alice⟩, ⟨⟨21⟩, owner, laptop2, alice⟩]
            labels := []
            props := [] } }

def bag (src : String) : Option (List ResultRow) :=
  match parse src with
  | .ok ⟨some q, _⟩ => some (evalUnmodified ctx q)
  | _ => none

-- @tg: verifies:: [[openspec:frontends#Reference evaluators#Reference keeps bag rows]] {level: unit}
#guard bag "MATCH (p)<-[:owner]-(e) RETURN p" == some [[some (.ref alice)], [some (.ref alice)]]
-- the duplicate-free form is the one row
#guard (bag "MATCH (p)<-[:owner]-(e) RETURN p").map (·.eraseDups) == some [[some (.ref alice)]]

end Metastrudel.Frontend.Cypher.RefTests
