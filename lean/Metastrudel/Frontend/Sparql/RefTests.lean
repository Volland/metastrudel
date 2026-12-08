import Metastrudel.Frontend.Sparql.Ref

/-!
# SPARQL reference evaluator: examples

`#guard`s pinning `Sparql.Ref.eval` on small datasets modelled on the W3C `data-r2`
categories: basic graph patterns, optional, union, graph, minus, filters, property paths,
the variable predicate and the subtype reading of a constant predicate (task 5.2).
-/
namespace Metastrudel.Frontend.Sparql.RefTests

open Metastrudel Metastrudel.Frontend Metastrudel.Frontend.Sparql Metastrudel.Frontend.Sparql.Ref

def alice : Id := ⟨1⟩
def bob : Id := ⟨2⟩
def carol : Id := ⟨3⟩
def knows : Id := ⟨10⟩
def name : Id := ⟨11⟩
def age : Id := ⟨12⟩
def friend : Id := ⟨13⟩
def person : Id := ⟨20⟩
def ctx1 : Id := ⟨40⟩

def t (s : Id) (p : RdfPred) (o : Term) : Triple := ⟨s, p, o⟩

def defaultTriples : List Triple :=
  [t alice (.link knows) (.ref bob), t bob (.link knows) (.ref carol),
   t alice (.link name) (.val (.int 100)), t bob (.link name) (.val (.int 200)),
   t alice (.link age) (.val (.int 30)), t bob (.link age) (.val (.int 15)),
   t alice (.link friend) (.ref carol),
   t alice .typ (.ref person), t bob .typ (.ref person), t carol .typ (.ref person)]

def ctx : Ctx :=
  { nt := [("alice", alice, ⟨0⟩), ("bob", bob, ⟨0⟩), ("carol", carol, ⟨0⟩), ("knows", knows, ⟨0⟩),
           ("name", name, ⟨0⟩), ("age", age, ⟨0⟩), ("friend", friend, ⟨0⟩), ("Person", person, ⟨0⟩),
           ("ctx1", ctx1, ⟨0⟩)]
    -- friend sub_of knows
    supers := fun x => if x == friend then [friend, knows] else [x]
    ds := ⟨defaultTriples, [(ctx1, [t bob (.link name) (.val (.int 999))])]⟩ }

/-- The rows of a query over the example dataset. -/
def rows (src : String) : Option (List ResultRow) :=
  match parse src with
  | .ok ⟨some q, _⟩ => some (evalRows ctx q)
  | _ => none

def r (x : Id) : Option Term := some (.ref x)
def v (n : Int) : Option Term := some (.val (.int n))

-- basic graph pattern
#guard rows "SELECT ?x ?y WHERE { ?x ms:name ?y }" == some [[r alice, v 100], [r bob, v 200]]
-- a join; `alice friend carol` also matches `knows` (the subtype reading), `bob knows carol`
#guard rows "SELECT ?z WHERE { ms:alice ms:knows ?y . ?y ms:knows ?z }" == some [[r carol]]
-- typing triples
#guard rows "SELECT ?x WHERE { ?x a ms:Person }" == some [[r alice], [r bob], [r carol]]
-- optional: a person without an age keeps its row, unbound
#guard rows "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }" ==
  some [[r alice, v 30], [r bob, v 15], [r carol, none]]
-- optional with a filter: bob's age fails it, so his row stays, unbound
#guard rows "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a FILTER(?a > 17) } }" ==
  some [[r alice, v 30], [r bob, none], [r carol, none]]
-- union is a bag
#guard rows "SELECT ?x WHERE { { ?x ms:name ?n } UNION { ?x ms:age ?n } }" ==
  some [[r alice], [r bob], [r alice], [r bob]]
-- a filter on a variable the optional part left unbound
#guard rows "SELECT ?x WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } FILTER(!BOUND(?a)) }" ==
  some [[r carol]]
-- minus
#guard rows "SELECT ?x WHERE { ?x a ms:Person MINUS { ?x ms:age ?a } }" == some [[r carol]]
-- minus with no shared variable removes nothing
#guard rows "SELECT ?x WHERE { ?x a ms:Person MINUS { ?y ms:age ?a } }" ==
  some [[r alice], [r bob], [r carol]]
-- a named graph of a member Context
#guard rows "SELECT ?n WHERE { GRAPH ms:ctx1 { ?x ms:name ?n } }" == some [[v 999]]
#guard rows "SELECT ?g WHERE { GRAPH ?g { ?x ms:name ?n } }" == some [[r ctx1]]
-- property paths: a sequence, an inverse, an alternative
#guard rows "SELECT ?z WHERE { ms:alice ms:knows/ms:knows ?z }" == some [[r carol]]
#guard rows "SELECT ?x WHERE { ms:carol ^ms:knows ?x }" == some [[r bob], [r alice]]
#guard rows "SELECT ?o WHERE { ms:alice (ms:name|ms:age) ?o }" == some [[v 100], [v 30]]
-- the variable predicate binds the declared type of a Link and never a typing
#guard rows "SELECT ?p WHERE { ms:alice ?p ms:carol }" == some [[r friend]]
-- a comparison of incomparable Terms is unknown, so the row is dropped
#guard rows "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a < ?x) }" == some []
-- three-valued logic: unknown || true is true, unknown && true is unknown
#guard rows "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a < ?x || ?a > 20) }" == some [[r alice]]
#guard rows "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a < ?x && ?a > 20) }" == some []
-- EXISTS and NOT EXISTS
#guard rows "SELECT ?x WHERE { ?x a ms:Person FILTER EXISTS { ?x ms:age ?a } }" == some [[r alice], [r bob]]
#guard rows "SELECT ?x WHERE { ?x a ms:Person FILTER NOT EXISTS { ?x ms:age ?a } }" == some [[r carol]]
-- a filter inside EXISTS applies to the group: alice's age is bound, so `!BOUND(?a)` fails
#guard rows "SELECT ?x WHERE { ?x a ms:Person FILTER EXISTS { ?x ms:age ?a FILTER(!BOUND(?a)) } }" == some []
#guard rows "SELECT ?x WHERE { ?x a ms:Person FILTER EXISTS { ?x ms:age ?a FILTER(?a > 20) } }" == some [[r alice]]
#guard rows "SELECT ?x WHERE { ?x a ms:Person FILTER NOT EXISTS { ?x ms:age ?a FILTER(?a > 20) } }" == some [[r bob], [r carol]]

end Metastrudel.Frontend.Sparql.RefTests
