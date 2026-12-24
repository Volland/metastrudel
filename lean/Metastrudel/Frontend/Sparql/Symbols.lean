import Metastrudel.Frontend.Sparql.Check

/-!
# Printing Elements by their symbols

A query read back from a program names every Element by its id IRI. `named` writes the
symbol of a `q:Name` atom instead, where there is one that resolves to that Element.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel Metastrudel.Frontend

/-- The name IRI of an Element whose id IRI is `s`, when a symbol the printer can write as a
prefixed name resolves to it; `s` itself otherwise. -/
def symIri (nt : Query.NameTable) (s : String) : String :=
  match literalId? s with
  | none => s
  | some x =>
    let names := (nt.filter (·.2.1 == x)).map (·.1) ++ (Query.shippedNames.filter (·.2 == x)).map (·.1)
    ((names.filter fun n => !n.isEmpty && n.toList.all isWordChar).map (namePrefix ++ ·)).find? (fun t =>
      match resolveIri nt t with | .ok y => y == x | .error _ => false) |>.getD s

def namedNode (nt : Query.NameTable) : Node → Node
  | .iri s sp => .iri (symIri nt s) sp
  | n => n

def namedPath (nt : Query.NameTable) : Path → Path
  | .iri s sp => .iri (symIri nt s) sp
  | .inv p => .inv (namedPath nt p)
  | .seq a b => .seq (namedPath nt a) (namedPath nt b)
  | .alt a b => .alt (namedPath nt a) (namedPath nt b)

mutual
def namedE (nt : Query.NameTable) : Expr → Expr
  | .or a b => .or (namedE nt a) (namedE nt b)
  | .and a b => .and (namedE nt a) (namedE nt b)
  | .not e => .not (namedE nt e)
  | .cmp op a b sp => .cmp op (namedNode nt a) (namedNode nt b) sp
  | .bound v sp => .bound v sp
  | .exists n g sp => .exists n (namedG nt g) sp
def namedElt (nt : Query.NameTable) : Elt → Elt
  | .triple s v o => .triple (namedNode nt s) (match v with | .path p => .path (namedPath nt p) | v => v) (namedNode nt o)
  | .union gs => .union (namedGs nt gs)
  | .optional g sp => .optional (namedG nt g) sp
  | .minus g sp => .minus (namedG nt g) sp
  | .graph n g sp => .graph (namedNode nt n) (namedG nt g) sp
  | .filter e => .filter (namedE nt e)
def namedG (nt : Query.NameTable) : List Elt → List Elt
  | [] => []
  | e :: es => namedElt nt e :: namedG nt es
def namedGs (nt : Query.NameTable) : List (List Elt) → List (List Elt)
  | [] => []
  | g :: gs => namedG nt g :: namedGs nt gs
end

-- @tg: implements:: [[openspec:frontends#Printing back]]
/-- The query with every Element it can name by a symbol named by that symbol. -/
def named (nt : Query.NameTable) (q : Query) : Query := { q with where_ := namedG nt q.where_ }

end Metastrudel.Frontend.Sparql
