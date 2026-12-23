import Metastrudel.Frontend.Common
import Metastrudel.Frontend.Filter
import Metastrudel.Frontend.Literal

/-!
# The SPARQL subset: abstract syntax

The SPARQL front-end of `add-query-frontends` (design D3,
[[tg.md/adr/0065-query-front-ends-are-translators]]): the AST the parser of
`Parse.lean` builds for the grammar of the spec requirement SPARQL subset.

* Prefixed names are expanded by the parser, so every IRI is a full IRI string.
* A blank node `_:b` is a variable named `_:b`; `[]` is a variable named
  `_:#L.C` after its position. Blank-node variables are never projected (D4).
* A group is a list of elements in source order; a `UNION` of one group is a
  nested group.
* Every leaf keeps its span, so later phases can blame it.
-/
namespace Metastrudel.Frontend.Sparql

open Metastrudel.Frontend

/-- A subject, object or filter operand. -/
inductive Node
  | var (v : String) (sp : Span)
  | iri (s : String) (sp : Span)
  | lit (l : LitForm) (sp : Span)
  deriving DecidableEq, Repr, Inhabited

/-- A property path without recursion: an IRI, `^p`, `p1/p2` and `p1|p2`. -/
inductive Path
  | iri (s : String) (sp : Span)
  | inv (p : Path)
  | seq (a b : Path)
  | alt (a b : Path)
  deriving DecidableEq, Repr, Inhabited

/-- A verb: a variable predicate, `a`, or a path (a plain IRI is a path). -/
inductive Verb
  | var (v : String) (sp : Span)
  | a (sp : Span)
  | path (p : Path)
  deriving DecidableEq, Repr, Inhabited

mutual
/-- A filter expression, with design D3's precedence already applied. -/
inductive Expr
  | or (a b : Expr)
  | and (a b : Expr)
  | not (e : Expr)
  | cmp (op : SrcCmp) (a b : Node) (sp : Span)
  | bound (v : String) (sp : Span)
  | exists (neg : Bool) (g : List Elt) (sp : Span)

/-- One element of a group graph pattern. -/
inductive Elt
  | triple (s : Node) (p : Verb) (o : Node)
  | union (gs : List (List Elt))
  | optional (g : List Elt) (sp : Span)
  | minus (g : List Elt) (sp : Span)
  | graph (n : Node) (g : List Elt) (sp : Span)
  | filter (e : Expr)
end

deriving instance Repr for Expr, Elt

instance : Inhabited Expr := ⟨.bound "" default⟩
instance : Inhabited Elt := ⟨.union []⟩

/-- The query form: `SELECT` (with `DISTINCT` or `REDUCED` noted, and `none`
for `*`) or `ASK`. -/
inductive Form
  | select (distinct : Bool) (proj : Option (List (String × Span)))
  | ask
  deriving DecidableEq, Repr, Inhabited

structure OrderKey where
  var : String
  dir : Dir
  span : Span
  deriving DecidableEq, Repr, Inhabited

-- @tg: implements:: [[openspec:frontends#SPARQL subset]]
/-- A query of the subset. -/
structure Query where
  form : Form
  where_ : List Elt
  order : List OrderKey := []
  limit : Option Nat := none
  offset : Option Nat := none
  deriving Repr, Inhabited

/-- Blank-node variables are written `_:…`. -/
def isBlank (v : String) : Bool :=
  match v.toList with
  | '_' :: ':' :: _ => true
  | _ => false

end Metastrudel.Frontend.Sparql
