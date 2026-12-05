import Metastrudel.Frontend.Common
import Metastrudel.Frontend.Filter
import Metastrudel.Frontend.Literal

/-!
# The Cypher subset: abstract syntax

The Cypher front-end of `add-query-frontends` (design D3,
[[tg.md/adr/0065-query-front-ends-are-translators]]): the AST the parser of
`Parse.lean` builds for the grammar of the spec requirement Cypher subset.

* A relationship written `--`, `-->` or `<--` is a `RelPat` with no variable,
  types or properties.
* A `WHERE` predicate is an `Expr`; a path pattern in it is a path predicate.
* Every leaf keeps its span, so later phases can blame it.
-/
namespace Metastrudel.Frontend.Cypher

open Metastrudel.Frontend

/-- A name (variable, label, relationship type, property key) with its span. -/
structure Ident where
  name : String
  span : Span
  deriving DecidableEq, Repr, Inhabited

/-- `key: literal` in a property map. -/
structure PropEntry where
  key : Ident
  value : LitForm
  span : Span
  deriving DecidableEq, Repr, Inhabited

structure NodePat where
  var : Option Ident := none
  labels : List Ident := []
  props : List PropEntry := []
  span : Span
  deriving DecidableEq, Repr, Inhabited

/-- The direction a relationship is written in. -/
inductive Direction
  | out
  | inc
  | either
  deriving DecidableEq, Repr, Inhabited

structure RelPat where
  var : Option Ident := none
  types : List Ident := []
  props : List PropEntry := []
  dir : Direction
  span : Span
  deriving DecidableEq, Repr, Inhabited

/-- `(a)-[r]->(b)<-[s]-(c)`: a head node and the steps after it. -/
structure PathPat where
  head : NodePat
  steps : List (RelPat × NodePat) := []
  deriving DecidableEq, Repr, Inhabited

/-- A comparison operand: a variable, a property access or a literal. -/
inductive Operand
  | var (v : Ident)
  | prop (v k : Ident)
  | lit (l : LitForm) (sp : Span)
  deriving DecidableEq, Repr, Inhabited

/-- A `WHERE` expression, with design D3's precedence already applied. -/
inductive Expr
  | or (a b : Expr)
  | and (a b : Expr)
  | not (e : Expr)
  | bool (b : Bool) (sp : Span)
  | cmp (op : SrcCmp) (a b : Operand) (sp : Span)
  /-- `a IS NULL`, or `a IS NOT NULL` when `neg`. -/
  | isNull (neg : Bool) (a : Operand) (sp : Span)
  | path (p : PathPat)
  deriving DecidableEq, Repr, Inhabited

structure MatchClause where
  optional : Bool
  pats : List PathPat
  cond : Option Expr := none
  span : Span
  deriving DecidableEq, Repr, Inhabited

/-- A returned item: a variable or a property access, and its `AS` name. -/
structure Item where
  e : Operand
  alias : Option Ident := none
  deriving DecidableEq, Repr, Inhabited

structure SortKey where
  e : Operand
  dir : Dir := .asc
  span : Span
  deriving DecidableEq, Repr, Inhabited

structure Single where
  clauses : List MatchClause
  distinct : Bool := false
  /-- `RETURN *` (then `items` is empty). -/
  star : Bool := false
  items : List Item := []
  order : List SortKey := []
  skip : Option (Nat × Span) := none
  limit : Option (Nat × Span) := none
  /-- Where `RETURN` stands. -/
  span : Span
  deriving DecidableEq, Repr, Inhabited

-- @tg: implements:: [[openspec:frontends#Cypher subset]]
/-- A query of the subset: its parts, joined by `UNION` (`false`) or `UNION ALL` (`true`). -/
structure Query where
  first : Single
  rest : List (Bool × Single) := []
  deriving DecidableEq, Repr, Inhabited

end Metastrudel.Frontend.Cypher
