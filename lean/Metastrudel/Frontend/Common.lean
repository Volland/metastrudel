import Metastrudel.Codec

/-!
# Front-end common definitions

Shared by the SPARQL and Cypher front-ends of `add-query-frontends`
(design D1, D3, D6 and D12; [[tg.md/adr/0065-query-front-ends-are-translators]]).

* `Lang`, `ErrorKind`, `Span`, `Phase`, `Construct` and `FrontendError`: one
  compile failure is exactly one `FrontendError`.
* `RunErrorKind` and `RunError`: what a run reports instead of rows.
* `Compiled`, `ResultShape`, `Modifiers`: what `translate` returns. The program
  is a canonical `Query.Program`; shape and modifiers belong to the request.
* `ResultRow`: per projected column, a Term or unbound.
* `Limits`: the compile and run limits of the spec requirement Front-end limits.
-/
namespace Metastrudel.Frontend

/-- The source language of a front-end query. -/
inductive Lang
  | sparql
  | cypher
  deriving DecidableEq, Repr, Hashable, Inhabited

/-! ## Compile errors -/

-- @tg: implements:: [[openspec:frontends#Compile errors]]
-- @tg: implements:: [[openspec:frontends#Compile error kinds]]
/-- The fourteen kinds of a compile failure. -/
inductive ErrorKind
  | syntax
  | unsupported
  | readOnly
  | unknownName
  | ambiguousName
  | valueClass
  | unsupportedLiteral
  | literalOutOfBounds
  | notWellDesigned
  | optionalVarInAbsence
  | undefinedVariable
  | orderByUnprojected
  | limit
  | notExpressible
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace ErrorKind

def all : List ErrorKind :=
  [.syntax, .unsupported, .readOnly, .unknownName, .ambiguousName, .valueClass,
   .unsupportedLiteral, .literalOutOfBounds, .notWellDesigned, .optionalVarInAbsence,
   .undefinedVariable, .orderByUnprojected, .limit, .notExpressible]

/-- The kind as the spec and the error format spell it. -/
def name : ErrorKind → String
  | .syntax => "syntax"
  | .unsupported => "unsupported"
  | .readOnly => "read-only"
  | .unknownName => "unknown-name"
  | .ambiguousName => "ambiguous-name"
  | .valueClass => "value-class"
  | .unsupportedLiteral => "unsupported-literal"
  | .literalOutOfBounds => "literal-out-of-bounds"
  | .notWellDesigned => "not-well-designed"
  | .optionalVarInAbsence => "optional-var-in-absence"
  | .undefinedVariable => "undefined-variable"
  | .orderByUnprojected => "order-by-unprojected"
  | .limit => "limit"
  | .notExpressible => "not-expressible"

theorem mem_all (k : ErrorKind) : k ∈ all := by cases k <;> decide

end ErrorKind

/-- The five phases of design D3, in the order they run. -/
inductive Phase
  | syntax
  | constructs
  | literals
  | names
  | structure_
  deriving DecidableEq, Repr, Hashable, Inhabited

def Phase.rank : Phase → Nat
  | .syntax => 1 | .constructs => 2 | .literals => 3 | .names => 4 | .structure_ => 5

/-- The phase that reports a kind. `limit` belongs to the phase that measures
it, and `not-expressible` is a rendering error, so neither has a fixed phase. -/
def ErrorKind.phase? : ErrorKind → Option Phase
  | .syntax => some .syntax
  | .unsupported | .readOnly => some .constructs
  | .unsupportedLiteral | .literalOutOfBounds => some .literals
  | .unknownName | .ambiguousName | .valueClass => some .names
  | .undefinedVariable | .notWellDesigned | .optionalVarInAbsence | .orderByUnprojected =>
    some .structure_
  | .limit | .notExpressible => none

/-- A source position: 1-based line, and column in Unicode scalar values. -/
structure Pos where
  line : Nat
  col : Nat
  deriving DecidableEq, Repr, Hashable, Inhabited

instance : LT Pos := ⟨fun a b => a.line < b.line ∨ (a.line = b.line ∧ a.col < b.col)⟩
instance : LE Pos := ⟨fun a b => a.line < b.line ∨ (a.line = b.line ∧ a.col ≤ b.col)⟩
instance (a b : Pos) : Decidable (a < b) := inferInstanceAs (Decidable (_ ∨ _))
instance (a b : Pos) : Decidable (a ≤ b) := inferInstanceAs (Decidable (_ ∨ _))

/-- A source span, from `start` up to (excluding) `stop`. -/
structure Span where
  start : Pos
  stop : Pos
  deriving DecidableEq, Repr, Hashable, Inhabited

/-! ## Construct names (design D3, D9) -/

/-- The closed list of construct names used in `unsupported`, `read-only` and
`not-expressible` errors. A name shared by both languages (`CREATE`, `DELETE`,
`function`, `arithmetic`, `unary-minus`, `IN`) is one constructor. -/
inductive Construct
  -- SPARQL Update (read-only)
  | insert_ | delete_ | load | clear | create | drop | copy | move | add
  -- SPARQL, unsupported
  | construct_ | describe | from_ | fromNamed | groupBy | having | selectExpression
  | aggregate | bind | values | service | subquery | pathStar | pathPlus | pathOpt
  | pathNeg | collection | blankPropertyList | function | arithmetic | unaryMinus | in_
  | orderExpression | variableClass | optionalInMinus | quotedTriple
  -- Cypher writes (read-only)
  | merge | set | detach | remove | foreach | loadCsv
  -- Cypher, unsupported
  | with_ | unwind | call | use | explain | profile | namedPath | count | collect | sum
  | avg | min | max | variableLength | shortestPath | list | mapExpression | case_
  | stringPredicate | regex | parameter | xor | existsSubquery | labelExpression
  | returnExpression
  -- not-expressible (design D9)
  | recursion | pi | hypothetical | cut | nonFlagEntry
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Construct

def all : List Construct :=
  [.insert_, .delete_, .load, .clear, .create, .drop, .copy, .move, .add,
   .construct_, .describe, .from_, .fromNamed, .groupBy, .having, .selectExpression,
   .aggregate, .bind, .values, .service, .subquery, .pathStar, .pathPlus, .pathOpt,
   .pathNeg, .collection, .blankPropertyList, .function, .arithmetic, .unaryMinus, .in_,
   .orderExpression, .variableClass, .optionalInMinus, .quotedTriple,
   .merge, .set, .detach, .remove, .foreach, .loadCsv,
   .with_, .unwind, .call, .use, .explain, .profile, .namedPath, .count, .collect, .sum,
   .avg, .min, .max, .variableLength, .shortestPath, .list, .mapExpression, .case_,
   .stringPredicate, .regex, .parameter, .xor, .existsSubquery, .labelExpression,
   .returnExpression,
   .recursion, .pi, .hypothetical, .cut, .nonFlagEntry]

theorem mem_all (c : Construct) : c ∈ all := by cases c <;> decide

/-- The stable construct name of design D3 and D9. -/
def name : Construct → String
  | .insert_ => "INSERT" | .delete_ => "DELETE" | .load => "LOAD" | .clear => "CLEAR"
  | .create => "CREATE" | .drop => "DROP" | .copy => "COPY" | .move => "MOVE" | .add => "ADD"
  | .construct_ => "CONSTRUCT" | .describe => "DESCRIBE" | .from_ => "FROM"
  | .fromNamed => "FROM NAMED" | .groupBy => "GROUP BY" | .having => "HAVING"
  | .selectExpression => "select-expression" | .aggregate => "aggregate" | .bind => "BIND"
  | .values => "VALUES" | .service => "SERVICE" | .subquery => "subquery"
  | .pathStar => "path-*" | .pathPlus => "path-+" | .pathOpt => "path-?" | .pathNeg => "path-!"
  | .collection => "collection" | .blankPropertyList => "blank-property-list"
  | .function => "function" | .arithmetic => "arithmetic" | .unaryMinus => "unary-minus"
  | .in_ => "IN" | .orderExpression => "order-expression" | .variableClass => "variable-class"
  | .optionalInMinus => "optional-in-minus" | .quotedTriple => "quoted-triple"
  | .merge => "MERGE" | .set => "SET" | .detach => "DETACH" | .remove => "REMOVE"
  | .foreach => "FOREACH" | .loadCsv => "LOAD CSV"
  | .with_ => "WITH" | .unwind => "UNWIND" | .call => "CALL" | .use => "USE"
  | .explain => "EXPLAIN" | .profile => "PROFILE" | .namedPath => "named-path"
  | .count => "count" | .collect => "collect" | .sum => "sum" | .avg => "avg"
  | .min => "min" | .max => "max" | .variableLength => "variable-length"
  | .shortestPath => "shortestPath" | .list => "list" | .mapExpression => "map-expression"
  | .case_ => "CASE" | .stringPredicate => "string-predicate" | .regex => "regex"
  | .parameter => "parameter" | .xor => "XOR" | .existsSubquery => "exists-subquery"
  | .labelExpression => "label-expression" | .returnExpression => "return-expression"
  | .recursion => "recursion" | .pi => "pi" | .hypothetical => "hypothetical" | .cut => "cut"
  | .nonFlagEntry => "non-flag-entry"

def ofName? (s : String) : Option Construct := all.find? (·.name == s)

end Construct

/-- The construct table of design D3: per language and kind, its names. -/
def constructTable : Lang → ErrorKind → List Construct
  | .sparql, .readOnly => [.insert_, .delete_, .load, .clear, .create, .drop, .copy, .move, .add]
  | .sparql, .unsupported =>
    [.construct_, .describe, .from_, .fromNamed, .groupBy, .having, .selectExpression,
     .aggregate, .bind, .values, .service, .subquery, .pathStar, .pathPlus, .pathOpt, .pathNeg,
     .collection, .blankPropertyList, .function, .arithmetic, .unaryMinus, .in_,
     .orderExpression, .variableClass, .optionalInMinus, .quotedTriple]
  | .cypher, .readOnly => [.create, .merge, .set, .delete_, .detach, .remove, .foreach, .loadCsv]
  | .cypher, .unsupported =>
    [.with_, .unwind, .call, .use, .explain, .profile, .namedPath, .count, .collect, .sum,
     .avg, .min, .max, .function, .variableLength, .shortestPath, .list, .mapExpression,
     .case_, .arithmetic, .unaryMinus, .stringPredicate, .regex, .in_, .parameter, .xor,
     .existsSubquery, .labelExpression, .returnExpression]
  | _, .notExpressible => [.recursion, .pi, .hypothetical, .cut, .nonFlagEntry]
  | _, _ => []

-- @tg: implements:: [[openspec:frontends#Compile errors]]
/-- Exactly one compile failure: the language, the kind, the construct for
`unsupported`, `read-only` and `not-expressible`, the limit's name and value
for `limit`, the name or variable an error names, a span and a message. -/
structure FrontendError where
  lang : Lang
  kind : ErrorKind
  construct : Option Construct := none
  limit : Option (String × Nat) := none
  subject : Option String := none
  span : Span
  message : String := ""
  deriving DecidableEq, Repr, Inhabited

/-! ## Run errors (design D6) -/

/-- The run outcomes of the query spec (interface A11). -/
inductive RunOutcome
  | complete
  | truncated
  | exhausted
  | cancelled
  | failed
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A run error: a run outcome the front-end cannot serialise as rows
(`outcome`), or a run limit such as `sorted-rows` (`limit`). -/
inductive RunErrorKind
  | outcome
  | limit
  deriving DecidableEq, Repr, Hashable, Inhabited

structure RunError where
  kind : RunErrorKind
  outcome : Option RunOutcome := none
  limit : Option (String × Nat) := none
  message : String := ""
  deriving DecidableEq, Repr, Inhabited

/-! ## Compiled queries (design D1, D6) -/

/-- A source variable name, without its `?`, `$` or backticks. -/
abbrev Name := String

/-- The result shape: the projected columns, each a column name and its
position, in projection order, and the language (which fixes null
placement in `resultOrder`). -/
structure ResultShape where
  columns : List (Name × Nat)
  lang : Lang
  deriving DecidableEq, Repr, Inhabited

inductive Dir
  | asc
  | desc
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Request modifiers: sort keys (column positions in the shape, each with a
direction), offset and limit. They are never stored. -/
structure Modifiers where
  order : List (Nat × Dir) := []
  offset : Nat := 0
  limit : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

-- @tg: implements:: [[openspec:frontends#Front-ends translate into the DSL]]
/-- What a front-end returns: the program, the id of its entry predicate (an
`auxName`, task 2.6), the result shape and the request modifiers. -/
structure Compiled where
  program : Query.Program
  entry : Id
  shape : ResultShape
  modifiers : Modifiers
  /-- The names of the program's predicates (every `auxName`, with its arity), which
  the M2 encoder stores as the `q:Pred` nodes of the program. -/
  locals : List Query.Local := []
  deriving DecidableEq, Repr, Inhabited

/-- One result row: per projected column, a Term or unbound. -/
abbrev ResultRow := List (Option Term)

/-- The cell of column `i` (unbound past the end). -/
def ResultRow.cell (r : ResultRow) (i : Nat) : Option Term := (r[i]?).join

/-! ## Limits (spec requirement Front-end limits) -/

-- @tg: implements:: [[openspec:frontends#Front-end limits]]
structure Limits where
  /-- Source text, in bytes. -/
  sourceBytes : Nat := 65536
  /-- Nesting of groups, patterns or expressions. -/
  depth : Nat := 64
  /-- Optional parts, counting Cypher property accesses. -/
  optionals : Nat := 64
  unions : Nat := 256
  /-- Clauses of a Compiled program. -/
  clauses : Nat := 4096
  /-- Rows `ORDER BY` may sort in one run. -/
  sortedRows : Nat := 1000000
  deriving DecidableEq, Repr, Inhabited

/-- The limit names used in `limit` errors. -/
def Limits.named (l : Limits) : List (String × Nat) :=
  [("source-size", l.sourceBytes), ("depth", l.depth), ("optional-parts", l.optionals),
   ("union-branches", l.unions), ("program-clauses", l.clauses), ("sorted-rows", l.sortedRows)]

/-! ## Checks -/

#guard ErrorKind.all.length == 14
#guard (ErrorKind.all.map ErrorKind.name).eraseDups.length == 14

/-- The construct names of design D3 (and D9's not-expressible list), as written there. -/
def d3Names : List String :=
  -- SPARQL, read-only
  ["INSERT", "DELETE", "LOAD", "CLEAR", "CREATE", "DROP", "COPY", "MOVE", "ADD"] ++
  -- SPARQL, unsupported
  ["CONSTRUCT", "DESCRIBE", "FROM", "FROM NAMED", "GROUP BY", "HAVING", "select-expression",
   "aggregate", "BIND", "VALUES", "SERVICE", "subquery", "path-*", "path-+", "path-?", "path-!",
   "collection", "blank-property-list", "function", "arithmetic", "unary-minus", "IN",
   "order-expression", "variable-class", "optional-in-minus", "quoted-triple"] ++
  -- Cypher, read-only
  ["CREATE", "MERGE", "SET", "DELETE", "DETACH", "REMOVE", "FOREACH", "LOAD CSV"] ++
  -- Cypher, unsupported
  ["WITH", "UNWIND", "CALL", "USE", "EXPLAIN", "PROFILE", "named-path", "count", "collect", "sum",
   "avg", "min", "max", "function", "variable-length", "shortestPath", "list", "map-expression",
   "CASE", "arithmetic", "unary-minus", "string-predicate", "regex", "IN", "parameter", "XOR",
   "exists-subquery", "label-expression", "return-expression"] ++
  -- not-expressible (D9)
  ["recursion", "pi", "hypothetical", "cut", "non-flag-entry"]

-- Each construct name of D3 is in `Construct` exactly once, and `Construct` has no other.
#guard d3Names.all fun s => (Construct.all.filter (·.name == s)).length == 1
#guard Construct.all.all fun c => d3Names.contains c.name
#guard (Construct.all.map Construct.name).eraseDups.length == Construct.all.length
-- The table reproduces D3 row by row.
#guard (constructTable .sparql .readOnly).map Construct.name ==
  ["INSERT", "DELETE", "LOAD", "CLEAR", "CREATE", "DROP", "COPY", "MOVE", "ADD"]
#guard (constructTable .cypher .readOnly).map Construct.name ==
  ["CREATE", "MERGE", "SET", "DELETE", "DETACH", "REMOVE", "FOREACH", "LOAD CSV"]
#guard (constructTable .sparql .unsupported).length == 26
#guard (constructTable .cypher .unsupported).length == 29
#guard ((constructTable .sparql .readOnly ++ constructTable .sparql .unsupported ++
    constructTable .cypher .readOnly ++ constructTable .cypher .unsupported ++
    constructTable .sparql .notExpressible).map Construct.name) == d3Names
#guard Construct.ofName? "path-+" == some .pathPlus
#guard Construct.ofName? "GROUP BY" == some .groupBy

end Metastrudel.Frontend
