# Spec Delta

## Purpose

Defines the optional SPARQL and Cypher front-ends: which subset of each language is accepted, how its constructs map onto Elements, Contexts and scopes, how a query is translated into a Metastrudel DSL program and stored as the `q:` metagraph, what the translated query means, and how results, errors and printing back work. Front-ends are read-only translators ([[tg.md/adr/0065-query-front-ends-are-translators]]); the stored form and the query semantics are those of the DSL. Foreign construct names (named graph, triple pattern, node label, relationship, property, null) name source syntax only, never Metastrudel concepts.

## ADDED Requirements

### Requirement: Front-ends translate into the DSL
A front-end SHALL compile a query by a pure function `translate` into a Compiled query: a DSL program, its result shape and its request modifiers. The program SHALL be stored only as its `q:` metagraph, through the M2 encoder, and never as source text ([[tg.md/adr/0065-query-front-ends-are-translators]]). The DSL text of every Compiled query SHALL be available to the caller.
Verification: proof (`compile_eq_encode`); unit for the Rust `Frontend` impls.

#### Scenario: A SPARQL query is stored as q: elements
- **GIVEN** a `q:Library` context lib
- **WHEN** `SELECT ?x WHERE { ?x ms:owner ?y }` is compiled with home lib
- **THEN** every element of the QueryGraph is homed in lib and typed by the `q:` vocabulary

#### Scenario: Translation equals the hand-written DSL
- **WHEN** `SELECT ?x ?y WHERE { ?x ms:owns ?y }` is compiled with home lib, and the DSL text printed for it is compiled by the DSL front-end with home lib
- **THEN** the two QueryGraphs have the same root id

### Requirement: Front-ends are read-only
A front-end SHALL accept only queries. A SPARQL Update operation or a Cypher write clause (`CREATE`, `MERGE`, `SET`, `DELETE`, `REMOVE`, `FOREACH`, `LOAD CSV`) SHALL be rejected with error kind `read-only`, and compiling SHALL NOT open a write transaction.
Verification: unit (one rejection per keyword); integration (the commit count is unchanged after every rejected compile).

#### Scenario: Cypher CREATE is rejected
- **WHEN** `CREATE (n:Person) RETURN n` is compiled
- **THEN** compilation fails with kind `read-only`, construct `CREATE` and the span of the keyword, and no commit happens

#### Scenario: SPARQL INSERT DATA is rejected
- **WHEN** `INSERT DATA { ms:a ms:p ms:b }` is compiled
- **THEN** compilation fails with kind `read-only` and construct `INSERT`

### Requirement: SPARQL subset
The SPARQL front-end SHALL accept exactly the SPARQL 1.1 Query subset given by this grammar, with `ms:` predeclared as `<urn:metastrudel:name:>`, and SHALL reject every other construct.

```ebnf
Query      ::= Prologue ( Select | Ask )
Prologue   ::= ( "BASE" IRIREF | "PREFIX" PNAME_NS IRIREF )*
Select     ::= "SELECT" ( "DISTINCT" | "REDUCED" )? ( Var+ | "*" ) Where Modifiers
Ask        ::= "ASK" Where
Where      ::= "WHERE"? Group
Group      ::= "{" Triples? ( ( NotTriples | Filter ) "."? Triples? )* "}"
NotTriples ::= Group ( "UNION" Group )* | "OPTIONAL" Group | "MINUS" Group
             | "GRAPH" ( Var | Iri ) Group
Triples    ::= Subject PropList ( "." Subject PropList )* "."?
PropList   ::= Verb ObjList ( ";" Verb ObjList )*        ObjList ::= Object ( "," Object )*
Subject    ::= Var | Iri | BlankLabel | "[]"               Object  ::= Subject | Literal
Verb       ::= Var | "a" | Path
Path       ::= PathSeq ( "|" PathSeq )*   PathSeq ::= PathElt ( "/" PathElt )*
PathElt    ::= "^"? ( Iri | "(" Path ")" )
Filter     ::= "FILTER" ( "(" Expr ")" | "BOUND" "(" Var ")" | Exists )
Exists     ::= "NOT"? "EXISTS" Group
Expr       ::= Expr "||" Expr | Expr "&&" Expr | "!" Expr | "(" Expr ")" | Exists
             | "BOUND" "(" Var ")" | Term ( "=" | "!=" | "<" | "<=" | ">" | ">=" ) Term
Term       ::= Var | Iri | Literal
Modifiers  ::= ( "ORDER" "BY" ( Var | ( "ASC" | "DESC" ) "(" Var ")" )+ )?
               ( "LIMIT" INTEGER ( "OFFSET" INTEGER )? | "OFFSET" INTEGER ( "LIMIT" INTEGER )? )?
```

A `MINUS` group SHALL contain no `OPTIONAL`, and the class in `?x a C` SHALL be a constant.
Verification: unit (an accepted and a rejected query per production); fuzz (the parser never panics).

#### Scenario: Every listed form is accepted
- **WHEN** each query of the accepted-SPARQL corpus is compiled against a store that names every IRI it uses
- **THEN** each compiles without error

#### Scenario: A recursive property path is rejected
- **WHEN** `SELECT ?y WHERE { ms:a ms:knows+ ?y }` is compiled
- **THEN** compilation fails with kind `unsupported`, construct `path-+`, and the span of the `+`

#### Scenario: A variable class is rejected
- **WHEN** `SELECT ?c WHERE { ms:alice a ?c }` is compiled
- **THEN** compilation fails with kind `unsupported` and construct `variable-class`

### Requirement: Cypher subset
The Cypher front-end SHALL accept exactly the openCypher 9 subset given by this grammar and SHALL reject every other construct.

```ebnf
Query    ::= Single ( "UNION" "ALL"? Single )*
Single   ::= Match+ Return
Match    ::= "OPTIONAL"? "MATCH" Pattern ( "," Pattern )* ( "WHERE" Expr )?
Pattern  ::= Node ( Rel Node )*
Node     ::= "(" Var? ( ":" Name )* Props? ")"
Rel      ::= "-[" Inner "]->" | "<-[" Inner "]-" | "-[" Inner "]-" | "-->" | "<--" | "--"
Inner    ::= Var? ( ":" Name ( "|" Name )* )? Props?
Props    ::= "{" Name ":" Literal ( "," Name ":" Literal )* "}"
Expr     ::= Expr "OR" Expr | Expr "AND" Expr | "NOT" Expr | "(" Expr ")" | "true" | "false"
           | Operand ( "=" | "<>" | "<" | "<=" | ">" | ">=" ) Operand
           | Operand "IS" "NOT"? "NULL" | Pattern
Operand  ::= Var | Var "." Name | Literal
Return   ::= "RETURN" "DISTINCT"? ( "*" | Item ( "," Item )* ) Order? ( "SKIP" INTEGER )? ( "LIMIT" INTEGER )?
Item     ::= ( Var | Var "." Name ) ( "AS" Var )?
Order    ::= "ORDER" "BY" Key ( "," Key )*      Key ::= ( Var | Var "." Name ) ( "ASC" | "DESC" )?
```

A path pattern used as a predicate SHALL contain a relationship and bind no new named variable.
Verification: unit (an accepted and a rejected query per production); fuzz (the parser never panics).

#### Scenario: A two-hop pattern is accepted
- **WHEN** `MATCH (a:Person)-[:knows]->(b)<-[r:owner]-(e) WHERE b.age >= 18 RETURN a, e.since ORDER BY a SKIP 1 LIMIT 5` is compiled
- **THEN** it compiles without error

#### Scenario: Variable-length relationship is rejected
- **WHEN** `MATCH (a)-[:knows*1..3]->(b) RETURN b` is compiled
- **THEN** compilation fails with kind `unsupported`, construct `variable-length`, and the span of `*1..3`

#### Scenario: WITH is rejected
- **WHEN** `MATCH (a) WITH a RETURN a` is compiled
- **THEN** compilation fails with kind `unsupported` and construct `WITH`

### Requirement: Compile errors
Every compile failure SHALL be exactly one `FrontendError`: the language, a kind (`syntax`, `unsupported`, `read-only`, `unknown-name`, `ambiguous-name`, `unsupported-literal`, `literal-out-of-bounds`, `not-well-designed`, `undefined-variable` or `not-expressible`), the construct name for `unsupported` and `read-only`, a source span (1-based line and column in Unicode scalar values) and a message.
Verification: unit (one test per kind).

#### Scenario: Undefined Cypher variable
- **WHEN** `MATCH (a) RETURN b` is compiled
- **THEN** compilation fails with kind `undefined-variable` and the span of `b`

### Requirement: First fault is reported
When a query has several faults, the error SHALL be the one whose span starts first. A construct of the full language that the subset excludes SHALL be reported as `unsupported` with its construct name, never as `syntax`.
Verification: proof (`firstError_min`); unit.

#### Scenario: First fault in source order
- **WHEN** `SELECT ?x WHERE { ?x ms:p "a"@en . ?x ms:q+ ?y }` is compiled
- **THEN** the error has kind `unsupported-literal` and the span of `"a"@en`, not the later path fault

#### Scenario: Known keyword outside the subset
- **WHEN** `SELECT ?x WHERE { ?x ms:p ?y } GROUP BY ?x` is compiled
- **THEN** the error has kind `unsupported` and construct `GROUP BY`, not kind `syntax`

### Requirement: IRIs denote Elements
After prefix expansion, an IRI SHALL denote an Element: `urn:metastrudel:id:H`, with H 32 lowercase hex digits, the Element with id H; `urn:metastrudel:name:N` the Element the M2 resolver gives for N; any other IRI the Element it gives for the full IRI string. An Iri Value SHALL be written only as `"…"^^xsd:anyURI` ([[tg.md/adr/0066-foreign-graph-concepts-map-onto-elements]]).
Verification: proof (`resolveIri_literalId`); unit.

#### Scenario: Literal id IRI
- **GIVEN** alice with id 0x0186b3d2c4e5f6a7b8c9d0e1f2a3b4c5
- **WHEN** `ASK { <urn:metastrudel:id:0186b3d2c4e5f6a7b8c9d0e1f2a3b4c5> ms:name ?n }` is compiled
- **THEN** the subject slot of the Match is a reference to alice, and the name resolver is not called for it

#### Scenario: An IRI object is never a Value
- **GIVEN** no Element named `http://example.org/`
- **WHEN** `SELECT ?x WHERE { ?x ms:homepage <http://example.org/> }` is compiled
- **THEN** compilation fails with kind `unknown-name`, while `{ ?x ms:homepage "http://example.org/"^^xsd:anyURI }` compiles and matches the Iri Value

### Requirement: Names resolve to one Element
A Cypher label, relationship type or property key SHALL be resolved like an IRI, with a backtick-quoted `urn:metastrudel:id:H` as a literal id. A name that the resolver maps to no Element SHALL be rejected with `unknown-name`, and one it maps to several with `ambiguous-name`, each with the name and its span.
Verification: unit.

#### Scenario: Unknown name
- **WHEN** `SELECT ?x WHERE { ?x a ms:Unicorn }` is compiled in a store with no type named Unicorn
- **THEN** compilation fails with kind `unknown-name`, the name `Unicorn` and its span

### Requirement: Literals map to Primitives
Each literal SHALL map to one Value ([[tg.md/adr/0068-front-end-values-follow-closed-primitives]]): integer to Int; decimal (SPARQL `1.5`, `xsd:decimal`, Cypher `1.5`, parsed exactly) to Dec; string to Str; boolean to Bool; `xsd:dateTime` with a time zone to Time; `xsd:dayTimeDuration` to Duration; `xsd:base64Binary` to Bytes; `xsd:anyURI` to Iri.
Verification: proof (`literal_total`: every accepted literal is a Value within the bounds of `malformed`); unit.

#### Scenario: Decimal literal is exact
- **WHEN** the Cypher literal `1.50` is translated
- **THEN** it is the Dec Value 1.5 with the same bytes as the DSL literal `metastrudel.dec "1.50"`, and no floating-point value is formed

### Requirement: Unsupported literals are rejected
A double or exponent literal, a language-tagged string, an `xsd:dateTime` without a time zone and any other datatype SHALL be rejected with `unsupported-literal`. A literal outside the bounds of [[kernel-invariants#^malformed]], or a Time with non-zero digits below the microsecond, SHALL be rejected with `literal-out-of-bounds`.
Verification: unit (one test per datatype and per bound).

#### Scenario: Double rejected
- **WHEN** a SPARQL query containing `1e3` is compiled
- **THEN** compilation fails with kind `unsupported-literal`

#### Scenario: Integer out of range
- **WHEN** a Cypher query containing `9223372036854775808` is compiled
- **THEN** compilation fails with kind `literal-out-of-bounds`

### Requirement: Patterns map to Links
A SPARQL triple pattern `s p o` and a Cypher relationship pattern `(a)-[r:p]->(b)` SHALL translate to the DSL link atom `p S O`: a Link from S to O whose declared type is p or a subtype of p, with r bound to the Link's id. A variable predicate SHALL bind the declared type of any Link and never match a typing.
Verification: proof (`sparql_translate_sound`, `cypher_translate_sound`); differential.

#### Scenario: Relationship binds the Link
- **GIVEN** owner Link l1 from owns#7 to alice
- **WHEN** `MATCH (e)-[r:owner]->(p) RETURN r` runs
- **THEN** the only row is l1

#### Scenario: Variable predicate skips typing
- **GIVEN** alice of declared type Person with one name Link
- **WHEN** `SELECT ?p WHERE { ms:alice ?p ?o }` runs
- **THEN** the only row binds ?p to the link type name

### Requirement: Cypher relationship patterns
A Cypher relationship SHALL match only a Link whose subject and object are Atoms that are members of the scope. An undirected relationship SHALL match either direction, `T1|T2` SHALL match either type, and within one `MATCH` clause two relationship patterns SHALL never bind the same Link.
Verification: proof (`cypher_translate_sound`); differential.

#### Scenario: Relationship uniqueness within a MATCH
- **GIVEN** exactly one knows Link, from alice to bob
- **WHEN** `MATCH (a)-[r1:knows]-(b)-[r2:knows]-(c) RETURN a, c` runs
- **THEN** there is no row, because r1 and r2 would have to bind the same Link

### Requirement: Property paths expand into patterns
A SPARQL path SHALL expand into triple patterns: `p1/p2` into two patterns joined on a fresh variable, `^p` into a pattern with subject and object swapped, and `p1|p2` into a union of the two.
Verification: proof (`sparql_translate_sound`); unit.

#### Scenario: Sequence path
- **GIVEN** alice knows bob and bob knows carol
- **WHEN** `SELECT ?z WHERE { ms:alice ms:knows/ms:knows ?z }` runs
- **THEN** the only row is carol

### Requirement: Class and label patterns are derived typing
`?x a C` (or `?x rdf:type C`) and a Cypher node label `(x:C)` SHALL translate to the DSL typing atom `C X`, judged in the current scope ([[tg.md/adr/0007-one-declared-type]]). Several labels on one node SHALL be several typing atoms. A Cypher node pattern in no relationship SHALL also require x to be an Atom that is a member of the scope.
Verification: proof (`sparql_translate_sound`, `cypher_translate_sound`); differential.

#### Scenario: Subtype matches a class
- **GIVEN** Employee `sub_of` Person, and bob of declared type Employee, member of team42
- **WHEN** `MATCH (p:Person) RETURN p` runs in scope team42
- **THEN** bob is returned

#### Scenario: Two labels
- **GIVEN** type Manager with `sub_of` Employee and `sub_of` Person, and carol of declared type Manager
- **WHEN** `MATCH (m:Employee:Person) RETURN m` runs
- **THEN** carol is returned, although she has one declared type

### Requirement: Cypher properties are Attribute links
A Cypher property access `v.k` SHALL denote the Value object of a k Link from v in the scope, as an implicit optional part, so it is null when there is none. A property map `{k: lit}` SHALL require such a Link with object lit. Several such Links SHALL give one row per Value. A k Link whose object is an Element SHALL NOT be a property.
Verification: proof (`cypher_translate_sound`); differential.

#### Scenario: Missing property is null
- **GIVEN** alice with a name Link "Alice" and no age Link
- **WHEN** `MATCH (p:Person) RETURN p.name, p.age` runs
- **THEN** the row for alice is ("Alice", null)

#### Scenario: Property map filters
- **WHEN** `MATCH (p:Person {name: "Alice"}) RETURN p` runs
- **THEN** only Persons with a name Link whose object is Str "Alice" are returned

### Requirement: GRAPH is a scope
`GRAPH c { P }` SHALL translate to `c |- P`, so P is judged in Context c only. `GRAPH ?g { P }` SHALL bind ?g to each Context that is a member of the request's scope, or each visible Context when the scope is All. The default graph SHALL be the request's scope ([[tg.md/adr/0028-global-view-is-a-scope]]). `FROM`, `FROM NAMED` and Cypher `USE` SHALL be rejected with `unsupported`.
Verification: proof (`sparql_translate_sound`); differential.

#### Scenario: Named graph is a Context
- **GIVEN** alice homed in team42 and bob homed in team7, each with a name Link homed with them
- **WHEN** `SELECT ?n WHERE { GRAPH ms:team42 { ?x ms:name ?n } }` runs in scope All
- **THEN** only alice's name is returned

#### Scenario: Default graph is the request scope
- **WHEN** `SELECT ?n WHERE { ?x ms:name ?n }` runs in scope team7
- **THEN** only bob's name is returned

### Requirement: Translations are safe Datalog
Every successful translation SHALL be a non-recursive Datalog-fragment program with stratified negation that is safe in stored order ([[tg.md/adr/0054-datalog-safety-is-judged-left-to-right]]), so that it is routed to the Datalog engine. Every auxiliary predicate SHALL be homed with the entry predicate.
Verification: proof (`sparql_translate_fragment`, `cypher_translate_fragment`).

#### Scenario: OPTIONAL with a filter routes to Datalog
- **WHEN** `SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a FILTER(?a > 17) } }` is compiled and planned
- **THEN** every SCC of the program is routed to the Datalog engine, with no `floundering-risk` note

### Requirement: Optional patterns compile to binding shapes
SPARQL `OPTIONAL` and Cypher `OPTIONAL MATCH` SHALL translate as [[tg.md/adr/0069-optional-patterns-compile-to-binding-shapes]] defines: a bound flag and a Term per projected variable, and `not` of the optional part over its shared variables where it has no match. A filter inside an optional part SHALL belong to its condition. No null or unbound marker SHALL be stored or compared as a Value.
Verification: proof (`sparql_translate_sound`, `cypher_translate_sound`); differential.

#### Scenario: Optional with no match leaves the variable unbound
- **GIVEN** alice with no age Link and bob with age 30
- **WHEN** `SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }` runs
- **THEN** the rows are (alice, unbound) and (bob, 30)

#### Scenario: Filter inside OPTIONAL
- **GIVEN** bob with age 15
- **WHEN** `SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a FILTER(?a > 17) } }` runs
- **THEN** bob's row is (bob, unbound), not absent

### Requirement: Optional patterns are well-designed
A SPARQL pattern that is not well-designed (a variable of an optional part occurs outside it but not in the part it is optional to), or a Cypher `OPTIONAL MATCH` that uses a variable only an earlier `OPTIONAL MATCH` binds, SHALL be rejected with `not-well-designed`, naming the variable.
Verification: proof (`wellDesigned_check_iff`); unit.

#### Scenario: Not well-designed
- **WHEN** `SELECT * WHERE { ?x ms:p ?y OPTIONAL { ?y ms:q ?z } OPTIONAL { ?z ms:r ?w } }` is compiled
- **THEN** compilation fails with kind `not-well-designed`, naming `?z` and the span of the second `OPTIONAL`

### Requirement: Absence patterns
`FILTER NOT EXISTS { P }`, `MINUS { P }` and a negated Cypher path predicate SHALL translate to `not` of an auxiliary predicate over the variables P shares with the enclosing pattern: absence among the scope's members ([[tg.md/adr/0010-negation-is-scoped-absence]]). A `MINUS` that shares no variable with its left side SHALL remove nothing.
Verification: proof (`sparql_translate_sound`, `cypher_translate_sound`); differential.

#### Scenario: NOT EXISTS in an open context
- **GIVEN** open context team42 with alice and bob, and a manager Link from alice only
- **WHEN** `SELECT ?x WHERE { ?x a ms:Person FILTER NOT EXISTS { ?x ms:manager ?m } }` runs in scope team42
- **THEN** bob is returned

#### Scenario: MINUS with no shared variable
- **WHEN** `SELECT ?x WHERE { ?x a ms:Person MINUS { ?y a ms:Robot } }` runs
- **THEN** it returns every Person, whatever Robots exist

### Requirement: Existence patterns
`EXISTS { P }` and a positive Cypher path predicate SHALL translate to a Call of an auxiliary predicate over the shared variables. Optional parts inside `EXISTS` and `NOT EXISTS` SHALL be dropped, since they never change whether a match exists.
Verification: proof (`sparql_translate_sound`); unit.

#### Scenario: Optional inside EXISTS is dropped
- **WHEN** `ASK { ms:alice a ms:Person FILTER EXISTS { ms:alice ms:age ?a OPTIONAL { ?a ms:unit ?u } } }` is compiled
- **THEN** the auxiliary predicate has the single body goal `age alice A`

### Requirement: Filters use three-valued logic
A filter or `WHERE` expression SHALL be evaluated in Kleene logic, a comparison being unknown when a variable in it is unbound (null) or its Values are not comparable, and a row SHALL be kept only when it is true. The translation SHALL build goals T(φ) and F(φ), with no negation, that hold exactly when φ is true and false. `BOUND` and `IS NOT NULL` SHALL be true exactly when the variable is bound.
Verification: proof (`kleene_sound`).

#### Scenario: Unknown under OR
- **GIVEN** alice with no age Link and a name Link "Alice"
- **WHEN** `MATCH (p:Person) WHERE p.age > 30 OR p.name = "Alice" RETURN p` runs
- **THEN** alice is returned, because unknown OR true is true

#### Scenario: Unknown under NOT
- **WHEN** `MATCH (p:Person) WHERE NOT p.age > 30 RETURN p` runs over the same data
- **THEN** alice is not returned, because NOT unknown is unknown

### Requirement: Comparisons follow closed primitives
`=` and `!=` (Cypher `<>`) on two bound terms SHALL be Term equality, so Values of different Primitives are never equal ([[tg.md/adr/0009-closed-primitives]]). `<`, `<=`, `>`, `>=` SHALL be true or false only between two Values of the same Primitive, in that Primitive's order, and unknown otherwise. There SHALL be no numeric promotion.
Verification: proof (`kleene_sound`, with the comparison table); differential.

#### Scenario: No numeric promotion
- **GIVEN** an item with price Dec 5.0 and another with price Int 5
- **WHEN** `SELECT ?i WHERE { ?i ms:price ?p FILTER(?p = 5) }` runs
- **THEN** only the item with Int 5 is returned

#### Scenario: Ordering across primitives is unknown
- **GIVEN** a code Link with object Str "7"
- **WHEN** `MATCH (x) WHERE x.code < 10 RETURN x` and `MATCH (x) WHERE NOT x.code < 10 RETURN x` run
- **THEN** neither returns x

### Requirement: Answers are sets
The rows of a front-end query SHALL be a set: plain `SELECT`, `RETURN` and `UNION ALL` SHALL give the same rows as `SELECT DISTINCT`, `RETURN DISTINCT` and `UNION` ([[tg.md/adr/0067-front-end-answers-are-sets]]). Two rows SHALL be equal when they bind the same columns to the same Terms.
Verification: proof (the duplicate-free form of `sparql_translate_sound` and `cypher_translate_sound`); differential.

#### Scenario: Duplicate witnesses give one row
- **GIVEN** alice owns two laptops
- **WHEN** `MATCH (p)<-[:owner]-(e) RETURN p` runs
- **THEN** alice appears once

### Requirement: Aggregation is rejected
Aggregates and grouping (SPARQL `COUNT`, `SUM`, `MIN`, `MAX`, `AVG`, `SAMPLE`, `GROUP_CONCAT`, `GROUP BY`, `HAVING`, select expressions; Cypher `count`, `collect`, `sum`, `avg`, `min`, `max`) SHALL be rejected with `unsupported` and the construct name.
Verification: unit.

#### Scenario: count is rejected
- **WHEN** `MATCH (p:Person) RETURN count(p)` is compiled
- **THEN** compilation fails with kind `unsupported` and construct `count`

#### Scenario: COUNT in a select expression is rejected
- **WHEN** `SELECT (COUNT(?x) AS ?n) WHERE { ?x a ms:Person }` is compiled
- **THEN** compilation fails with kind `unsupported` and construct `select-expression`

### Requirement: Ordering and slicing are request modifiers
`ORDER BY`, `LIMIT`, `OFFSET` and `SKIP` SHALL be request modifiers, applied by the front-end to the row set and never stored in the `q:` metagraph. With `ORDER BY`, slicing SHALL apply to the whole sorted row set; without it, which rows a slice keeps is not part of the contract.
Verification: unit.

#### Scenario: Modifiers are not stored
- **WHEN** the same pattern is compiled with `LIMIT 1` and with `LIMIT 2`
- **THEN** both QueryGraphs have the same root id

### Requirement: Result order
Rows SHALL be sorted by the sort keys and then by the whole row. In SPARQL an unbound column SHALL sort before an Element reference, and that before a Value; in Cypher an Element reference before a Value, and that before null. Element references SHALL sort by id and Values by kernel Value order, and `DESC` SHALL reverse a key.
Verification: proof (`resultOrder_total`: the order is a strict total order on rows, so a sorted slice is unique); unit.

#### Scenario: Deterministic LIMIT with ties
- **GIVEN** alice and bob, both with age 30
- **WHEN** `MATCH (p:Person) RETURN p ORDER BY p.age LIMIT 1` runs twice on the in-memory store and once on a second store
- **THEN** every run returns the one of alice and bob with the smaller id

#### Scenario: Null placement
- **GIVEN** alice with no age and bob with age 30
- **WHEN** `SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } } ORDER BY ?a` and `MATCH (x:Person) RETURN x, x.age ORDER BY x.age` run
- **THEN** alice is first in the SPARQL result and last in the Cypher result

### Requirement: Requests carry scope and time
A front-end run SHALL take its scope (a Context or All) and its `AsOf` from the request, resolve them once, and resolve names and evaluate the whole Compiled query in that one view and scope ([[tg.md/adr/0047-query-time-is-a-run-parameter]]). SPARQL and Cypher text SHALL NOT select a time.
Verification: integration.

#### Scenario: Time travel
- **GIVEN** alice retracted at t2
- **WHEN** `MATCH (p:Person) RETURN p` runs as of a transaction time before t2 and as of now
- **THEN** alice is returned by the first run and not by the second

### Requirement: RDF projection
The RDF projection of a view and scope SHALL hold a triple (s, p, o) for each Link from s to o in the scope, for its declared type p and each constant predicate of the query that p is a subtype of; a triple (x, `rdf:type`, C) for each constant class C of the query and each x of derived type C in the scope; and a named graph per Context in the scope, built with that Context as scope.
Verification: proof (`rdfProj_member`: each triple comes from a member of the scope); unit (`#guard` examples).

#### Scenario: Links outside the scope are invisible
- **GIVEN** alice homed in team42, and a name Link on alice homed in team7
- **WHEN** the RDF projection of scope team42 is built
- **THEN** it holds no name triple for alice

### Requirement: Property-graph projection
The property-graph projection of a view and scope SHALL have as nodes the Atoms that are members of the scope; as relationships the Links in the scope between two nodes; as labels of a node its derived types among the query's labels; and as properties of an Element its Value-object Links in the scope.
Verification: proof (`pgProj_member`); unit (`#guard` examples).

#### Scenario: Link to an outside Atom is not a relationship
- **GIVEN** a knows Link in team42 from alice, a member of team42, to dave, who is not
- **WHEN** the property-graph projection of team42 is built
- **THEN** dave is not a node and the knows Link is not a relationship, while the RDF projection of team42 holds the knows triple

### Requirement: Reference evaluators
`Sparql.Ref.eval` SHALL implement the SPARQL 1.1 algebra (W3C SPARQL 1.1 Query §18) over the RDF projection, and `Cypher.Ref.eval` the openCypher 9 semantics of the accepted clauses over the property-graph projection, both with the value rules of [[tg.md/adr/0068-front-end-values-follow-closed-primitives]] and in `metastrudel-ref`.
Verification: unit (`#guard`s pinned from W3C and TCK examples).

#### Scenario: Reference keeps bag rows
- **GIVEN** alice owns two laptops
- **WHEN** `Cypher.Ref.eval` runs `MATCH (p)<-[:owner]-(e) RETURN p` on the projection
- **THEN** it returns alice twice, and the duplicate-free form once

### Requirement: SPARQL semantic preservation
For every accepted SPARQL query, well-formed view, scope and resolver consistent with the view, the rows of the translated query under the query semantics SHALL equal the duplicate-free rows of `Sparql.Ref.eval` on the RDF projection, with request modifiers applied in the same way to both.
Verification: proof (`sparql_translate_sound`, possibly a tracked `sorry`); differential (Rust engines against `Sparql.Ref.eval`).

#### Scenario: Generated SPARQL queries agree with the reference
- **GIVEN** a generated view with at most 60 Elements over 4 contexts, and a generated accepted SPARQL query
- **WHEN** the translated query runs on the in-memory store and `Sparql.Ref.eval` runs on the projection in `metastrudel-ref`
- **THEN** the two row sets are equal

### Requirement: Cypher semantic preservation
For every accepted Cypher query, every well-formed view and scope where each property has at most one Value per Element, and every consistent resolver, the rows of the translated query SHALL equal the duplicate-free rows of `Cypher.Ref.eval` on the property-graph projection, with request modifiers applied in the same way to both.
Verification: proof (`cypher_translate_sound`, possibly a tracked `sorry`); differential (Rust engines against `Cypher.Ref.eval`).

#### Scenario: Generated Cypher queries agree with the reference
- **GIVEN** a generated view with at most 60 Elements and single-valued properties, and a generated accepted Cypher query
- **WHEN** the translated query runs on the in-memory store and `Cypher.Ref.eval` runs on the projection
- **THEN** the two row sets are equal

### Requirement: Variable names do not change identity
Consistently renaming the variables of a source query SHALL NOT change the root id of its QueryGraph. Source variable names SHALL be kept only as non-key `q:hints`.
Verification: proof (`sparql_translate_rename`, `cypher_translate_rename`, with the M2 α-normal form).

#### Scenario: Renamed query has the same id
- **WHEN** `SELECT ?a WHERE { ?a ms:name ?b }` and `SELECT ?x WHERE { ?x ms:name ?y }` are compiled with one home
- **THEN** their root ids are equal

### Requirement: Printing back
Each front-end SHALL render a Compiled query, or a decoded stored query in the image of its translation, in its own language, printing an Element reference by the symbol of a `q:Name` atom that targets it when there is one and as a `urn:metastrudel:id:` IRI otherwise. Compiling the rendered text SHALL give the same root id and request modifiers.
Verification: proof (`sparql_lift_translate`, `cypher_lift_translate`); unit (property test: print then parse gives a normalised AST back).

#### Scenario: Round trip through text
- **WHEN** `SELECT ?x WHERE { ?x a ms:Person ; ms:name ?n }` is compiled, rendered to SPARQL and compiled again
- **THEN** both compiles give the same root id

### Requirement: Rendering outside the image
Rendering a stored query that is not in the image of a front-end's translation SHALL fail with kind `not-expressible`, naming the first construct outside it (such as `recursion`, `pi` or `hypothetical`). Rendering any stored query to the DSL SHALL succeed.
Verification: unit.

#### Scenario: A recursive rule is not expressible
- **GIVEN** a stored DSL query that calls a recursive `reach` predicate
- **WHEN** it is rendered to Cypher
- **THEN** rendering fails with kind `not-expressible` and construct `recursion`, and rendering it to the DSL succeeds

### Requirement: SPARQL result format
SPARQL results SHALL use the SPARQL 1.1 Query Results JSON Format: an Element reference as a `uri` term `urn:metastrudel:id:<32 lowercase hex>`, a Value as a literal with the XSD datatype of its Primitive (Str with none), and an unbound variable omitted from its binding. `ASK` SHALL return a `boolean` member.
Verification: unit (golden files per Primitive and for unbound variables).

#### Scenario: Dec printed canonically
- **WHEN** a row binding ?p to Dec 1.5 is serialised
- **THEN** the term is `{"type":"literal","value":"1.5","datatype":"http://www.w3.org/2001/XMLSchema#decimal"}`

### Requirement: Cypher result format
Cypher results SHALL be rows of optional Terms in `RETURN` order, with column names from the items or aliases. Their JSON form SHALL use the test-vector encoding (ids as 32-hex strings, 64-bit integers as decimal strings, bytes as base64), with null for an unbound column.
Verification: unit (golden files).

#### Scenario: Null column in JSON
- **WHEN** the row (alice, null) of `RETURN p, p.age` is serialised
- **THEN** it is an object with key `p` holding alice's id as 32-hex and key `p.age` holding null

### Requirement: SPARQL conformance corpus
The query evaluation tests of the W3C SPARQL 1.1 test suite SHALL be classified in a manifest in `testvectors/frontends/sparql/` as `pass`, `deviation` (with the ADR that explains it) or `excluded` (with the reason). Each `pass` test SHALL pass with results compared as sets, and no `deviation` or `excluded` test SHALL pass.
Verification: integration.

#### Scenario: SPARQL manifest is enforced
- **WHEN** the SPARQL conformance job runs
- **THEN** every test classified `pass` passes, and no test classified `deviation` or `excluded` passes

### Requirement: Cypher conformance corpus
The openCypher TCK scenarios of the features named in design D10 SHALL be classified in a manifest in `testvectors/frontends/cypher/` like the SPARQL tests and enforced the same way. A scenario's setup `CREATE` statements SHALL be loaded by a test-only loader that asserts Elements, never through the front-end.
Verification: integration.

#### Scenario: TCK manifest is enforced
- **WHEN** the Cypher conformance job runs
- **THEN** every scenario classified `pass` passes, and no scenario classified `deviation` or `excluded` passes
