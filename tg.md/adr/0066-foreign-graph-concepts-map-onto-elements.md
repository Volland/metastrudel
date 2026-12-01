---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# RDF and property-graph concepts map onto Links, derived typing and scopes

A SPARQL triple and a Cypher relationship are Links, a class or node label is derived typing, a property is an Attribute link, a named graph is a Context scope, and an IRI names an Element.

## Context and Problem Statement

A SPARQL or Cypher query names things in another data model: IRIs, triples, `rdf:type`, named graphs, node labels, relationships and properties.

Metastrudel has Elements in two shapes, one declared type per Element ([ADR 0007](0007-one-declared-type.md)), Contexts and scopes ([ADR 0028](0028-global-view-is-a-scope.md)) and eight Primitives ([ADR 0009](0009-closed-primitives.md)).

The mapping fixes what every translated query means, and the reference projections that tests compare against, so it is hard to change once queries are stored.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="links-typing-scopes" outcome="chosen">

- A SPARQL triple pattern `s p o` and a Cypher relationship `(a)-[r:P]->(b)` are the DSL link atom `p S O`: a Link whose declared type is p or a subtype of p ([ADR 0044](0044-match-type-slot-exact-or-with-subtypes.md)) from subject to object. `r` binds the Link's id. A variable predicate `?p` matches Links only, binds their declared type, and never matches `rdf:type`. A Cypher node is an Atom that is a member of the scope, and a relationship is a Link between two such Atoms.
- `?x rdf:type C` (or `a`) and a Cypher node label `(n:C)` are the DSL typing atom `C X`: derived typing in the current scope (ADR 0007, [ADR 0011](0011-match-and-call.md)). Several node labels are several typing atoms. The class must be a constant.
- A Cypher property `n.k` is the Value object of a `k` Link whose subject is n. In SPARQL a Value-object Link is an ordinary triple with a literal object.
- `GRAPH c { P }` is `c |- P`. The default graph is the request's scope (a Context or All). `FROM` and `FROM NAMED` are rejected.
- An IRI names an Element: `<urn:metastrudel:id:HEX>` is that id, and any other IRI (after prefix expansion) is a surface name resolved as the DSL resolves names ([ADR 0041](0041-surface-names-resolve-through-q-name-atoms.md)). An Iri Value is written only as a literal `"…"^^xsd:anyURI`.
- Edge atoms with Role links stay what they are: an Edge is a node, and each Role link is a relationship.

</option>

<option id="relationship-as-edge-atom" outcome="rejected">

Translate each Cypher relationship into an Edge atom with two Role links. Every relationship type would need two Role types, a binary relationship would cost three Elements, and `r` would bind an Atom whose identity Cypher does not expect. Link identity already gives relationships an id and lets Attribute links sit on them.

</option>

<option id="label-as-declared-type" outcome="rejected">

Map a node label or `rdf:type` to the declared type, compared exactly. A node with two labels could not exist (ADR 0007), and `(n:Person)` would miss Employees, which surprises both RDFS and Cypher users.

</option>

<option id="iri-as-value" outcome="rejected">

Treat every IRI as an Iri Value. Resources would be literals with no identity, and no triple pattern could reach an Element.

</option>

<option id="iri-fallback" outcome="rejected">

Resolve an IRI to an Element when a name matches, and otherwise to an Iri Value. The meaning of a query would depend on what the store holds when it is compiled.

</option>

## Decision Outcome

Chosen option: "links-typing-scopes".

The reference projections that define each front-end's meaning (the RDF projection and the property-graph projection) follow the same mapping, so the translation and the reference agree by construction on what a construct denotes.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every front-end construct lands on an existing kernel concept, so no new Element shape, Meta type or kernel rule is needed. Edge atoms with Roles stay queryable from Cypher as nodes.

</consequence>

<consequence kind="bad">

The property-graph projection is lossy: a Link whose subject is a Link and whose object is an Element (such as a Binding), and a Link to an Atom outside the scope, are not visible to Cypher, and a SPARQL triple pattern cannot bind the id of the Link it matches. Such queries use the DSL.

</consequence>

<consequence kind="risk">

A Cypher property is single-valued, but an Element may have two `k` Links. The translation then gives one row per value, as SPARQL does, and the semantic-preservation law for Cypher is stated only for views where every property has at most one value. A run that meets such a property attaches the run-time note `multi-valued-property`, so the case is never silent.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0090](0090-front-end-reference-semantics-by-projection.md) (2026-12-01): one triple per Link with its declared type, and the reference reads a constant predicate as "p or any subtype" (a recorded deviation); typing triples only for members of the scope, with value classes rejected (`value-class`); `GRAPH c` only for member Contexts of the request scope; names resolve in the home library in the request's view.

Two costs of this mapping, added by the amendment:

- every IRI a query uses needs a `q:Name` atom in the home library, unless it is written as a `urn:metastrudel:id:` IRI;
- results return Elements as `urn:metastrudel:id:` IRIs, not as the IRIs the user wrote.

- motivated_by:: [[tg.md/adr/0007-one-declared-type]] {weight: primary, note: "labels and rdf:type are derived typing"}
- motivated_by:: [[tg.md/adr/0028-global-view-is-a-scope]] {weight: secondary, note: "default graph is the request scope"}
- motivated_by:: [[tg.md/adr/0065-query-front-ends-are-translators]] {weight: secondary}
- motivated_by:: [[concept-model#Concept model#Scope and absence]] {weight: secondary}
