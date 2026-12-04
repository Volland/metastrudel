---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Front-end reference semantics by projection: one triple per Link, members only

The RDF and property-graph projections hold one triple or relationship per Link with its declared type, typing only for members of the scope, and named graphs only for member Contexts. Names resolve in the home library.

## Context and Problem Statement

M7 defines each front-end's meaning by a reference evaluator over a projection of a view and a scope ([ADR 0066](0066-foreign-graph-concepts-map-onto-elements.md)). As drafted, the projections and the translation disagree in three places, so the soundness theorems are false:

- The RDF projection adds a triple for each supertype predicate named in the query, while a variable predicate binds only the declared type. With `friend sub_of knows`, `SELECT ?p WHERE { :alice :knows ?o . :alice ?p ?o }` gives {friend, knows} under the reference and {friend} under the translation.
- `?x a C` translates to a typing atom alone, and M4's `of` neither requires membership nor rejects Values. Non-members are returned, and `?n a ms:Age` can return a Value that is not stored.
- `GRAPH c { P }` translates to `c |- P`, and scopes do not accumulate ([ADR 0046](0046-scopes-do-not-accumulate.md)). A query in scope team7 can then read team42, which the projection of team7 does not hold.

Names were also resolved in the request scope, while [ADR 0041](0041-surface-names-resolve-through-q-name-atoms.md) resolves them in the encoding (home) scope.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="declared-type-projection" outcome="chosen">

- The RDF projection holds one triple (s, p, o) per Link in the scope, with p the Link's declared type. A property-graph relationship carries its Link's declared type.
- The reference reads a constant predicate or relationship type q as "q or any subtype of q", the same reading as the DSL link atom ([ADR 0044](0044-match-type-slot-exact-or-with-subtypes.md)). This is a recorded deviation from W3C and openCypher, which match the predicate exactly.
- A variable predicate matches Link triples only and never a typing triple.
- Typing triples (x, `rdf:type`, C) and node labels exist only for Elements x that are members of the scope. The translation is `el X _ _, C X`.
- A class or label whose type is a Primitive or a refined value type is rejected with `value-class`.
- `GRAPH c { P }` is allowed only for a Context c that is a member of the request scope: the translation is `el c _ _, c |- P`, so a Context outside the scope gives no rows. `GRAPH ?g` ranges over the member Contexts of the request scope. The projection holds a named graph only for those Contexts.
- IRIs and names resolve through the `q:Name` atoms that are members of the request's home library, in the request's view, as the DSL resolves them.

</option>

<option id="supertype-triples" outcome="rejected">

Keep a triple for each supertype predicate the query names, and make a variable predicate bind supertypes as well. A variable predicate would then need the query's constants to decide its bindings, and the projection would depend on the query text more than it must.

</option>

<option id="graph-escapes-scope" outcome="rejected">

Keep `GRAPH c` as a plain scope change and redefine the projection to hold every visible Context as a named graph. The request scope would no longer bound what a query reads, and access control by scope would stop working for front-end queries.

</option>

## Decision Outcome

Chosen option: "declared-type-projection". ADR 0066 is amended.

The deviation list of the conformance manifests gains `subtype-predicate`, for tests where a predicate or relationship type would match only exactly.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The translation and the reference agree on link subtypes, typing and named graphs, so the soundness theorems can be stated and the differential tests can generate link subtypes, value classes, non-members and `GRAPH` outside the scope.

</consequence>

<consequence kind="bad">

Every IRI a query uses must have a `q:Name` atom in the home library, or it must be written as a `urn:metastrudel:id:` IRI. Results return Elements as `urn:metastrudel:id:` IRIs, not as the IRIs the user wrote.

</consequence>

<consequence kind="risk">

Users who expect exact predicate matching get Links of subtypes too. Conformance tests that depend on exact matching are classified `deviation` with the reason `subtype-predicate`.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0046-scopes-do-not-accumulate]] {since: "2026-12-01", note: "GRAPH c translates as el c _ _, c |- P"}
- amends:: [[tg.md/adr/0028-global-view-is-a-scope]] {since: "2026-12-01", note: "typing triples and GRAPH limited to the request scope"}
- amends:: [[tg.md/adr/0007-one-declared-type]] {since: "2026-12-01", note: "typing triples only for members of the request scope"}
- amends:: [[tg.md/adr/0066-foreign-graph-concepts-map-onto-elements]] {since: "2026-12-01", note: "declared-type triples, members-only typing, GRAPH within the request scope, names in the home library"}
- motivated_by:: [[tg.md/adr/0046-scopes-do-not-accumulate]] {since: "2026-12-01", weight: primary, note: "GRAPH c must not escape the request scope"}
- motivated_by:: [[tg.md/adr/0044-match-type-slot-exact-or-with-subtypes]] {since: "2026-12-01", weight: secondary, note: "the link atom matches subtypes"}
- motivated_by:: [[tg.md/adr/0041-surface-names-resolve-through-q-name-atoms]] {since: "2026-12-01", weight: secondary, note: "names resolve in the encoding scope"}
