---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Type facts are global; rules are scoped to the signature that asserts them

What a type is holds globally. Domain, range and cardinality rules bind only the signature that asserts them.

## Context and Problem Statement

[ADR 0004](0004-signatures-are-contexts.md) puts rules (`domain`, `range`, `card`) as links on the link type.

A link type is one global element, so two signatures sharing `owner` would overwrite each other's cardinality, and users would have to subtype just to change a number. Every link already has a home that says who asserted it.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="home-scoped-rules" outcome="chosen">

What a type *is* (`sub_of`, `refines`, `key`, the declared type) is global. What is *allowed* (`domain`, `range`, `card`) binds only contexts conforming to the signature that is the rule link's home. `extends` and multiple conformance combine rules by intersection, so extensions only tighten.

</option>

<option id="global-rules" outcome="rejected">

Rules are global on the link type, as ADR 0004 implied. Link types cannot be reused across signatures with different rules.

</option>

<option id="subtype-per-signature" outcome="rejected">

Require `team_owner sub_of owner` for every variation. This causes type explosion and turns reuse into ceremony.

</option>

## Decision Outcome

Chosen option: "home-scoped-rules". It reuses home (provenance) as the scoping mechanism, so it adds no new concept beyond `extends`.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Link types are reusable vocabulary, and signatures are composable through `extends`.

</consequence>

<consequence kind="bad">

"Which rules apply to `owner`?" has no context-free answer. The FastChecker's rule table is keyed by (signature, link type), and an empty intersection is a schema error raised on `extends` or `conforms_to`.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0004-signatures-are-contexts]] {since: "2026-11-30", note: "rules scoped by home"}
- motivated_by:: [[concept-model#Concept model#Signature]] {weight: primary}
