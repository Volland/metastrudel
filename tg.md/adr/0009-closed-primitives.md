---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Closed value primitives; no composite values

Values come from eight fixed primitives. There are no composite values.

## Context and Problem Statement

Users want domain value types (Email, Money, GeoPoint). Each kernel value type costs encoding, ordering, indexing and Lean work. Composite values would add a third storage thing next to atoms and links.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="closed-primitives" outcome="chosen">

Eight fixed primitives (Bool, Int, Dec, Str, Bytes, Time, Duration, Iri). Scalar user types are refinements. Structured types are atoms with attribute links, optionally content-addressed for value semantics. There is no cross-primitive equality.

</option>

<option id="composite-values" outcome="rejected">

User-defined struct or tuple values in the object column. They are convenient, but they reintroduce unidentified parts ("attribute of an attribute") that the metagraph exists to remove, and they add a third shape.

</option>

## Decision Outcome

Chosen option: "closed-primitives". `Duration` was added to the predesign's seven because bitemporal data needs it routinely. This also resolves predesign open question 7.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="bad">

Money-like data costs an atom plus links instead of one cell. Content-addressing recovers value equality, but not the row count.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
