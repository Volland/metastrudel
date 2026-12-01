---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A Root context, and a home that always exists

The prelude has a Root context that is its own home, and a home is always a live context.

## Context and Problem Statement

[ADR 0003](0003-home-implies-membership.md) gives every element exactly one home, and uses home to end the membership regress.

Home itself was left without a base: every context needs a home, and the prelude had no context instance. Nothing checked that a home is a context, and retracting a context left its elements live with a retracted home, although the same situation for types is blocked (type in use).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="root-and-checks" outcome="chosen">

The prelude contains one context, Root, which is its own home and the home of the prelude. An element's home must be a live element typed by Context or a subtype, and following homes must reach Root. Retracting a context is rejected while it is the home of a live element that the same transaction does not retract.

</option>

<option id="optional-home" outcome="rejected">

Make home optional, with "no home" as the top level. It adds an `Option` to every row and a special case to every scoped query.

</option>

<option id="cascade-home" outcome="rejected">

Retracting a context retracts everything asserted in it. One retract could then remove an unbounded part of the database.

</option>

## Decision Outcome

Chosen option: "root-and-checks". Root is an open context and stays open, because Meta is closed to client links. Root is **not** the global view: its members are only what is homed in it.

The global view is the scope All ([ADR 0028](0028-global-view-is-a-scope.md)). A home must also stay a context: the Context family is frozen while in use ([ADR 0031](0031-meta-link-shapes-and-frozen-families.md)).

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Homes form a tree rooted at Root, so provenance always resolves, and `member_of_home` needs no side condition.

</consequence>

<consequence kind="bad">

Removing a context is a deliberate, explicit transaction that lists its elements. There is no bulk "drop context" in the kernel.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0003-home-implies-membership]] {since: "2026-12-01", note: "Root context, home check, home in use"}
- motivated_by:: [[concept-model#Concept model#Home and Member]] {weight: primary}
