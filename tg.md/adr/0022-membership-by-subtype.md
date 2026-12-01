---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Subtypes of Membership confer membership

A link of a subtype of Membership confers membership, and that family is frozen while its links exist.

## Context and Problem Statement

[ADR 0003](0003-home-implies-membership.md) defines members through "Membership links" without saying whether that means the exact type or its subtypes.

The stored-query encoding needs subtypes: `q:head` and `q:body` are subtypes of Membership, and a clause's atoms must be its members. But if subtypes count, one new `sub_of Membership` link changes the membership of every context after the fact.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="closure-frozen" outcome="chosen">

A Membership link is a link whose declared type is Membership or a subtype, at the view's time. A `sub_of` link that would change whether a link type descends from Membership is rejected while that link type or one of its subtypes has a live link.

</option>

<option id="exact-type" outcome="rejected">

Only links typed exactly Membership count. Stored clauses would have no members, and users could not define their own grouping links.

</option>

<option id="closure-unrestricted" outcome="rejected">

Subtypes count, with no restriction. Membership of existing contexts, and with it closed-context checks, could change without any write to those contexts.

</option>

## Decision Outcome

Chosen option: "closure-frozen". A link type becomes a membership type before it is used, or never. `sub_of` acyclicity becomes a kernel rule, because member scans walk the closure from M0 on.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The member index changes only when a membership link or an element is asserted or retracted, never because of a schema edit elsewhere.

</consequence>

<consequence kind="bad">

A link type with data cannot be turned into a membership type. The data must be re-asserted under a new type.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

[ADR 0031](0031-meta-link-shapes-and-frozen-families.md) applies the same freeze to the subtypes of Context (`context-type`).

- amends:: [[tg.md/adr/0003-home-implies-membership]] {since: "2026-12-01", note: "membership through subtypes of Membership, frozen while in use"}
- motivated_by:: [[concept-model#Concept model#Home and Member]] {weight: primary}
