---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# The kernel checks the shape of Meta links, and freezes the Context family

Each prelude link type has fixed subject and object kinds that the kernel checks, and a type cannot enter or leave the Context family while it has instances.

## Context and Problem Statement

Kernel rules read prelude links: `key-hash` reads `key`, `sub-cycle` and every subtype scan read `sub_of`, `home` reads the subtypes of Context, and membership reads Membership links.

Nothing checked their endpoints: a `key` link to a Value, a `sub_of` link to a Data atom, or a Membership link from a non-context were all accepted. Retracting an unused intermediate type could also detach a user context type from Context and leave live elements with a non-context home (review round 2, N-05, N-07, N-20).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="shape-and-freeze" outcome="chosen">

A rule `meta-shape` checks the subject and object kinds of every client link whose declared type is a prelude link type, or a Parameter (a binding). A rule `context-type` rejects a `sub_of` change that alters whether a type descends from Context while that type or one of its subtypes has a live instance, as `member-type` already does for Membership. Clients may not subtype the classifier types Type, LinkType, Role, Attribute, Parameter and Signature, which the kernel recognises by exact declared type.

</option>

<option id="signature-checks" outcome="rejected">

Leave the shapes to signature checking at M1. Kernel rules would then be defined over links of any shape, and an M0 store would accept data that M1 must reject.

</option>

<option id="recheck-home" outcome="rejected">

Re-check `home` for every element whose home's type changed family. That makes a `sub_of` retract cost a scan of every home, with a violation that names elements the client did not touch.

</option>

## Decision Outcome

Chosen option: "shape-and-freeze". `refines` is shaped as type → type of the same kind; the predicate that refines a type attaches at M1 through a prelude link type added then. A `card` value is a Str `min..max` (`max` may be `*`).

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Every kernel rule reads well-formed Meta links, and a type's place in the Context and Membership families changes only before it is used.

</consequence>

<consequence kind="bad">

A context type with live instances cannot be moved under another supertype that leads to Context. Its contexts must be re-created under the new type.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0021-root-context-and-home-integrity]] {since: "2026-12-01", note: "the Context family is frozen while in use"}
- amends:: [[tg.md/adr/0022-membership-by-subtype]] {since: "2026-12-01", note: "the same freeze, applied to Context"}
- amends:: [[tg.md/adr/0006-three-named-layers]] {since: "2026-12-01", note: "the kernel checks Meta link shapes"}
- motivated_by:: [[concept-model#Concept model#Home and Member]] {weight: primary}
