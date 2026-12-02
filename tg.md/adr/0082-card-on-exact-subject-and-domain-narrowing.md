---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Card intervals conflict only on one exact link type, and a new domain rule may narrow a card check

`rule-conflict` intersects `card` intervals only among rules on exactly one link type. Adding rules only adds violations, except that a new `domain` rule can narrow what a `card` rule checks.

## Context and Problem Statement

[ADR 0036](0036-rule-intersection-and-conflicts.md) intersects every applicable `card` interval and claims that adding a rule can only add violations (`conforms_antitone`). Review round 3 found both false.

TY-05: a `card` rule on `owner` counts every Link at or below `owner`, while one on `co_owner` counts only `co_owner` Links. `owner card 2..2` with `co_owner card 0..1` was reported as a conflict, yet two plain `owner` Links satisfy both.

TY-04: a `card` rule checks the subjects of Member Links plus, if L has an applicable `domain`, every Member typed by all the `domain` types. With `owner domain owns` and `owner card 1..1`, owns#9 with no owner Link fails. Adding `owner domain Audited` (Lease `sub_of` both) removes owns#9 from the checked set, and the violation disappears with no replacement.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="exact-subject-restated-law" outcome="chosen">

`rule-conflict` intersects `card` intervals only among the rules whose subject is exactly L; `domain` and `range` stay as they are, judged over every applicable rule. `conforms_antitone` is restated: a larger rule table that brings no new `domain` rule only adds violations. That covers added `range` and `card` rules, added member cardinalities, and added `extends` or `conforms_to` Links whose closure adds no `domain` rule. An added `domain` rule can shrink the set a `card` rule checks; this is recorded as a bad consequence.

</option>

<option id="checked-set-without-domain" outcome="rejected">

Make the `card` checked set independent of `domain` rules (only the subjects of Member Links, or every Member). The first loses the lower bound for subjects with no Link at all, which is what `card 1..1` is for; the second checks Members of every type against every `card` rule.

</option>

<option id="intersect-all-card" outcome="rejected">

Keep intersecting every applicable `card` interval. It reports conflicts that a valid graph satisfies, against the definition of a rule conflict as rules no type can meet together.

</option>

## Decision Outcome

Chosen option: "exact-subject-restated-law". The glossary entry "Extends" ("extending can only tighten") needs the same qualification; the final round-3 pass edits it.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A rule conflict is reported only for rules that no graph can meet together, and the restated `conforms_antitone` is provable.

</consequence>

<consequence kind="bad">

Adding a `domain` rule, directly or through a new `extends` or `conforms_to` Link, can relax a `card` lower bound: a Member that was checked and failed is no longer checked. A schema author who adds a `domain` rule can lose a violation without being told.

</consequence>

<consequence kind="risk">

Two `card` rules on a supertype and a subtype that no graph can both meet in practice (for example `owner card 0..0` and `co_owner card 1..1`) are not reported as a conflict; the data violates one of them instead.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Clarified (2026-12-01, M1 implementation): `rule-conflict` reports one violation per live link type with applicable rules, subtypes included. A link type that inherits conflicting rules by `sub_of` gets its own violation: co_owner, inheriting both `range` rules of owner, is named beside owner ([[typing-rules#^rule-conflict]]).

- amends:: [[tg.md/adr/0036-rule-intersection-and-conflicts]] {since: "2026-12-01", note: "card intervals conflict only on the exact subject; conforms_antitone excludes added domain rules"}
- motivated_by:: [[concept-model#Concept model#Signature]] {weight: primary}
- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {weight: secondary}
