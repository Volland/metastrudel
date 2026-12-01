---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A Match names its type exactly or with subtypes, and may fix the shape

A Match carries its type in one of two slots, `q:type` (the declared type exactly) or `q:isa` (the declared type or a subtype), and an optional `q:shape`; link-type sugar uses `q:isa`.

## Context and Problem Statement

A Match maps onto a `ScanPattern`, whose type filter is exact or the subtype closure, and whose shape may be fixed. The five slots of [ADR 0011](0011-match-and-call.md) say neither.

The stored form has to fix the meaning, because a stored query is data that every engine reads the same way.

The sugar `p S O` reads as "a live link of type p". For Membership, the glossary counts links of every subtype as membership, so exact matching would surprise.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="two-slots" outcome="chosen">

The type sits in `q:type` (exact) or in `q:isa` (with subtypes), never both. `q:shape` is an optional key link to the shipped constant `q.atom` or `q.link`. `el E H T S O` uses `q:type` and shape Link, `el E H T` uses `q:type` and no shape, `q.atom E H T` uses shape Atom, and `p S O` for a link type p uses `q:isa`.

</option>

<option id="flag" outcome="rejected">

A Bool key link `q:withSubtypes` next to `q:type`. A false flag and a missing flag would be two encodings of one Match, so the encoding would not be canonical without an extra rule.

</option>

<option id="engine-decides" outcome="rejected">

Leave subtype matching to the planner. The same stored query would then mean different things in different engines.

</option>

## Decision Outcome

Chosen option: "two-slots". The decoded Match has the five slots, a `withSubtypes` flag and an optional shape, which is what the query engine consumes.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The stored form fixes the scan filter, and `p S O` over a Membership subtype matches as the glossary says.

</consequence>

<consequence kind="bad">

Two key marks for one logical slot. The kernel cannot reject a Match with both, so `decode` reports it as malformed, and the explicit surface form `q.match E H T I S O K` with both T and I given fails to encode with `bad-slot`.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0011-match-and-call]] {since: "2026-12-01", note: "type slot exact or with subtypes; optional shape"}
- motivated_by:: [[tg.md/adr/0022-membership-by-subtype]] {weight: primary}
