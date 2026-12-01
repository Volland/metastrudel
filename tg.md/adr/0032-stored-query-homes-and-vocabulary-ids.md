---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Stored queries share one home, and the q: vocabulary has reserved ids

Every element of a stored query has the home of the context that stores it, and the q: vocabulary has fixed ids in a reserved sub-range, so query ids are the same in every store.

## Context and Problem Statement

[ADR 0019](0019-key-marks-and-recursive-content-ids.md) fixes the content-id rule at M0. For stored queries two inputs were still open.

If a clause's atoms were homed in the clause, the ids would form a cycle: clause id → key entry → atom id → atom home → clause id. And the `q:` vocabulary had no fixed ids, so the same query would hash to different ids in different stores, and golden query ids could not exist (review round 2, N-06).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="one-home-reserved-vocabulary" outcome="chosen">

All elements of a stored query (program, clauses, atoms, variables and their links) have one home H, the context that stores the query. Structure is carried only by key links and `q:` Membership subtypes, never by home, so no id depends on another element of the same query through its home. The `q:` vocabulary, including the predicate `of`, is a **shipped vocabulary**: Schema elements with fixed ids in `[2^15, 2^16)`, homed in Root and present from store creation, like the prelude. Queries SHOULD be stored in a dedicated context of type `q:Library`, so that their elements do not mix with data by home.

</option>

<option id="home-in-clause" outcome="rejected">

Home atoms in their clause. The content ids become circular.

</option>

<option id="freeze-at-m2" outcome="rejected">

Leave homes and ids to M2. The identity rule frozen at M0 would then not yet be known to work for its main consumer.

</option>

## Decision Outcome

Chosen option: "one-home-reserved-vocabulary". The reserved range `[0, 2^16)` splits into the prelude `[1, 2^15)` and shipped vocabularies `[2^15, 2^16)`. The M2 change lists the `q:` ids; M0 reserves the range and fixes the rule.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A query's content id is the same in every store and can be pinned as a golden id. There is no id cycle.

</consequence>

<consequence kind="bad">

A query stored in a data context is a member of that context and is judged by its signature. A dedicated `q:Library` context avoids this, but it is a convention, not a rule.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0019-key-marks-and-recursive-content-ids]] {since: "2026-12-01", note: "query homes and vocabulary ids"}
- amends:: [[tg.md/adr/0011-match-and-call]] {since: "2026-12-01", note: "one home per stored query"}
- amends:: [[tg.md/adr/0020-identifier-space]] {since: "2026-12-01", note: "reserved range split into prelude and shipped vocabularies"}
- motivated_by:: [[concept-model#Concept model#Stored queries]] {weight: primary}
