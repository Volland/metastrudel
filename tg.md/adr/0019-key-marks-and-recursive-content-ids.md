---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Key marks sit on the type, and content ids cover key links on key links

A key mark is a `key` link from a type to a link type, and content ids cover key links on key links.

## Context and Problem Statement

[ADR 0012](0012-content-addressed-ids.md) hashes an element's direct key links as (type, object).

Two things were left open. First, the `key` link had no defined subject or object, and "a type's key link types" has no global meaning when `domain` is scoped to a signature ([ADR 0013](0013-rules-scoped-by-home.md)). Second, [ADR 0011](0011-match-and-call.md) puts an argument's position on a `q:pos` link on the `q:arg` link, which the hash did not see: `p X Y` and `p Y X` in one home got the same id.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="marks-and-recursion" outcome="chosen">

A key mark is a `key` link from a type T to a link type L: links of type L on an instance of T are its key links. T may be an atom type or a link type. A key entry is (type, object, sorted key entries of the key links on that link), recursively. An atom's id hashes home, type and its key entries; a key link's id hashes its subject and its key entry. A key link has its subject's home and valid interval. Marks are not inherited through `sub_of`, and a mark cannot change while its type has live instances.

</option>

<option id="positional-link-types" outcome="rejected">

One link type per argument position (`q:arg1..n`). ADR 0011 already rejected it: an unbounded family of types.

</option>

<option id="argument-atoms" outcome="rejected">

Make each argument an atom keyed by position and term. It works, but it doubles the elements per call and solves the problem only for queries.

</option>

## Decision Outcome

Chosen option: "marks-and-recursion". For queries, `q:arg` is key-marked on `q:Call` and `q:pos` on `q:arg`, so position is part of a Call's identity. The rule is fixed in the identity encoding `metastrudel/v1` at M0.

The homes of query elements and the ids of the `q:` vocabulary are fixed by [ADR 0032](0032-stored-query-homes-and-vocabulary-ids.md); marks are permanent and counted by [ADR 0034](0034-key-marks-are-permanent-and-complete.md).

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

"Is T content-addressed" is one global lookup, and any structure built from links on links can be content-addressed, not only flat records.

</consequence>

<consequence kind="bad">

Computing an id walks a tree of key links, and the `key-hash` check must rebuild that tree from the delta.

</consequence>

<consequence kind="risk">

A subtype of a content-addressed type is not content-addressed unless it is marked itself. Documentation must say so.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0012-content-addressed-ids]] {since: "2026-12-01", note: "defines the key mark; recursive key entries; key link home and valid interval"}
- amends:: [[tg.md/adr/0011-match-and-call]] {since: "2026-12-01", note: "argument position is part of a Call's identity"}
- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
