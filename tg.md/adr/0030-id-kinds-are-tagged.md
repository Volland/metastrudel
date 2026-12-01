---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Id kinds are tagged by the top bit

Hash-derived ids have the top bit set and every other id has it clear, so no client can take a content id with an unrelated element.

## Context and Problem Statement

[ADR 0020](0020-identifier-space.md) put fresh ids, content ids and prelude ids into one space with no tag. Fresh ids are chosen by the caller.

A content id is a public, deterministic function of home, type and key content. Any client could therefore assert an unrelated element under the id that `€5` in `shop` will get, and every later `€5` there would fail forever, because ids are never freed. This takes no effort, unlike a hash collision (review round 2, N-04).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="top-bit" outcome="chosen">

Content ids and key-link ids are BLAKE3 output with bit 127 set. Every other id (fresh and reserved) has bit 127 clear. The kernel rejects an Element whose id kind does not match how its id must be made (`id-kind`).

</option>

<option id="trusted-clients" outcome="rejected">

Declare all clients mutually trusted. The attack disappears from the threat model but not from the store, and a buggy generator gets the same effect by accident.

</option>

<option id="separate-spaces" outcome="rejected">

Store content ids and fresh ids in separate columns or types. Every reference would need a tag, which is the top bit with extra cost.

</option>

## Decision Outcome

Chosen option: "top-bit". The shipped ULID generator produces ids with bit 127 clear until the 48-bit millisecond timestamp reaches `2^47`, in about 4,400 years.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

An id says which kind it is, and squatting a content id is rejected at assert.

</consequence>

<consequence kind="bad">

Content ids have 127 hash bits, so collision resistance drops from about 64 to about 63.5 bits. Collisions are still detected and rejected.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0020-identifier-space]] {since: "2026-12-01", note: "top bit tags hash-derived ids"}
- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
