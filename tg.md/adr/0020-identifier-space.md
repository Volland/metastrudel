---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Identifier space: 128 bits, with collisions detected and no injectivity axiom

Ids are 128 bits. Content-id collisions are detected and rejected, and no injectivity axiom is assumed.

## Context and Problem Statement

Ids are persisted and referenced by every element, so their width and construction are hard to change.

The first design used a 128-bit truncation of BLAKE3 for content ids and one Lean axiom that this truncation is injective. A function from unbounded input to 128 bits is not injective, and the hash is a concrete Lean function, so the axiom contradicted the definitions. A collision was also never detected: the second content silently became the first element.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="detect-collisions" outcome="chosen">

`Id` is `u128`. Ids `[0, 2^16)` are reserved: the prelude uses `[1, 2^15)`, shipped vocabularies use `[2^15, 2^16)` ([ADR 0032](0032-stored-query-homes-and-vocabulary-ids.md)), and 0 is never an id. Fresh ids come from a caller-supplied generator; the shipped one is a monotonic ULID. Content ids are the first 16 bytes of BLAKE3 over domain-tagged identity bytes. There is no axiom: `NoCollision` is a decidable part of well-formedness, and asserting a content id that already has a version with different key content is rejected (`id-collision`). The kernel takes the hash as a parameter.

</option>

<option id="injectivity-axiom" outcome="rejected">

Keep the axiom. Every theorem that uses it would rest on an inconsistent assumption.

</option>

<option id="wide-ids" outcome="rejected">

256-bit ids. Collision resistance would be ample, but every row, index key and link doubles its id cost, for a risk that detection already turns into a rejected commit.

</option>

## Decision Outcome

Chosen option: "detect-collisions". Uniqueness of fresh ids is not trusted either: `duplicate-id` enforces it. `Metastrudel/Axioms.lean` stays in the tree, empty, so that any future axiom has one place to appear and be reviewed.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The Lean development has no axioms of its own, and the collision path is testable by injecting a weak hash.

</consequence>

<consequence kind="risk">

128 bits give about 64 bits of collision resistance. A party that can assert chosen content can, with large effort, make another party's assert fail. It cannot make two contents merge. Widening `Id` is a new identity encoding.

</consequence>

<consequence kind="bad">

Fresh ids, content ids and prelude ids share one space. *Amended by [ADR 0030](0030-id-kinds-are-tagged.md):* bit 127 now tags hash-derived ids, so an id says which kind it is and a content id cannot be taken by an unrelated element.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0056](0056-kernel-judges-retained-history.md): collisions are detected against retained versions.

- amends:: [[tg.md/adr/0012-content-addressed-ids]] {since: "2026-12-01", note: "no injectivity axiom; collisions are detected"}
- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
