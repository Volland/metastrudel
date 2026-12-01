---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# An id has versions; at most one is live

An id has versions with disjoint transaction intervals, and a retracted id can be asserted again.

## Context and Problem Statement

No rule said that ids are unique, and nothing defined an assert whose id already exists.

Content addressing ([ADR 0012](0012-content-addressed-ids.md)) makes that the normal case: assert `€5`, retract it, assert it again gives the same id. A store with one row per id could never hold that content again. Valid-time corrections had the same problem from the other side: "retract plus assert" ([ADR 0008](0008-immutable-elements.md)) gave a fresh-id atom a new identity.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="versions" outcome="chosen">

An id has zero or more versions with pairwise disjoint transaction intervals, and at most one is live. Asserting a live id is `duplicate-id`, except that re-asserting a live content-addressed element with identical home, declared type, subject, object and key content is a no-op ([ADR 0029](0029-content-addressed-elements-are-timeless.md)). An id whose live version the same delta retracts may also be asserted again. An id with no live version may be asserted again; the new version must agree on home, declared type, subject and object (`no-update`), and only its valid interval may differ.

</option>

<option id="one-row-forever" outcome="rejected">

One row per id for all time. Retracted content could never return, which breaks stored queries and value-like atoms.

</option>

<option id="new-id-on-reassert" outcome="rejected">

Mix the transaction time into the content hash. Equal content would no longer mean equal id across time, which defeats content addressing.

</option>

## Decision Outcome

Chosen option: "versions".

Rows are keyed by (id, transaction start). A valid-time correction is a retract and an assert of the same id in one delta, so identity is kept. The cascade still retracts the element's links, and the client asserts them again.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Id uniqueness is a stated, checked invariant, and immutability gains a rule a client can actually break (`no-update`), so it is testable.

</consequence>

<consequence kind="bad">

Point lookup and every index carry versions, and a valid-time correction of a well-connected atom rewrites all its links. A correction of a context also rewrites everything homed in it (`home-in-use`), and a correction of an element that key links point at also rewrites the values keyed on it, transitively (`key-stable`). An `amend-valid` operation with its own containment theorem is planned for M3.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0056](0056-kernel-judges-retained-history.md): a new version agrees with every retained earlier version. The `amend-valid` operation is dropped from M3 and M6: no milestone owns it; reopen it by a new change.

- amends:: [[tg.md/adr/0008-immutable-elements]] {since: "2026-12-01", note: "versions per id; valid-time correction keeps the id"}
- amends:: [[tg.md/adr/0012-content-addressed-ids]] {since: "2026-12-01", note: "re-asserting retracted content creates a version"}
- motivated_by:: [[concept-model#Concept model#Assert and retract]] {weight: primary}
