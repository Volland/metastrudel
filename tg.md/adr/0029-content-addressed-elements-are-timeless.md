---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Content-addressed elements are timeless

A content-addressed Atom and its key links are valid at all times, and re-asserting identical content while it is live is always a no-op.

## Context and Problem Statement

Content addressing promises that equal content in one home is one element ([ADR 0012](0012-content-addressed-ids.md)).

With a valid interval that defaults to the commit time ([ADR 0023](0023-bitemporal-time-model.md)), a second assert of `€5` differed in its valid interval and was rejected as `duplicate-id`. The first writer also fixed the value's lifetime for everyone: a back-dated link to `€5` failed lifetime containment (review round 2, N-01).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="timeless" outcome="chosen">

A content-addressed Atom and its key links have the valid interval `[min Timestamp, ∞)`. It is the default for them, and any other interval is rejected (`key-hash`). Re-asserting identical home, declared type and key content while the element is live is a no-op. A key link's valid interval is checked against its subject only, not its object.

</option>

<option id="noop-ignores-valid" outcome="rejected">

Keep valid intervals on content-addressed elements, but make a re-assert with any valid interval a no-op. Deduplication works, but the first writer still decides the lifetime, and back-dated references still fail containment.

</option>

<option id="valid-in-hash" outcome="rejected">

Put the valid interval into the content id. Equal values with different intervals would be different elements, which defeats deduplication.

</option>

## Decision Outcome

Chosen option: "timeless". Values are not facts: `€5` has no lifetime, while a link that *uses* it does. A valid-time correction applies only to elements with a fresh id.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Asserting the same value or the same stored query twice is a no-op, whoever asserts it and whenever. Any link, back-dated or not, can point at a value.

</consequence>

<consequence kind="bad">

A value may name an element, such as the currency `EUR`, outside that element's valid time. Retracting `EUR` is still blocked while values key on it (`key-stable`).

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0012-content-addressed-ids]] {since: "2026-12-01", note: "content-addressed elements are timeless"}
- amends:: [[tg.md/adr/0018-versions-and-reassertion]] {since: "2026-12-01", note: "no-op compares key content, not valid time"}
- amends:: [[tg.md/adr/0023-bitemporal-time-model]] {since: "2026-12-01", note: "default valid interval of content-addressed elements"}
- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
