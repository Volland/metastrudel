---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Key marks are permanent and complete

A key mark cannot change while its type has any instance, live or retracted. Each key mark fixes how many key links of its type an instance has, and a link of a key-marked type is always a key link.

## Context and Problem Statement

Three gaps in content identity were left by [ADR 0019](0019-key-marks-and-recursive-content-ids.md).

Marks could change once every instance was retracted, so re-asserting retracted content met different marks, and "different key content" had no single meaning across versions. A Money with no `currency`, or with two, was accepted, and all incomplete Money atoms with equal amounts collapsed. And a link whose type was key-marked, but which was not a key link of its subject, had no defined id (review round 2, N-08, N-09, N-10).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="permanent-counted-marks" outcome="chosen">

`key-mark` rejects a change to T's marks while T has an instance in any version. A key mark may carry a `card` link (`min..max`). Without one, an instance has exactly one key link of the marked type; with one, the count must lie in the interval (`q:arg` on `q:Call` carries `0..*`). A Link whose declared type is key-marked on some type must be a key link of its subject, which means its type is key-marked on its subject's declared type.

</option>

<option id="ids-for-any-marked-link" outcome="rejected">

Give every link of a marked type the key-link id, even when it is not a key link of its subject. Such a link would be content-addressed but not timeless, which needs a third identity rule.

</option>

<option id="card-from-signatures" outcome="rejected">

Leave key-link counts to signature `card` rules. Those bind only conforming contexts ([ADR 0013](0013-rules-scoped-by-home.md)), and identity is global.

</option>

## Decision Outcome

Chosen option: "permanent-counted-marks".

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Content identity is a fixed, complete function of a type for all time, and every key-marked link has exactly one id rule.

</consequence>

<consequence kind="bad">

A type whose marks were wrong cannot be fixed once it has instances, even retracted ones. A new type is needed, with `succeeds` links if identity must carry over.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0056](0056-kernel-judges-retained-history.md): marks are frozen while the type has a retained instance.

- amends:: [[tg.md/adr/0019-key-marks-and-recursive-content-ids]] {since: "2026-12-01", note: "permanent marks, counts, marked links are key links"}
- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
