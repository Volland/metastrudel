---
type: [Decision, ADR]
status: accepted
date: 2026-11-30
decision-makers: [Volodymyr Pavlyshyn]
---
# Content-addressed ids via key links, with home in the hash

A content-addressed id is the hash of the element's home, type and key links.

## Context and Problem Statement

Predesign open question 1 asked whether stored queries should have content-addressed ids (identical queries collapse, which is good for caching) or random ids (per-query annotations).

The same need comes up for value-like atoms such as Money ([ADR 0009](0009-closed-primitives.md)). Two forces make a naive content hash impossible. Every element has exactly one home ([ADR 0003](0003-home-implies-membership.md)), and elements are immutable ([ADR 0008](0008-immutable-elements.md)).

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="key-links-with-home" outcome="chosen">

The Meta link type `key` marks link types that form their subject's identity. A content-addressed id is `hash(home, type, sorted key links)`. For queries, every structural `q:` link is key, and `q:Var` ids are binding positions, so α-equivalent queries collapse. Annotations and `q:hint` are non-key links.

</option>

<option id="random-plus-hash-attr" outcome="rejected">

Random ids plus a `q:hash` attribute, as the predesign proposed. This gives no deduplication by identity, there are two ways to ask "is this the same query?", and `encode` needs a fresh-id supply.

</option>

<option id="hash-without-home" outcome="rejected">

A pure content hash. The same content asserted in two contexts would need one id with two homes, which contradicts ADR 0003.

</option>

## Decision Outcome

Chosen option: "key-links-with-home". `encode` becomes a pure function, so determinism and `encode_alpha` come for free.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Identical queries and equal Money values are one element per context. Sharing across contexts goes through Membership.

</consequence>

<consequence kind="bad">

`q:hint` names attach to a shared, deduplicated structure: two authors of the same query in one context see each other's variable names.

</consequence>

<consequence kind="risk">

A key link cannot be retracted on its own. To correct content-addressed data, retract the whole element and assert a new one.

</consequence>

## More Information

Amended by [ADR 0018](0018-versions-and-reassertion.md) (re-assertion), [ADR 0019](0019-key-marks-and-recursive-content-ids.md) (key marks, recursive key entries), [ADR 0020](0020-identifier-space.md) (no injectivity axiom, collision detection), [ADR 0029](0029-content-addressed-elements-are-timeless.md) (timeless values), [ADR 0030](0030-id-kinds-are-tagged.md) (id kind bit) and [ADR 0034](0034-key-marks-are-permanent-and-complete.md) (permanent, counted marks).

See also [ADR 0025](0025-identity-and-storage-encodings.md).

- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
- motivated_by:: [[tg.md/adr/0003-home-implies-membership]] {weight: secondary}
