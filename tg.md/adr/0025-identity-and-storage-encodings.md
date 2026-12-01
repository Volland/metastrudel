---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Two encodings: a frozen identity encoding and a versioned storage encoding

Content ids hash a frozen identity encoding, kept apart from the versioned storage encoding.

## Context and Problem Statement

Content ids hash the bytes of values and ids.

The first design hashed the storage encoding's bytes, so any change to how a value is stored, such as wider decimals, would have changed every content id that contains one. Ids are permanent and referenced by other elements, so a format bump would have been a re-identification of the database.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="two-encodings" outcome="chosen">

The identity encoding `metastrudel/v1` fixes the bytes that are hashed: ids, values with their primitive tags and bounds, terms and key entries. It never changes; a different rule is `metastrudel/v2` with new domain tags. The storage encoding, with its own version byte, is the canonical form of a stored version and may change without touching any id. It is part of the store API: every store produces the canonical bytes, while its physical layout is its own choice.

</option>

<option id="one-encoding" outcome="rejected">

One encoding for both. Simpler today, but every storage change becomes an identity migration.

</option>

## Decision Outcome

Chosen option: "two-encodings".

Storage version `0x01` embeds values in their identity bytes, so M0 implements one value codec. Value bounds (64-bit integers, decimals within `rust_decimal`'s range, strings and bytes up to 1 MiB) belong to `metastrudel/v1`.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

Storage layout can evolve per store and per release. Golden content ids pinned in the test corpus catch any accidental change to identity.

</consequence>

<consequence kind="bad">

Widening a value bound is an identity change, not a storage change, and needs `metastrudel/v2` and a plan for existing ids.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

Amended by [ADR 0059](0059-on-disk-format-versioning.md), [ADR 0072](0072-base-version-on-disk.md) and [ADR 0086](0086-corruption-detection-and-recovery.md): durable stores keep the canonical bytes plus a CRC32C, and record format, index-set and base versions.

- motivated_by:: [[concept-model#Concept model#Values]] {weight: primary}
- motivated_by:: [[tg.md/adr/0012-content-addressed-ids]] {weight: secondary}
