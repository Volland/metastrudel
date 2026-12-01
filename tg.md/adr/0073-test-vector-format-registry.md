---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# One registry numbers the test-vector formats across changes

Test-vector format numbers come from one registry kept here. A change that grows the prelude or a shipped vocabulary regenerates the existing corpora.

## Context and Problem Statement

metastrudel-ref writes versioned JSON test vectors, and the harness refuses a format it does not know (store requirement "Lean reference and test vectors"). Several open changes add vector content.

M1 adds a checker name and typing entries, M3 history scans and named queries, M5 durable-store requests, M6 certified-checking requests, and M2 and M4 new request kinds.

Each change numbered its format on its own, so two changes claimed "format 2", and two changes MODIFY the same store requirement "Lean reference and test vectors" with texts that each drop the other's entries. Whichever lands second silently loses the first one's text.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="one-registry" outcome="chosen">

One registry, in this record, assigns each format number and lists what it adds:

- **Format 1**: M0, plus the request kinds added under it by M2 (`query-codec` requests, including `clauses` and `retract`) and M4 (`solve`). A new request kind bumps no format number.
- **Format 2**: M1 and M3. From M1, a checker name per request (default `none`) and `typed`, `affected` and `matches` entries. From M3, history scans and named queries.
- **Format 3**: M5 (durable-store requests), plus M6's requests (`obligations`, `judge`, `commit-tx`, `drain`, `cert`) and its `chk-vocabulary.json` and `cert-base` golden vectors.

Every change that grows the prelude or a shipped vocabulary regenerates the existing corpora. When two open changes MODIFY the same requirement, the second to land writes the union of both texts; a CI check flags two open changes that MODIFY the same requirement without a merge note.

</option>

<option id="per-change-numbering" outcome="rejected">

Each change picks its next format number when it is written. It needs no shared file, but changes written in parallel pick the same number for different content, and a harness that reads "format 2" cannot tell which change wrote it.

</option>

## Decision Outcome

Chosen option: "one-registry". The milestone order (M0, M1, M2, M3, M5, M4, M6) fixes which change lands with which format, and the registry keeps the numbers stable whatever order the changes are written in.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A vector file's format number says exactly which entries it may hold, and the store requirement "Lean reference and test vectors" has one text per milestone instead of competing replacements.

</consequence>

<consequence kind="bad">

Each change that adds vector content must edit this registry, and each change that grows the base must regenerate every corpus already landed, which makes its diff large.

</consequence>

<consequence kind="risk">

The union rule depends on the CI check: until it exists, a second MODIFIED text can still drop the first one's entries unnoticed.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- motivated_by:: [[tg.md/adr/0027-proof-first-and-source-precedence]] {since: "2026-12-01", weight: primary, note: "differential vectors are the main verification level"}
- motivated_by:: [[tg.md/adr/0072-base-version-on-disk]] {since: "2026-12-01", weight: secondary, note: "a grown base changes every fresh-store scan"}
