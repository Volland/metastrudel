---
type: [Decision, ADR]
status: accepted
date: 2026-12-27
decision-makers: [Volodymyr Pavlyshyn]
---
# A commit reads what it judges, and fails only on corruption it reads

A commit that leaves the schema alone reads the versions its delta reaches, not the whole store. A corrupt record stops the commits and compactions that read it, and `verify` finds the rest.

## Context and Problem Statement

[ADR 0086](0086-corruption-detection-and-recovery.md) let no commit pass while a corrupt record remains, because the kernel read every retained version. So a commit cost time in proportion to the store: 89 ms in memory, 140 ms on redb and 104 ms on SQLite for one Atom at 100,000 Elements.

The kernel's rules need far less. They reach an Element from the delta by its id, type, home, subject or object.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="read-what-is-judged" outcome="chosen">

Fetch the schema and what the delta reaches through the store's indexes, and judge the delta on those versions with the same code as before. A delta that asserts or retracts a schema Element, or retracts a Context, is judged on the whole store, as is every delta under a Checker that does not say it needs less.

</option>

<option id="read-everything" outcome="rejected">

Keep ADR 0086 as it was. Every commit then doubles as an integrity check, at a price that grows for as long as the store does.

</option>

<option id="incremental-rules" outcome="rejected">

Write each kernel rule a second time, over indexes. It would be faster still, but the Lean differential would then compare a second kernel.

</option>

## Decision Outcome

Chosen option: "read-what-is-judged". Outcomes are the same on every store without a corrupt record; tests commit the same generated histories with and without the indexes and compare them.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The cost of a data commit follows the schema, the delta and the closed Contexts it touches. Compaction reads the versions it removes and no others.

</consequence>

<consequence kind="bad">

A corrupt record can stay unnoticed while commits succeed around it. An operator who relied on commits to notice it has to run `verify`.

</consequence>

<consequence kind="risk">

An index entry that is missing, which only `verify` notices, can hide a version from a commit. Before, commits did not read the indexes.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0086-corruption-detection-and-recovery]] {since: "2026-12-27", note: "a commit or compaction fails on a corrupt record only if it reads the record"}
- motivated_by:: [[tg.md/adr/0056-kernel-judges-retained-history]] {since: "2026-12-27", weight: secondary, note: "what is fetched are retained versions, closed ones included"}
