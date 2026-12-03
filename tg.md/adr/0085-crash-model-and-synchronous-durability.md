---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Durable stores assume a stated crash model and are durable when commit returns

A durable store states what it assumes of the disk and the operating system, is durable when `commit` returns, and creates a database atomically.

## Context and Problem Statement

The persistence requirements say a commit "SHALL survive … after the machine loses power", but nothing says what the store may assume about the device.

Open are: whether a flush reaches stable media, which of the writes issued since the last sync survive, whether a write can be torn, and whether a renamed file survives without a directory sync.

Without a crash model the requirement cannot be tested honestly. The fault layer's `drop_unsynced` drops every unsynced write, which is the kindest adversary, and a crash during create leaves a half-written file that every later open refuses.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="stated-model-synchronous" outcome="chosen">

The store assumes: the device honours flush and FUA, so data synced before a crash survives it; writes issued after the last sync may persist in any subset, and the last of them may be torn at sector granularity; a rename is durable once its directory is synced. A commit is durable when `commit` returns. Creating a database is atomic: the store writes a complete database under a temporary name in the same directory, syncs it, renames it to the path, and syncs the directory. A file at the path without a complete header is reported as `OpenError::IncompleteCreate { path }`, which the caller may remove; a leftover temporary file is never opened as a database. The conformance fault layer (`FaultPlan`) gains subset persistence (a seeded subset of unsynced writes survives) and a torn last write.

</option>

<option id="relaxed-durability" outcome="rejected">

Return from commit before the sync and sync in the background. Commit latency drops, but "Durability is declared" would gain a third answer, and a successful commit could vanish. It can come later as a separate store setting with its own declaration.

</option>

<option id="unstated-model" outcome="rejected">

Keep the requirements as they are and rely on redb and SQLite. The tests would only exercise the kindest crash, and a store that is wrong under a torn write would pass.

</option>

## Decision Outcome

Chosen option: "stated-model-synchronous". The crash model is the contract the crash-recovery and fault-injection tests enforce, and a device that breaks it (one that acknowledges a flush it has not done) is outside what a store can promise.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

The fault layer can play the adversary the model allows, so the tests check crash atomicity against torn and reordered writes, not only against a clean loss of everything unsynced.

</consequence>

<consequence kind="bad">

Every commit pays for a full sync (`F_FULLFSYNC` on macOS), and create pays for a directory sync. A deployment that wants faster, weaker commits has no setting for it in v1.

</consequence>

<consequence kind="risk">

Consumer disks and some virtual disks acknowledge flushes they have not done. On such a device a commit that returned can be lost, and no store test can detect it.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0058-store-reads-are-fallible]] {since: "2026-12-01", note: "states the crash model that poisoning after a failed sync assumes"}
- motivated_by:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", weight: secondary, note: "a commit that returned is the state every later view and commit builds on"}
- motivated_by:: [[tg.md/adr/0023-bitemporal-time-model]] {since: "2026-12-01", weight: primary, note: "a past as-of read is stable only if acknowledged commits survive"}
