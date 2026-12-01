---
type: [Decision, ADR]
status: proposed
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Store reads are fallible, and a storage fault stops writes until reopen

Every read through a view or a write transaction returns a result that can carry a storage fault, and a fault during a commit or a compaction refuses every later write until the store is reopened.

## Context and Problem Statement

M0's `ReadView::get` and `ReadView::scan` cannot fail, because the in-memory store cannot fail.

A durable store reads from disk, where a read can fail (a media error, a file truncated by another program, a page that fails its checksum). The query engine (M3) and the reasoners (M4) are written against `ReadView`, so the read signature has to be settled before they are.

A write can also fail after the store has sent some bytes to disk, and an operating system may report a failed sync once and then drop the error, so retrying a sync does not prove anything reached disk.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="fallible-reads-poison-writes" outcome="chosen">

`get`, `scan` and the kernel's input read (`snapshot`) return `Result<_, StoreError>`. A storage fault is a `StoreError::Storage` naming the operation and the cause; a version whose stored bytes do not decode is `StoreError::Corrupt` naming the id and the transaction start. The in-memory store never returns either. A fault during a commit or a compaction makes that call fail and puts the store in a poisoned state, in which every later `write`, `compact` and commit fails with `StoreError::Poisoned` until the store is closed and opened again; views keep working.

</option>

<option id="panic-on-fault" outcome="rejected">

Keep reads infallible and panic on a storage fault. Every caller up to the engine would have to catch panics to keep a server alive, and a panic inside lean-elpi's host callbacks crosses the FFI boundary.

</option>

<option id="retry-after-sync-failure" outcome="rejected">

Let the store retry a failed sync and continue. After a failed sync the operating system may already have dropped the dirty pages, so a later successful sync does not mean the commit is on disk.

</option>

## Decision Outcome

Chosen option: "fallible-reads-poison-writes". The read signature changes once, in this change, for every store and every caller.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A storage fault reaches the caller as a value it can report, and a commit whose outcome on disk is unknown is never followed by a commit that builds on it.

</consequence>

<consequence kind="bad">

Every caller of `ReadView` handles a `Result`, even over the in-memory store, where it is always `Ok`. The kernel, the conformance suite, and the query engine (if written before this change lands) are updated to propagate it.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0026-store-isolation]] {since: "2026-12-01", note: "reads may fail; faults poison writes"}
- motivated_by:: [[constraints#Constraints#lean-elpi trust boundary]] {weight: secondary}
