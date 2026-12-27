# Proposal

## Why

An external architecture review (2026-12-27) listed costs that grow with the store instead of with the work asked for. Checking each against the code confirmed most of them, and found one wrong answer the review did not name: when one commit made a Membership subtype and a Link of it, all three stores could leave the Link out of the member index, so a member-of scan missed the Member.

## What Changes

- The member index gets the row of such a Link. The index-set version becomes 2, so a database of set 1 rebuilds its indexes when it is next opened, and an older binary then refuses it (ADR 0059).
- A database's identity is random. It was a per-process counter, so the first database of every process had identity 1.
- The kernel finds the versions and Links of an Element through indexes. A commit no longer costs the square of its size.
- A member-of filter reads the candidate's own membership rows, and choosing an index counts no further than the smallest one needs.
- The Datalog engine and the query executor join a Call through an index on its bound arguments.
- A Certificate request carries the obligation's Frame instead of the whole store.

## Capabilities

### Modified Capabilities
- `store`: member-of scans over a subtype made in the same commit; the read bound of a member-of filter.
- `persistence`: random store identity; index set 2.

## Impact

`metastrudel-core` (kernel), the three stores, `metastrudel-reason-datalog`, `metastrudel-query`, `metastrudel-tx`. No change to the Lean reference, to ids, to version records or to any verdict of the kernel.

Not in this change: a commit and a compaction still read every retained version. ADR 0086 and "Corruption is detected" promise that both fail while any retained record is corrupt, and that promise rests on the full read.
