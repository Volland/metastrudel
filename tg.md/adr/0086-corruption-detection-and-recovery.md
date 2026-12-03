---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Version records carry a checksum, and corruption has an offline recovery path

Each version record carries a CRC32C that decode checks. `Corrupt` does not poison the store, but commits fail with it until repaired; `verify`, `rebuild_indexes` and `export_retained` recover.

## Context and Problem Statement

The only corruption check in [ADR 0058](0058-store-reads-are-fallible.md) is that stored bytes decode, so a bit flip that still decodes is returned as truth, and an index that disagrees with its primary record is never noticed.

ADR 0058 cites page checksums that neither redb nor SQLite keeps by default.

`snapshot()` decodes every retained version on every commit, so one bad record makes every commit fail. Whether `Corrupt` poisons the store was not stated, and an operator had no way to verify a database, repair its indexes or salvage what is still good.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="record-crc-offline-recovery" outcome="chosen">

Each primary record holds the canonical storage bytes followed by a CRC32C over them. Decode checks the CRC, then decodes, then re-hashes the content id of any version whose id is a content id; a failure of any of the three is `StoreError::Corrupt { id, tx_start }`. `Corrupt` does not poison the store: views that do not touch the record keep answering, but every commit fails with `Corrupt` while the record is retained, because the kernel reads every retained version. Three offline operations take the database lock: `verify(path, hash)` checks the header, every record's CRC, decode and content id, that every index entry names a primary record and every primary record has its index entries, and that the retained versions are well-formed; `rebuild_indexes(path, hash)` drops and rebuilds every derived index from the primary records; `export_retained(path, hash, out)` copies every retained version whose record verifies into a new database at `out`, with the same header fields, horizon and last commit time, and reports every record it skipped.

</option>

<option id="poison-on-corrupt" outcome="rejected">

Treat `Corrupt` like a write fault and poison the store. Corruption found by a read says nothing about the writes in flight, and poisoning would stop writes that cannot be accepted anyway (they fail with `Corrupt`) while giving the operator no repair path.

</option>

<option id="library-page-checksums" outcome="rejected">

Rely on storage-library checksums. redb checksums only part of its structures, and SQLite keeps none unless built with the checksum VFS, so the two stores would detect different faults and vector replay could not test it.

</option>

## Decision Outcome

Chosen option: "record-crc-offline-recovery". Detection is per record and identical in both stores; recovery is explicit and offline, never a side effect of open or commit.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A flipped bit in a record or a stale index entry is reported instead of being returned as data, and an operator can check a database, repair its indexes, or salvage every intact version.

</consequence>

<consequence kind="bad">

Every record is four bytes longer and every decode computes a CRC; content-id versions are also re-hashed on every decode. A database with one corrupt retained record accepts no commit until an operator repairs it.

</consequence>

<consequence kind="risk">

`export_retained` can produce a database that is not well-formed, when a skipped record is the endpoint of a retained Link. `verify` on the exported database reports it, and the operator decides whether to use it.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0025-identity-and-storage-encodings]] {since: "2026-12-01", note: "a CRC32C follows the canonical bytes"}
- amends:: [[tg.md/adr/0058-store-reads-are-fallible]] {since: "2026-12-01", note: "Corrupt covers checksum and content-id failures and does not poison the store"}
- amends:: [[tg.md/adr/0059-on-disk-format-versioning]] {since: "2026-12-01", note: "a primary record is the canonical bytes followed by their CRC32C"}
- motivated_by:: [[tg.md/adr/0025-identity-and-storage-encodings]] {since: "2026-12-01", weight: primary, note: "content ids can be re-hashed from the canonical bytes"}
