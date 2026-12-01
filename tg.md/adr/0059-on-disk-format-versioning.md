---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# Durable stores keep canonical version bytes under a versioned format, and rebuild derived indexes

A database stores each version as its canonical storage bytes, records a format version that open checks and never changes silently, and treats every index as derived data that it may rebuild.

## Context and Problem Statement

[ADR 0025](0025-identity-and-storage-encodings.md) makes the storage encoding part of the store API and leaves physical layout to each store.

A durable store also has to survive its own upgrades: a newer binary may add a logical index (the transaction-time index is planned for M3), a store may change its table layout, and an older binary may meet a database written by a newer one. Each of these must end in a correct database or a clear refusal, never in a database one binary half understands.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="canonical-versions-versioned-format" outcome="chosen">

Each database has a header with a magic value, the store kind (`redb` or `sqlite`), a format version (1 in M5), the storage encoding version (`0x01`), the identity encoding (`metastrudel/v1`), the name of the content hash it was created with, and an index-set version. The primary table maps (id, transaction start) to the canonical storage bytes of that version. Every other table is a derived index. Open refuses, without writing anything, a database whose magic, store kind, format version, encodings or hash it does not support. When only the index-set version differs, open rebuilds every derived index from the primary table before it returns. Moving to a new format version is an explicit upgrade operation and never a side effect of open.

</option>

<option id="store-native-layout" outcome="rejected">

Store each field in its own column and build the canonical bytes on read. SQL queries over the file would be easier, but the canonical bytes would then be a second encoding to keep in step with the codec, and vector replay would no longer check what is on disk.

</option>

<option id="upgrade-on-open" outcome="rejected">

Upgrade older formats in place when a newer binary opens them. A database opened once by a newer binary could no longer be opened by the older one, with no step at which an operator chose that.

</option>

## Decision Outcome

Chosen option: "canonical-versions-versioned-format". The format version covers the header and the primary table; indexes can change without a format bump.

**Amendment (2026-12-01).** Four refinements, from the round-3 review:

- *Index set.* Only an *older* index-set version is rebuilt on open. A *newer* one (a newer binary added an index this binary does not know) is refused as incompatible, because rebuilding would silently drop that index: a downgrade on open.
- *Upgrades.* There is no format upgrade in v1. The only explicit upgrade is `upgrade_base` of [ADR 0072](0072-base-version-on-disk.md), which changes the base version that the header now also records.
- *Records.* A primary record is the canonical storage bytes followed by their CRC32C ([ADR 0086](0086-corruption-detection-and-recovery.md)).
- *Refusing without writing.* Open identifies the store kind from the file signature before it hands the file to a storage library, and the SQLite store reads the header through a read-only connection, so a refused database's files (main, `-wal`, `-shm`) are left byte for byte unchanged.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A new logical index added by a later change is an index-set version bump, which every existing database absorbs by a rebuild on its next open. An older binary refuses the database afterwards instead of dropping the index.

</consequence>

<consequence kind="bad">

Retracting rewrites the stored bytes of the closed version, because the storage encoding includes the transaction end. Each version is decoded on every read.

</consequence>

<consequence kind="risk">

Rebuilding indexes on a large database makes that one open slow. Open reports that a rebuild happened, and the rebuild is the only open path whose cost grows with the database.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0025-identity-and-storage-encodings]] {since: "2026-12-01", note: "durable stores keep the canonical bytes; format and index versions"}
- motivated_by:: [[tg.md/adr/0025-identity-and-storage-encodings]] {weight: primary}
