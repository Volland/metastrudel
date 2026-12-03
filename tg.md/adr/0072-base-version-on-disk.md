---
type: [Decision, ADR]
status: accepted
date: 2026-12-01
decision-makers: [Volodymyr Pavlyshyn]
---
# A database records the base version it was seeded with

The format header records a base version, a hash of the prelude and shipped-vocabulary tables. Open refuses a different base unless the caller runs the explicit `upgrade_base`.

## Context and Problem Statement

A new store holds the prelude, and every change that ships a vocabulary (`q:` from M2, `chk:` from M6) adds reserved Elements to that base. An in-memory store is seeded afresh by every binary, so it always holds the base of the code that runs it.

A database is seeded once, when it is created ([ADR 0059](0059-on-disk-format-versioning.md)). A database created by M5-era code and opened by M6 code lacks id 34 (`external`) and the `chk:` vocabulary, so `external` Links and Ledger commits fail, and the "fresh store" invariants the later code relies on do not hold. The header records the format, the encodings, the hash and the index set, but nothing that says which base the database holds.

## Considered Options

The options weighed, each with the reason it won or lost.

<option id="base-version-refuse-or-upgrade" outcome="chosen">

The header records a **base version**: the identity hash of the canonical encoding of the prelude table followed by each shipped-vocabulary table, in a fixed order. Reserved and shipped ids are append-only and never reused, so a newer base extends an older one. Open compares the header's base version with the binary's and refuses a mismatch with `OpenError::IncompatibleBase { found, supported }`, writing nothing. The caller may instead run the explicit operation `upgrade_base(path, clock, hash)`: when the database's base is one of the binary's earlier bases, it commits the missing reserved Elements in one ordinary commit and then writes the new base version, in the same storage transaction. A base the binary does not know (a newer binary created the database) cannot be upgraded. A new database holds the prelude and every shipped vocabulary of the binary that creates it.

</option>

<option id="seed-on-open" outcome="rejected">

Seed the missing reserved Elements silently whenever open finds them absent. It needs no operator step, but it is the "upgrade on open" that [ADR 0059](0059-on-disk-format-versioning.md) rejects: a database opened once by a newer binary changes, with no step at which an operator chose that, and an older binary then meets Elements it does not reserve.

</option>

<option id="no-base-record" outcome="rejected">

Record nothing and let each later change check for the Elements it needs. Every change would carry its own detection, the failure would surface as a kernel violation far from the cause (`unknown-id` on an `external` Link), and nothing would stop an id from being reused with another meaning.

</option>

## Decision Outcome

Chosen option: "base-version-refuse-or-upgrade". The base version is part of the header that open checks field by field; `upgrade_base` is the only explicit upgrade in v1, and the format version itself has none.

The encoding hashed is framed per table, in the order `prelude`, `q` (and `chk` once M6 ships it): the table name as a `u32`-length-prefixed byte string, the table's element count as a `u32`, then each element's storage bytes, `u32`-length-prefixed; every `u32` is big endian (`metastrudel-core::vocab::base_tables` and `base_version`). The `q` table is the one `testvectors/v1/q-vocab.json` holds, from which `metastrudel-core/build.rs` generates it.

### Consequences

What becomes easier, harder or riskier because of this decision.

<consequence kind="good">

A database never silently lacks a reserved Element that the code opening it relies on, and the "fresh store" invariants hold for every database a binary opens without error.

</consequence>

<consequence kind="bad">

Every change that grows the prelude or a shipped vocabulary makes existing databases refuse to open until an operator runs `upgrade_base`, and the binary must keep the list of its earlier base versions to recognise what it can upgrade.

</consequence>

<consequence kind="risk">

The seeded Elements carry the transaction time of the upgrade commit, not the minimum timestamp, so a view below that commit does not show them. Views below the upgrade see the base the database had then, which is the truth about that past.

</consequence>

## More Information

Related records, and the concepts and constraints this decision rests on.

- amends:: [[tg.md/adr/0025-identity-and-storage-encodings]] {since: "2026-12-01", note: "the header records the base version"}
- amends:: [[tg.md/adr/0023-bitemporal-time-model]] {since: "2026-12-01", note: "a base-upgrade commit is invisible to views below it"}
- amends:: [[tg.md/adr/0059-on-disk-format-versioning]] {since: "2026-12-01", note: "the header also records the base version; upgrade_base is the only explicit upgrade in v1"}
- motivated_by:: [[tg.md/adr/0025-identity-and-storage-encodings]] {since: "2026-12-01", weight: primary, note: "reserved ids are part of the identity space and are never reused"}
- motivated_by:: [[tg.md/adr/0020-identifier-space]] {since: "2026-12-01", weight: secondary}
