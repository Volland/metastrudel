# persistence

## MODIFIED Requirements

### Requirement: On-disk format header
A database SHALL record, in a header written at create: a magic value, the store kind (`redb` or `sqlite`), the format version (1), the storage encoding (`0x01`), the identity encoding (`metastrudel/v1`), the content hash's name, the store identity, the index-set version and the base version ([[tg.md/adr/0072-base-version-on-disk]]). No operation SHALL change the format version in v1.
Verification: integration (the header read back after create, commits, compaction and reopen).

#### Scenario: Header is written on create
- **WHEN** a redb store is created with the BLAKE3 hash
- **THEN** its header reads store kind `redb`, format version 1, storage encoding `0x01`, identity encoding `metastrudel/v1`, hash `blake3`, index set 2 and the binary's base version

### Requirement: Incompatible databases are refused
Opening SHALL fail when the header's magic or store kind is not the store's, when its format version, storage encoding or identity encoding is not supported, when its index-set version is newer than the store's, or when its hash name differs from the hash given. The error SHALL name the path, the field, the value found and the values supported.
Verification: integration (doctored headers, one per field). No proof: the requirement is about files.

#### Scenario: Newer format is refused
- **GIVEN** a database whose header says format version 2
- **WHEN** a store that supports only format version 1 opens it
- **THEN** opening fails with an error naming the path, format version 2 and supported version 1, and the file is unchanged

#### Scenario: Other store kind is refused
- **WHEN** the SQLite store opens a database created by the redb store, and the redb store opens a database created by the SQLite store
- **THEN** each opening fails with an error naming the store kind found, and the database files are unchanged

#### Scenario: Newer index set is refused
- **GIVEN** a database whose header says index-set version 3
- **WHEN** a store whose index-set version is 2 opens it
- **THEN** opening fails with an error naming index-set versions 3 and 2, and no index is dropped

#### Scenario: Different hash is refused
- **GIVEN** a database created with the BLAKE3 hash
- **WHEN** it is opened with the test hash `weak8`
- **THEN** opening fails with an error naming hashes `blake3` and `weak8`

## ADDED Requirements

### Requirement: Store identities are drawn at random
A durable store SHALL draw its store identity at random when the database is created, so that databases created by different processes differ, and no database shares an identity with an in-memory store ([[tg.md/adr/0080-checker-lifetime-per-store]]).
Verification: integration.

#### Scenario: Identity is not a process counter
- **WHEN** a database is the first one its process creates
- **THEN** its store identity is at least 2^62, which no in-memory store's is
