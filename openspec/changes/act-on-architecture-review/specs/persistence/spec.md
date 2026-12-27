# persistence

## MODIFIED Requirements

### Requirement: Offline recovery
A durable store SHALL offer, on a database no process has open, `rebuild_indexes`, which rebuilds every derived index from the primary records, and `export_retained(out)`, which copies every retained version whose record verifies into a new database at `out`, with the same header fields, horizon and last commit time, and reports every record it skipped.
Verification: integration (doctored records), because the operations are about files.

#### Scenario: Export salvages intact versions
- **GIVEN** a closed database in which bob's record fails its checksum
- **WHEN** `export_retained` runs to a new path
- **THEN** it reports bob's record as skipped, and the new database holds every other retained version with the same horizon and last commit time

#### Scenario: Export of a compacted database verifies
- **GIVEN** a closed database that was compacted, so commits lie below its horizon
- **WHEN** `export_retained` runs to a new path and `verify` checks the result
- **THEN** it reports no problem, and the horizon is that of the source

## REMOVED Requirements

### Requirement: Corruption is detected
**Reason**: It made every commit and compaction fail while a corrupt record is retained, so each had to read the whole store (ADR 0092).
**Migration**: "Corruption stops what reads it" replaces it. Run `verify` to look for corruption.

## ADDED Requirements

### Requirement: Corruption stops what reads it
A durable store SHALL detect a corrupt version record on decode, by its CRC32C, by decoding and by re-hashing a content id ([[tg.md/adr/0086-corruption-detection-and-recovery]]). A view, commit or compaction that reads the record SHALL fail with a corrupt-version error; one that does not SHALL answer as if it were intact ([[tg.md/adr/0092-commits-read-what-they-judge]]). The store SHALL NOT be poisoned.
Verification: integration (records doctored on disk).

#### Scenario: Corrupt record blocks the commits that read it
- **GIVEN** a durable store in which alice's record fails its checksum
- **WHEN** bob is looked up, a commit asserts carol, a commit retracts alice, and a commit asserts a new type
- **THEN** the lookup returns bob, the first commit succeeds, the other two fail with a corrupt-version error naming alice's id, and the store is not poisoned

#### Scenario: Compaction reads what it removes
- **GIVEN** a durable store in which alice is live and carol was retracted at t2
- **WHEN** the store is compacted to t3
- **THEN** it succeeds if only alice's record is corrupt, and fails with a corrupt-version error naming carol if carol's is
