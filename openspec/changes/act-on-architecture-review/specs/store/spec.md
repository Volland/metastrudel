# store

## ADDED Requirements

### Requirement: Commits read what their delta reaches
On a store with indexes, a commit that neither asserts nor retracts a schema Element and retracts no Context SHALL read only the schema, what its delta reaches and what its Checker asks for. Its outcome SHALL be the one it has on the whole store. A Checker that does not say what it needs SHALL be given the whole store ([[tg.md/adr/0092-commits-read-what-they-judge]]).
Verification: property (generated histories, with and without the indexes); integration.

#### Scenario: Same outcome as on the whole store
- **WHEN** the same commits are made on two stores, one of which hides its indexes
- **THEN** each commit has the same result or the same violations on both, and both hold the same versions

#### Scenario: Commit cost does not follow the store
- **GIVEN** a closed Context, and another Context that grows from 100 to 20,000 Elements
- **WHEN** an Atom is asserted in the closed Context before and after
- **THEN** neither commit reads the whole store, and both read about the same number of versions
