# Spec Delta

## ADDED Requirements

### Requirement: Streaming scans
A read view SHALL answer a scan pattern as a lazy sequence that reads versions only as the caller takes results, with the results of the pattern scan ([[openspec:store#Pattern scans]]). When no version matching the pattern is retracted, taking the first k results of a pattern with an indexed constraint SHALL read at most 2k + 64 versions.
Verification: differential (a drained sequence equals the Lean `scan` as a set); integration (versions touched).

#### Scenario: First results of a large scan
- **GIVEN** 100,000 Persons, none retracted
- **WHEN** a scan for declared type Person is opened and its first 10 results are taken
- **THEN** the store has read at most 84 versions

#### Scenario: A drained stream equals the scan
- **WHEN** a streaming scan of any pattern is read to its end
- **THEN** its results, as a set, equal the pattern scan's

### Requirement: History scans
A history scan takes a half-open transaction-time range and a pattern over shape, home, exact declared type, subject and object. For each matching version, a store SHALL return an assert event if its transaction start is in the range and a retract event if its end is, ordered by time, then retract before assert, then id. See [[tg.md/adr/0049-history-scans-on-a-transaction-time-index]].
Verification: proof (`mem_history_iff`); differential (equal event lists, order included).

#### Scenario: Assert and retract in range
- **GIVEN** alice asserted at tx t1 and retracted at tx t3, and bob asserted at tx t2
- **WHEN** a history scan asks for Atoms in the range [t1, t3 + 1µs)
- **THEN** it returns, in order, assert alice at t1, assert bob at t2, retract alice at t3

#### Scenario: Valid-time correction in one commit
- **GIVEN** one commit at t that retracts alice and asserts alice again with a new valid interval
- **WHEN** a history scan asks for the range [t, t + 1µs)
- **THEN** it returns retract alice at t, then assert alice at t, each with its own version

### Requirement: History scan limits
A history scan whose range ends after the last commit's transaction time plus one microsecond SHALL fail with the future-view error. A history pattern with a member-of constraint or a subtype closure SHALL fail with an `unsupported-pattern` error.
Verification: integration.

#### Scenario: Range past the last commit
- **WHEN** a history scan asks for a range that ends two microseconds after the last commit
- **THEN** it fails with the future-view error

#### Scenario: Member-scoped history is refused
- **WHEN** a history scan's pattern has a member-of constraint
- **THEN** it fails with an `unsupported-pattern` error

### Requirement: Transaction-time index
A store SHALL answer a history scan from an index keyed by transaction time. The number of versions the store reads for a history scan SHALL be at most twice the number of events, matching the pattern or not, in its range, plus 64.
Verification: integration (the versions-touched counter on a 100,000-Element graph with 1,000 commits; a performance requirement, so not a proof).

#### Scenario: Recent changes in a long history
- **GIVEN** 1,000 commits of 100 asserts each, and 10 retracts in the last commit
- **WHEN** a history scan asks for the range of the last commit
- **THEN** it returns 110 events and the store reads at most 284 versions

### Requirement: Planner statistics
Every read view SHALL implement `Stats`: `versions()`, the versions stored; `estimate(pattern)`, a count of versions; and `distinct(key)`, at least 1, the distinct values of one index key (id, subject, object, home, declared type, member Context) among stored versions. They SHALL read no version, except the `sub_of` Links of a subtype closure. See [[tg.md/adr/0048-statistics-are-advisory]].
Verification: integration (versions touched; a performance requirement).

#### Scenario: Estimates read nothing
- **WHEN** 1,000 estimates of patterns without subtype closure are asked of a view of a 100,000-Element store
- **THEN** the versions-touched counter is unchanged

### Requirement: Estimates bound scans
An estimate SHALL be at least the number of results of a scan of its pattern in any view of the store. For a pattern with exactly one constraint among id, subject, object, home, exact declared type and member-of, it SHALL be at most twice the number of versions, visible or not, that match the pattern, plus 64.
Verification: integration (a conformance test compares estimates with scans of random patterns as of every commit).

#### Scenario: Estimate bounds the scan
- **WHEN** a pattern is estimated and then scanned in views as of every commit
- **THEN** no scan returns more results than the estimate

#### Scenario: Single-key estimate is tight
- **GIVEN** 100,000 Elements, of which 10 are Links whose object is alice
- **WHEN** the pattern "Links whose object is alice" is estimated
- **THEN** the estimate is between 10 and 84

### Requirement: Format 2 vectors
A format 2 vector SHALL be a format 1 vector that may also carry, after each commit, named history scans with their expected event lists and named queries (a query, an as-of time, optional arguments) with their expected answer sets or errors. Query entries are replayed through the query engine by the query conformance suite ([[openspec:query#Query conformance across stores]]).
Verification: differential.

#### Scenario: History entry replay
- **WHEN** a store replays a format 2 vector with a named history scan
- **THEN** the store's event list equals the vector's, order included

## MODIFIED Requirements

### Requirement: Logical indexes
A store SHALL answer lookups by id, by subject, by object, by home, by declared type and by member Context from an index. For such a lookup the number of versions the store reads SHALL be at most twice the number of versions, visible or not, that match the pattern, plus 64. Index layout is the store's choice.
Verification: integration (a conformance test reads the versions-touched counter from the store's `Counters` on a 100,000-Element graph, with and without retracted versions).

#### Scenario: Reverse adjacency
- **GIVEN** 100,000 Elements, of which 10 are Links whose object is alice
- **WHEN** a scan asks for Links whose object is alice
- **THEN** the store reads at most 84 versions

#### Scenario: History counts toward the bound
- **GIVEN** a name Link on alice that was retracted and re-asserted 1,000 times
- **WHEN** a scan asks for alice's name Links as of now
- **THEN** it returns one Link and the store reads at most 2,066 versions

### Requirement: Lean reference and test vectors
metastrudel-ref SHALL produce versioned JSON test vectors. Each vector is a sequence of commits replayed from a fresh store, each with its transaction time, and the expected outcome of each commit: the commit result and named scan results, or the violation set. Every store SHALL reproduce every vector exactly. Storage bytes in a vector are part of the store API; physical layout is the store's choice. The harness SHALL read formats 1 and 2.
Verification: differential.

#### Scenario: Vector replay
- **WHEN** a store replays a vector's commits from a fresh store with the vector's transaction times
- **THEN** every commit result, scan result, history event list and violation set equals the vector's

#### Scenario: Format version mismatch
- **WHEN** the test harness reads a vector file with an unknown format version
- **THEN** the harness exits with a failure that names the file and the version, and does not skip the file

#### Scenario: Format 1 vectors still replay
- **WHEN** the harness reads the existing format 1 corpus
- **THEN** every vector replays as before, with no query or history entries
