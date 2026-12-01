# Spec Delta

## ADDED Requirements

### Requirement: Streaming scans
A read view SHALL answer a scan pattern as a lazy sequence that reads versions only as the caller takes results, each a result of the pattern scan ([[openspec:store#Pattern scans]]) or a store error ([[openspec:store#Reads are fallible]]). For a pattern with exactly one indexed constraint whose matching versions are all visible in the view, taking the first k results SHALL read at most 2k + 64 versions.
Verification: differential (drained equals the Lean `scan` as a set); integration.

#### Scenario: First results of a large scan
- **GIVEN** 100,000 Persons, none retracted
- **WHEN** a scan for declared type Person is opened and its first 10 results are taken
- **THEN** the store has read at most 84 versions

#### Scenario: A drained stream equals the scan
- **WHEN** a streaming scan of any pattern is read to its end
- **THEN** its results, as a set, equal the pattern scan's

### Requirement: Drained scans are bounded
Reading a streaming scan to its end SHALL read at most 2m + 64 versions, where m is the number of versions, visible or not, that match the pattern's most selective single indexed constraint. A version is not visible when it is retracted at the view's transaction time or its valid interval does not hold the view's valid time.
Verification: integration (versions touched).

#### Scenario: Two constraints, neither selective alone
- **GIVEN** 100,000 Persons, of which 100 are homed in team7, and 1,000 Elements homed in team7 in all
- **WHEN** a scan for declared type Person and home team7 is read to its end
- **THEN** it returns the 100 Persons and the store has read at most 2,064 versions

#### Scenario: Versions outside the valid time are not visible
- **GIVEN** 1,000 Persons valid only from March, and 10 Persons valid from January
- **WHEN** a bitemporal view with valid time February scans for declared type Person and the scan is read to its end
- **THEN** it returns the 10 Persons valid from January, and the store has read at most 2,084 versions

### Requirement: Reads are fallible
A lookup SHALL return a version, nothing, or a store error. A streaming or history scan SHALL yield results, then at most one store error, and then end; a scan that ends in an error is not complete, and its results before the error are results of the pattern. The in-memory store SHALL never return a store error. See [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]].
Verification: integration (a fault-injecting wrapper view).

#### Scenario: Error ends a stream
- **GIVEN** a wrapper view whose scan stream fails after 20 results
- **WHEN** the scan is read
- **THEN** it yields 20 Elements of the pattern, then one store error, and then nothing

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

### Requirement: History scans are streamed
A history scan SHALL take a limit, by default 10,000 events, and an optional resume cursor; it SHALL yield at most the limit's number of events after the cursor and end with a cursor naming the last event it yielded. Scans resumed from each returned cursor SHALL yield, in order, exactly the events of one unlimited scan. See [[tg.md/adr/0049-history-scans-on-a-transaction-time-index]].
Verification: proof (`history_resume`); differential.

#### Scenario: Resuming a limited history scan
- **GIVEN** the range of the last commit of the Transaction-time index scenario, with 110 events
- **WHEN** a history scan with limit 50 is read, then resumed from each cursor it returns until a scan yields no event
- **THEN** the scans yield 50, 50 and 10 events, and their concatenation equals the unlimited scan, order included

### Requirement: History scan limits
A history scan whose range ends after the last commit's transaction time plus one microsecond SHALL fail with the future-view error. A history pattern with a member-of constraint or a subtype closure SHALL fail with an `unsupported-pattern` error.
Verification: integration.

#### Scenario: Range past the last commit
- **WHEN** a history scan asks for a range that ends two microseconds after the last commit
- **THEN** it fails with the future-view error

#### Scenario: Member-scoped history is refused
- **WHEN** a history scan's pattern has a member-of constraint
- **THEN** it fails with an `unsupported-pattern` error

### Requirement: History scans below the horizon
A history scan whose range starts before the store's compaction horizon ([[tg.md/adr/0055-compaction-horizon]]) SHALL fail with the compacted-view error naming the start and the horizon. A store that has never compacted has the minimum timestamp as its horizon.
Verification: integration (on every store with compaction).

#### Scenario: Range below the horizon
- **GIVEN** a store compacted to t3
- **WHEN** a history scan asks for the range [t2, t5)
- **THEN** it fails with the compacted-view error naming t2 and t3

### Requirement: History scans hold their range
While a history scan, or a cursor it returned, is held, the store SHALL hold the scan's current start (the range start or the cursor's time) in the registry of open views that clamps compaction, so that compaction never sets the horizon past it; dropping them SHALL release it. The durable stores and compaction of M5 implement the registry.
Verification: proof (`history_compact`, beside M5's `compact`); integration.

#### Scenario: Held history scan clamps compaction
- **GIVEN** a history scan over [t2, t5) that has yielded some events and is still held, and a last commit at t5
- **WHEN** the store is asked to compact to t4
- **THEN** the horizon reached is at most t2, and the scan's remaining events are those of the unlimited scan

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

### Requirement: Closure estimates are bounded
The estimate of a pattern with a subtype closure on type T SHALL read at most 2c + 64 versions, where c is the number of `sub_of` versions, visible or not, whose object is in the closure of T. See [[tg.md/adr/0048-statistics-are-advisory]].
Verification: integration (versions touched; a performance requirement).

#### Scenario: Closure estimate reads only the closure
- **GIVEN** a 100,000-Element store in which Person has 3 subtypes, each declared by one `sub_of` Link
- **WHEN** the pattern "declared type Person with subtype closure" is estimated
- **THEN** the versions-touched counter grows by at most 70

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
A format 2 vector ([[tg.md/adr/0073-test-vector-format-registry]]) SHALL be a format 1 vector that may also carry M1's checker name and typing entries and, after each commit, named history scans with their expected event lists and named queries (a query, an as-of time, optional arguments) with their expected answer sets or errors. Query entries are replayed through the query engine by the query conformance suite ([[openspec:query#Query conformance across stores]]).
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
metastrudel-ref SHALL produce versioned JSON test vectors ([[tg.md/adr/0073-test-vector-format-registry]]): commits replayed from a fresh store, each with its time and checker (`none` by default), and the expected commit result, scans and history events, or violation set. Every store SHALL reproduce every vector whose checker is `none`; checker-named vectors are left to their checker. Storage bytes are part of the store API. The harness SHALL read formats 1 and 2.
Verification: differential.

#### Scenario: Vector replay
- **WHEN** a store replays a vector's commits from a fresh store with the vector's transaction times
- **THEN** every commit result, scan result, history event list and violation set equals the vector's

#### Scenario: Format version mismatch
- **WHEN** the test harness reads a vector file with an unknown format version
- **THEN** the harness exits with a failure that names the file and the version, and does not skip the file

#### Scenario: Checker-named vectors are left to their checker
- **WHEN** the store conformance suite meets a vector whose checker is `fast`
- **THEN** it does not replay it, and the FastChecker's tests replay it

#### Scenario: Format 1 vectors still replay
- **WHEN** the harness reads the existing format 1 corpus
- **THEN** every vector replays with the checker `none`, with no query or history entries
