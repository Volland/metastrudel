# store Specification

## Purpose

Defines the storage contract every Metastrudel store implements: bitemporal reads, scans over the logical indexes, atomic and isolated writes that uphold the kernel invariants, and the conformance and differential tests that show a store agrees with the Lean reference (`metastrudel-ref`).

## Requirements

### Requirement: Transaction time
A store SHALL assign one transaction time to each non-empty commit, equal to the greater of its clock's reading and the previous transaction time plus one microsecond. The clock SHALL be supplied to the store when it is opened. The previous transaction time is the last commit's, kept as store state across compaction and reopen.
Verification: integration (a clock that steps back); differential (scripted clock); proof (`compact_lastTx`).

#### Scenario: Clock steps back
- **GIVEN** a commit at transaction time t
- **WHEN** the clock reads less than t at the next commit
- **THEN** that commit's transaction time is t plus one microsecond

#### Scenario: Clock steps back after reopen
- **GIVEN** a durable store whose last commit was at t, closed and opened again with a clock that reads less than t
- **WHEN** a commit is made
- **THEN** its transaction time is t plus one microsecond

### Requirement: Asserted elements carry no transaction interval
Clients SHALL NOT set transaction intervals. An asserted Element SHALL carry an id, a home, a declared type, an optional subject and object, and an optional valid interval, which defaults to the open interval from the commit's transaction time (content-addressed Elements: see [[kernel-invariants#^key-hash]]).
Verification: differential; the input type has no transaction interval, which the compiler enforces.

#### Scenario: Default valid interval
- **WHEN** an Atom is asserted without a valid interval and commits at t
- **THEN** its valid interval starts at t and is open

### Requirement: Read views as of a time
A store SHALL open read views of three kinds. A view as of transaction time t SHALL show exactly the versions whose transaction interval contains t, whatever their valid interval. A bitemporal view SHALL show those versions whose valid interval also contains the given valid time. The third kind is the view as of now.
Verification: differential (Rust views against the Lean as-of model in metastrudel-ref).

#### Scenario: As-of transaction time
- **GIVEN** alice asserted at tx t1 and retracted at tx t3
- **WHEN** views are opened as of t2 (between t1 and t3) and as of t4 (the last commit, after t3)
- **THEN** the t2 view shows alice and the t4 view does not

#### Scenario: Bitemporal view
- **GIVEN** a name Link valid from March, asserted at tx t1
- **WHEN** a view is opened with valid time February and tx time t1
- **THEN** the Link is not visible

#### Scenario: Transaction-time view shows every valid time
- **GIVEN** a name Link valid from next year, asserted at tx t1
- **WHEN** a view is opened as of transaction time t1, and another as of now
- **THEN** the first view shows the Link and the second does not

### Requirement: View as of now
A view as of now SHALL be the bitemporal view at the last commit's transaction time and at the store clock's reading when it opens (or the last commit's time, if later).
Verification: differential (the view is resolved to an explicit bitemporal view before it is compared).

#### Scenario: Now follows the clock between commits
- **GIVEN** a last commit at Monday that asserted a name Link valid from Tuesday
- **WHEN** a view as of now is opened on Friday with no commit since
- **THEN** the Link is visible

### Requirement: Views are bounded by the last commit
Opening a view at a transaction time later than the last commit SHALL fail with a future-view error, so that no view can observe a later commit.
Verification: integration.

#### Scenario: Future view is refused
- **WHEN** a view is opened as of a transaction time later than the last commit
- **THEN** opening fails with a future-view error

### Requirement: Point lookup
A read view SHALL return the version of a given id that is visible in that view, and nothing otherwise. At most one version of an id is visible in any view.
Verification: differential.

#### Scenario: Unknown id
- **WHEN** a view is asked for an id that was never asserted
- **THEN** it returns nothing, without an error

#### Scenario: Re-asserted id
- **GIVEN** an id with one version retracted at t2 and a second asserted at t3
- **WHEN** it is looked up as of t1 (before t2) and as of t3
- **THEN** the first lookup returns the first version and the second returns the second

### Requirement: Pattern scans
A read view SHALL answer a scan pattern that constrains any combination of shape, home, declared type (exactly, or with its subtype closure), subject, object and member-of Context. A pattern with no member-of constraint scans the scope All. The result SHALL be exactly the set of visible versions that match every given constraint; the order of results is not part of the contract.
Verification: differential (results equal the Lean filter as sets, for all 64 constraint combinations).

#### Scenario: Outgoing links
- **WHEN** a scan asks for Links with subject owns#7
- **THEN** it returns exactly owns#7's visible role Links

#### Scenario: Value lookup
- **WHEN** a scan asks for Links of type name with object Str "Alice"
- **THEN** it returns every visible name Link with that object, and no Link whose object is a different Primitive

#### Scenario: Member-scoped scan
- **GIVEN** alice with home team42, and bob linked into team42 by a Membership Link
- **WHEN** a scan asks for Atoms that are members of team42
- **THEN** it returns alice and bob

#### Scenario: Subtype closure
- **GIVEN** Employee `sub_of` Person, alice of type Person and bob of type Employee
- **WHEN** a scan asks for declared type Person with its subtype closure
- **THEN** it returns alice and bob

#### Scenario: Membership subtype made in the same commit
- **WHEN** one commit makes link type staff, its `sub_of` Link to Membership and a staff Link from team42 to bob whose id is below the `sub_of` Link's, and a scan asks for the Members of team42
- **THEN** it returns bob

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

### Requirement: Atomic commit
A write transaction SHALL apply all of its asserts and retracts, including the cascade, or none of them. No read view SHALL observe a partly applied transaction.
Verification: integration (a model-checked interleaving test of commit against readers, and a reader-loop test). The Lean commit model is atomic by construction.

#### Scenario: Failed commit leaves no trace
- **WHEN** a transaction asserts three Elements and one of them violates containment
- **THEN** none of the three is visible in any view afterwards

#### Scenario: Reader during a commit
- **WHEN** a reader opens views as of now repeatedly while a transaction that asserts two Elements commits
- **THEN** every view shows both Elements or neither

### Requirement: Durability is declared
A store SHALL declare, as a fixed property of its type, whether a successful commit survives a crash. The in-memory store declares that it does not. The redb and SQLite stores declare that it does, and a store that declares durability SHALL meet every durable-store requirement of the persistence capability.
Verification: unit (the declaration); the durable-store requirements are verified as the persistence capability states.

#### Scenario: Durability is declared
- **WHEN** a store is asked whether its commits survive a crash
- **THEN** it answers from a fixed property of the store type, and the in-memory store answers no

#### Scenario: Durable stores declare durability
- **WHEN** the redb store and the SQLite store are asked whether their commits survive a crash
- **THEN** both answer yes

### Requirement: Isolation
A store SHALL have at most one open write transaction; opening a second SHALL fail with a write-busy error. Reads through a write transaction SHALL see the state as of the last commit and not the transaction's pending writes. Checks SHALL read one read-only post-delta view (last commit, normalised delta, cascade), per [[tg.md/adr/0033-violation-model-and-post-delta-view]].
Verification: integration.

#### Scenario: Second writer is refused
- **WHEN** a write transaction is open and another is requested
- **THEN** the request fails with a write-busy error

#### Scenario: Pending writes are not read
- **WHEN** a write transaction asserts alice and then looks alice up before commit
- **THEN** the lookup returns nothing

### Requirement: Abandoned write transaction
Dropping a write transaction without committing SHALL release the store and write nothing.
Verification: integration.

#### Scenario: Dropped writer releases the store
- **WHEN** a write transaction that asserted alice is dropped without commit, and another write transaction is requested
- **THEN** the request succeeds, and alice is not visible in any view

### Requirement: Commit result
A successful commit SHALL return its transaction time, the ids it asserted, the ids it retracted including the cascade, and the ids whose assert was a no-op. A transaction that changes no version SHALL return the last commit's transaction time, empty asserted and retracted lists, and its no-op ids.
Verification: differential.

#### Scenario: Cascade is reported
- **WHEN** a commit retracts alice, who has a name Link
- **THEN** the result's retracted ids contain alice and the name Link

### Requirement: Invariant violations are reported precisely
A rejected commit SHALL return the set of all violations of the delta, with the granularity fixed in [[kernel-invariants#^violations]]. Each violation SHALL name its source (kernel, or the checker by name), its rule, its Elements (primary first, then the rest by id), and its Context when the rule has one.
Verification: differential (the Rust violation set equals the metastrudel-ref set on vectors, including deltas built to break two rules).

#### Scenario: Type-in-use violation
- **WHEN** a commit retracts Person while alice of type Person is live
- **THEN** the violation set is exactly one kernel violation naming rule `type-in-use`, Person and alice

#### Scenario: One violation per retracted type
- **WHEN** a commit retracts Person while alice and bob of type Person are live
- **THEN** the violation set is exactly one `type-in-use` violation naming Person, then alice and bob sorted by id

#### Scenario: Two violations
- **WHEN** a commit retracts Person while alice is live and also retracts an id that was never asserted
- **THEN** the violation set holds a `type-in-use` violation and an `unknown-id` violation

### Requirement: Commit order is fixed by the kernel
Commit SHALL compute the cascade, enforce the kernel invariants, then run the checker supplied by the caller over the full delta, then apply. A store SHALL be unable to apply a delta that the kernel has not checked. If the checker rejects the delta, nothing SHALL be written.
Verification: integration (a test checker that rejects a chosen Element); the type of the apply operation accepts only a kernel-checked delta, which the compiler enforces.

#### Scenario: Checker veto
- **WHEN** a commit is made with a checker that rejects any Link of type owner
- **THEN** a transaction that asserts an owner Link fails with the checker's violations, each with the checker as its source, and nothing is written

#### Scenario: Checker is not run on a kernel violation
- **WHEN** a commit breaks a kernel rule
- **THEN** the supplied checker is not called

### Requirement: Retraction never deletes
Retracting SHALL close the live version's transaction interval and SHALL NOT remove any version from the store. Compaction is the only operation that removes versions, and only those that Compaction removes closed history allows: a version that is live, or whose transaction interval ends at or after the store's compaction horizon, is never removed.
Verification: differential; proof (`compact_removes_exactly`).

#### Scenario: Retracted element in history
- **WHEN** alice is retracted and the store is read as of a time before the retract
- **THEN** alice is returned

#### Scenario: Retracted element survives until compaction passes it
- **GIVEN** alice retracted at t3, and a store compacted to t2
- **WHEN** the store is read as of t2
- **THEN** alice is returned

### Requirement: In-memory store
An in-memory store SHALL implement the full contract, with no persistence.
Verification: differential and the conformance suite.

#### Scenario: In-memory store passes conformance
- **WHEN** the conformance suite runs against the in-memory store
- **THEN** every conformance test passes

### Requirement: Store conformance suite
A single conformance suite SHALL check every store requirement and SHALL take the store under test as a parameter, so that a store is tested by one call with a store constructor. Durable stores SHALL be tested through a second entry point that also takes a fixture able to reopen a database; the first entry point SHALL fail, naming the second, when given a durable store.
Verification: integration.

#### Scenario: Suite is store-agnostic
- **WHEN** the suite is run against a second store type defined in the suite's own tests
- **THEN** it runs every test against that type with no test code specific to it

#### Scenario: Durable store needs the durable entry point
- **WHEN** the first entry point is called with a constructor of a store that declares durability
- **THEN** it fails with a message that names the durable entry point, and runs no test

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

### Requirement: Generated differential testing
Property tests SHALL generate sequences of commits from a fresh store, run them on the Rust store and on metastrudel-ref, and require identical outcomes. On a divergence the test SHALL fail and print the shrunk sequence in vector format.
Verification: differential.

#### Scenario: Divergence is captured
- **WHEN** a generated sequence gives different outcomes in Rust and in metastrudel-ref
- **THEN** the test fails and its output contains the shrunk sequence as a vector that replays the divergence

### Requirement: Checker sees the commits it builds on
The post-delta view SHALL name the store's identity, the transaction time of the last commit it builds on, and the candidate it judges (live sets before and after, resolved asserts, retract set with cascade). After a commit that changed a version, the kernel SHALL notify the checker with the store identity, the base transaction time and the commit result. A rejected commit, or one that changed no version, SHALL NOT be notified.
Verification: integration (a recording test checker).

#### Scenario: Checker is notified of applied commits only
- **WHEN** three commits are made with a recording checker: one accepted, one rejected by the checker, and one that only re-asserts a live content-addressed Element
- **THEN** the checker is notified once, with the first commit's store identity, base and result

#### Scenario: Post-delta view names its base
- **GIVEN** a last commit at transaction time t1
- **WHEN** the checker of the next commit reads the post-delta view
- **THEN** the view reports t1 as the last commit it builds on, and the store's identity

#### Scenario: Two stores have different identities
- **WHEN** two stores are created in one process and each replays the same commits with the same transaction times
- **THEN** their post-delta views report the same last commit and different store identities

### Requirement: Commits record their checker
Every applied commit SHALL record the name of the Checker that judged it (`none` for the no-op Checker), in its commit result. The post-delta view SHALL report the checker name of the last commit it builds on, or that it is unknown when the store does not know it ([[tg.md/adr/0080-checker-lifetime-per-store]]). A fresh store's last checker is unknown; a durable store (M5) persists it.
Verification: integration (a store that alternates checkers).

#### Scenario: Last checker is reported
- **GIVEN** a commit made with the no-op Checker, then a commit made with the FastChecker
- **WHEN** the checkers of the second and of a third commit read the post-delta view
- **THEN** the second sees the last checker `none`, and the third sees `fast`

#### Scenario: Fresh store has no last checker
- **WHEN** the checker of the first commit on a new store reads the post-delta view
- **THEN** the last checker is unknown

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

### Requirement: Compaction horizon
A store SHALL have a compaction horizon, a transaction time that starts at the minimum timestamp and never decreases. Compacting to h SHALL fail with a future-horizon error when h is after the last commit's transaction time; otherwise it SHALL set the horizon to the greater of the store's horizon and h, clamped by open views. Per [[tg.md/adr/0055-compaction-horizon]].
Verification: proof (`compact_compose`); differential.

#### Scenario: Future horizon is refused
- **WHEN** a store whose last commit is at t5 is asked to compact to t6
- **THEN** compaction fails with a future-horizon error naming t6 and t5, and the horizon does not change

#### Scenario: Horizon never decreases
- **GIVEN** a store compacted to t4
- **WHEN** it is asked to compact to t2
- **THEN** the result reports horizon t4 and no version removed

### Requirement: Compaction removes closed history
Compaction SHALL remove exactly the versions whose transaction interval is closed and ends before the horizon it reaches, and SHALL return that horizon and the number of versions removed. It SHALL NOT remove a live version, SHALL NOT take a transaction time, and SHALL NOT change the last commit's transaction time.
Verification: proof (`compact_removes_exactly`); differential (vectors and generated sequences on every store).

#### Scenario: Retracted history below the horizon is removed
- **GIVEN** alice asserted at t1 and retracted at t3, and a last commit at t5
- **WHEN** the store is compacted to t4
- **THEN** the result reports horizon t4 and one version removed, and the store's version count drops by one

#### Scenario: Versions closed after the horizon are kept
- **GIVEN** alice asserted at t1 and retracted at t3, and a last commit at t5
- **WHEN** the store is compacted to t3
- **THEN** the result reports horizon t3 and no version removed, and a view as of t3 does not show alice

#### Scenario: Live versions are never removed
- **GIVEN** bob asserted at t1 and never retracted, and a last commit at t5
- **WHEN** the store is compacted to t5
- **THEN** a view as of now shows bob

#### Scenario: Compaction keeps the last commit time
- **GIVEN** a last commit at t5 that only retracted alice, and a store compacted to t5, which keeps alice's version closed at t5
- **WHEN** a commit is made while the clock reads t2, and separately a commit whose asserts are all no-ops is made
- **THEN** the first commit's transaction time is t5 plus one microsecond, and the no-op commit returns t5 as its transaction time

### Requirement: Views are bounded by the compaction horizon
Opening a view whose transaction time is earlier than the store's compaction horizon SHALL fail with a compacted-view error naming the requested time and the horizon; so SHALL any other read whose transaction-time range starts before the horizon, such as a history scan. A view as of now, and every view at or after the horizon, SHALL open as before.
Verification: integration (each kind of view, below, at and above the horizon, on every store through the conformance suite).

#### Scenario: Transaction-time view below the horizon is refused
- **GIVEN** a store compacted to t3
- **WHEN** a view is opened as of transaction time t2
- **THEN** opening fails with a compacted-view error naming t2 and t3

#### Scenario: Bitemporal view below the horizon is refused
- **GIVEN** a store compacted to t3
- **WHEN** a bitemporal view is opened with transaction time t2 and any valid time
- **THEN** opening fails with a compacted-view error naming t2 and t3

#### Scenario: View at the horizon opens
- **GIVEN** a store compacted to t3
- **WHEN** a view is opened as of transaction time t3
- **THEN** it opens and answers lookups

### Requirement: Compaction preserves views at or above the horizon
For every transaction time t at or after the horizon h, every lookup and scan of a view as of t, or of a bitemporal view with transaction time t, SHALL return the same result after compacting to h as before it.
Verification: proof (`compact_visible`); differential (all 64 scan-pattern combinations at every commit time at or after the horizon, against metastrudel-ref).

#### Scenario: Views after the horizon are unchanged
- **GIVEN** a sequence of commits, and the results of every scan pattern as of every commit time at or after t3
- **WHEN** the store is compacted to t3
- **THEN** every one of those scans returns the same result as before

### Requirement: Compaction is idempotent
Compacting to h and then to h again SHALL leave the same store as compacting to h once, and compacting to h1 and then to h2 SHALL leave the same store as compacting once to the greater of h1 and h2.
Verification: proof (`compact_idem`, `compact_compose`); differential (generated sequences with repeated compaction steps).

#### Scenario: Second compaction removes nothing
- **GIVEN** a store compacted to t3
- **WHEN** it is compacted to t3 again
- **THEN** the result reports horizon t3 and no version removed, and every view returns what it returned before

### Requirement: Compaction keeps the graph well-formed
Compacting a well-formed graph SHALL give a well-formed graph, and no retained version SHALL name, as its home, declared type, subject or object, an id that has no retained version.
Verification: proof (`compact_preserves_wf`, `compact_closed`); differential (after every compaction step of a generated sequence, every kernel `check` runs on the store's retained versions).

#### Scenario: Retained links keep their endpoints
- **GIVEN** alice asserted at t1, her name Link asserted at t2, and both retracted at t4
- **WHEN** the store is compacted to t3
- **THEN** both alice and the name Link are retained, and a view as of t3 shows both

#### Scenario: Removal follows the cascade
- **GIVEN** alice and her name Link, both retracted by one commit at t4 through the cascade, and a last commit at t5
- **WHEN** the store is compacted to t5
- **THEN** neither alice nor the name Link has a retained version

### Requirement: Commits after compaction
After compaction, commit SHALL judge a delta against the retained versions only, per [[tg.md/adr/0056-kernel-judges-retained-history]]. A delta accepted before compaction SHALL be accepted after it with the same result. For every rule but [[kernel-invariants#^no-update]], [[kernel-invariants#^id-collision]] and [[kernel-invariants#^key-mark]], violation sets SHALL be unchanged.
Verification: proof (`compact_commit_accepts`, `compact_violations_agree`); differential.

#### Scenario: Accepted delta is accepted after compaction
- **GIVEN** a delta that commits on a store with a given result
- **WHEN** the same delta is committed, at the same transaction time, on a copy of that store compacted to its last commit's transaction time
- **THEN** it commits with the same result

#### Scenario: Removed id is forgotten
- **GIVEN** an Atom x of type Person homed in team42, asserted at t1 and retracted at t2, a later commit at t3, and a store compacted to t3
- **WHEN** a delta asserts x again with home team43
- **THEN** the commit succeeds, where before compaction it fails with a `no-update` violation

#### Scenario: Key marks unfreeze when every instance is removed
- **GIVEN** a key-marked type Money whose every instance was retracted by t2, a later commit at t3, and a store compacted to t3
- **WHEN** a delta retracts one of Money's key marks
- **THEN** the commit succeeds, where before compaction it fails with a `key-mark` violation

### Requirement: Compaction is clamped by open views
While a view is open, compaction SHALL NOT set the horizon past that view's transaction time: the horizon reached SHALL be the least of the requested horizon and the transaction times of all open views, but never less than the store's horizon. A view as of now counts with the time it resolved to, and a running history scan with its range start.
Verification: integration (open views and history scans); proof (`Db.clamp_keeps_views`).

#### Scenario: Open historical view holds the horizon back
- **GIVEN** a view open as of t2 and a last commit at t5
- **WHEN** the store is asked to compact to t4
- **THEN** the result reports horizon t2, and the open view returns what it returned before compaction

#### Scenario: Closing the view releases the horizon
- **GIVEN** the view of the previous scenario is dropped
- **WHEN** the store is asked to compact to t4
- **THEN** the result reports horizon t4

#### Scenario: Running history scan holds the horizon back
- **GIVEN** a history scan over the range [t2, t5) whose events have not all been read, and a last commit at t5
- **WHEN** the store is asked to compact to t4
- **THEN** the result reports horizon t2, and the history scan returns every event of its range

### Requirement: Opening a view does not race with compaction
Opening a view SHALL register its transaction time before it checks the horizon. Below the horizon the view SHALL be refused; below the pending horizon of a compaction in progress it SHALL wait for that compaction to end and check again. No interleaving with compaction SHALL let an open view lose a version it can see. History scans SHALL follow the same protocol with their range start (ADR 0055).
Verification: integration (`loom` and `stateright` models of design D2's protocol; a stress test).

#### Scenario: View opened while compaction reads the registry
- **GIVEN** a last commit at t5, and a compaction to t4 that has published its pending horizon but not yet read the registry
- **WHEN** a view as of t2 is opened
- **THEN** either the compaction sees the view and reaches horizon t2, and the view returns what it returned before compaction, or the view waits and is then refused with a compacted-view error naming t2 and t4

#### Scenario: View above the pending horizon does not wait
- **GIVEN** a compaction to t3 in progress
- **WHEN** a view as of t4 is opened
- **THEN** it opens at once and answers lookups

### Requirement: Compaction is atomic
Compaction SHALL take the store's writer: while a write transaction is open it SHALL fail with a write-busy error, and while it runs a write transaction or a second compaction SHALL fail with a write-busy error (only a policy run makes a writer wait). A view SHALL see the store before compaction or after it, never a mix. A failed compaction SHALL leave the horizon and every version as they were.
Verification: integration (reader-loop and write-busy tests; a `loom` model on the in-memory store).

#### Scenario: Compaction waits for no writer
- **WHEN** a write transaction is open and compaction is requested
- **THEN** compaction fails with a write-busy error and nothing is removed

#### Scenario: Readers during compaction
- **WHEN** a reader opens views as of now and as of the requested horizon repeatedly while compaction runs
- **THEN** every view returns the same results as before compaction

#### Scenario: Writer during an explicit compaction
- **WHEN** an explicit compaction is running and a write transaction is requested
- **THEN** the request fails with a write-busy error, and once the compaction returns a write transaction opens

### Requirement: Reads report storage faults
A lookup, and the read that commit makes, SHALL return the whole answer or a store error, per [[tg.md/adr/0058-store-reads-are-fallible]]. A storage-layer failure SHALL be a storage error naming the operation; stored bytes that fail their checksum, do not decode, or whose content id does not re-hash SHALL be a corrupt-version error naming the id and transaction start. The in-memory store SHALL return neither.
Verification: integration (fault injection), because storage faults are I/O.

#### Scenario: Faulty read is reported
- **GIVEN** a durable store whose storage layer fails the next read
- **WHEN** a scan is run
- **THEN** it returns a storage error, and the same scan succeeds once the fault is cleared

#### Scenario: Corrupt version is reported
- **GIVEN** a durable store in which the stored bytes of alice's version were overwritten with bytes that do not decode
- **WHEN** alice is looked up
- **THEN** the lookup returns a corrupt-version error naming alice's id and transaction start

#### Scenario: Flipped bit that still decodes is reported
- **GIVEN** a durable store in which one bit of the stored bytes of alice's name Link was flipped, and the bytes still decode
- **WHEN** alice's name Link is looked up
- **THEN** the lookup returns a corrupt-version error naming the Link's id and transaction start

### Requirement: Scans end at the first fault
A streaming scan SHALL yield results, then at most one store error, and end. A scan that ends in an error is not a complete scan, and every result it yielded before the error is a result of the pattern scan in its view.
Verification: integration (fault injection), because storage faults are I/O.

#### Scenario: Fault in the middle of a stream
- **GIVEN** a durable store whose storage layer fails the read after the third result of a scan for declared type Person
- **WHEN** the scan is read to its end
- **THEN** it yields three Persons, then one storage error, then nothing, and the caller can tell that the scan did not complete

### Requirement: Storage faults stop writes
A storage fault during a commit or a compaction SHALL make that call fail with a storage error saying whether anything was applied: `applied: No` before the call's first sync, else `applied: Unknown`. A fault with `applied: Unknown` SHALL poison the store: every later write transaction, commit and compaction SHALL fail with a poisoned error until reopen. After any fault, every view SHALL return what it returned before the failed call.
Verification: integration (fault injection).

#### Scenario: Failed sync poisons the store
- **GIVEN** a durable store whose storage layer fails the next sync
- **WHEN** a commit is made, and then another write transaction is requested
- **THEN** the commit fails with a storage error whose applied state is unknown, the request fails with a poisoned error, and a view as of now still opens

#### Scenario: Views after a fault answer as before
- **GIVEN** views as of t2 and as of now, open before a commit whose sync fails
- **WHEN** both views are read after the failed commit, and new views as of t2 and as of now are opened
- **THEN** every one of them returns what the views returned before the failed commit

### Requirement: Faults before the sync do not poison
A storage fault with `applied: No`, such as a read fault inside the kernel's read or a disk-full error while writing pages, SHALL NOT poison the store, and the call may be retried. A corrupt-version error SHALL NOT poison the store.
Verification: integration (fault injection), because the requirement is about I/O failure.

#### Scenario: Disk full before the sync does not poison
- **GIVEN** a durable store whose storage layer fails the next page write with a disk-full error
- **WHEN** a commit of alice is made, and then the fault is cleared and the commit is made again
- **THEN** the first commit fails with a storage error whose applied state is no, the store is not poisoned, and the second commit succeeds

#### Scenario: Disk full during compaction does not poison
- **GIVEN** a durable store whose storage layer fails the next page write of a compaction with a disk-full error
- **WHEN** the store is compacted to t3, and then the fault is cleared and the store is compacted to t3 again
- **THEN** the first compaction fails with a storage error whose applied state is no, the horizon is unchanged, and the second compaction succeeds

### Requirement: Checker errors abort the commit
A Checker may fail a commit with an error and no violation set (`CheckError`, [[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]]). The commit SHALL then fail with that error and SHALL NOT apply: nothing is written, and the store is not poisoned.
Verification: integration (a test checker that returns an error, on every durable store).

#### Scenario: Checker error writes nothing
- **GIVEN** a durable store and a test checker that fails with an error on any delta
- **WHEN** a commit of alice is made with that checker, and then the same commit is made with no checker
- **THEN** the first commit fails with the checker's error and no violation set, alice is not readable, and the second commit succeeds

### Requirement: Member filters read the candidate's membership
When a scan constrains member-of and takes its candidates from another index, the store SHALL decide membership from the versions that make each candidate a Member, and SHALL NOT read the other Members of the Context.
Verification: integration (the versions-touched counter).

#### Scenario: Member filter on another index
- **GIVEN** a Context with about 2,000 Members, and 10 Elements of type Rare, 5 of them Members
- **WHEN** a scan asks for the Members of the Context with type Rare
- **THEN** it returns 5 Elements and the store reads at most 84 versions
