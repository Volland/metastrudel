# Spec Delta

## ADDED Requirements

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

## MODIFIED Requirements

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

### Requirement: Durability is declared
A store SHALL declare, as a fixed property of its type, whether a successful commit survives a crash. The in-memory store declares that it does not. The redb and SQLite stores declare that it does, and a store that declares durability SHALL meet every durable-store requirement of the persistence capability.
Verification: unit (the declaration); the durable-store requirements are verified as the persistence capability states.

#### Scenario: Durability is declared
- **WHEN** a store is asked whether its commits survive a crash
- **THEN** it answers from a fixed property of the store type, and the in-memory store answers no

#### Scenario: Durable stores declare durability
- **WHEN** the redb store and the SQLite store are asked whether their commits survive a crash
- **THEN** both answer yes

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

### Requirement: Store conformance suite
A single conformance suite SHALL check every store requirement and SHALL take the store under test as a parameter, so that a store is tested by one call with a store constructor. Durable stores SHALL be tested through a second entry point that also takes a fixture able to reopen a database; the first entry point SHALL fail, naming the second, when given a durable store.
Verification: integration.

#### Scenario: Suite is store-agnostic
- **WHEN** the suite is run against a second store type defined in the suite's own tests
- **THEN** it runs every test against that type with no test code specific to it

#### Scenario: Durable store needs the durable entry point
- **WHEN** the first entry point is called with a constructor of a store that declares durability
- **THEN** it fails with a message that names the durable entry point, and runs no test
