# Spec Delta

## ADDED Requirements

### Requirement: Redb store
A redb store (`metastrudel-store-redb`) SHALL implement the full store contract over a database on disk, SHALL declare durability, and SHALL meet every requirement of this capability. It SHALL depend only on `metastrudel-core` and the redb library, never on another store crate.
Verification: integration (the conformance suite through its durable entry point); differential (vector replay and generated sequences against metastrudel-ref). The crate rule is checked by `cargo tree`.

#### Scenario: Redb store passes conformance
- **WHEN** the conformance suite runs against the redb store through the durable entry point
- **THEN** every conformance test passes

### Requirement: SQLite store
A SQLite store (`metastrudel-store-sqlite`) SHALL implement the full store contract over a database on disk, SHALL declare durability, and SHALL meet every requirement of this capability. It SHALL depend only on `metastrudel-core` and the SQLite library, never on another store crate.
Verification: integration (the conformance suite through its durable entry point); differential (vector replay and generated sequences against metastrudel-ref). The crate rule is checked by `cargo tree`.

#### Scenario: SQLite store passes conformance
- **WHEN** the conformance suite runs against the SQLite store through the durable entry point
- **THEN** every conformance test passes

### Requirement: Canonical version bytes on disk
A durable store SHALL keep, for each retained version, its canonical storage encoding as the version's primary record, keyed by id and transaction start, and SHALL read every version by decoding those bytes with the `metastrudel-core` codec. Per [[tg.md/adr/0059-on-disk-format-versioning]].
Verification: differential (stored bytes against vector bytes, before and after reopen); the codec is proved in M0.

#### Scenario: Stored bytes match the vectors
- **WHEN** a durable store replays a vector, is closed and is opened again
- **THEN** the primary record of every version equals that version's storage bytes in the vector

#### Scenario: Retract rewrites the closed version
- **GIVEN** alice asserted at t1
- **WHEN** alice is retracted at t3
- **THEN** the primary record of alice's version decodes to a version whose transaction interval is t1 to t3

### Requirement: Opening a database
A durable store SHALL be opened with a path, a clock and a content hash. If nothing exists at the path, opening SHALL create a database holding exactly the prelude, a format header and the minimum timestamp as horizon; otherwise it SHALL open the database there. Opening SHALL fail, creating nothing, when the path's directory is missing or not writable.
Verification: integration, because opening is I/O.

#### Scenario: New database holds the prelude
- **WHEN** a durable store is opened at an empty path
- **THEN** a view as of now returns every prelude Element and nothing else, and the horizon is the minimum timestamp

#### Scenario: Missing directory
- **WHEN** a durable store is opened at a path whose directory does not exist
- **THEN** opening fails with an error naming the path, and no file is created

### Requirement: Open cost does not grow with the database
Opening an existing database whose index-set version matches the store's SHALL read at most 64 versions, whatever the number of versions it holds.
Verification: integration (the versions-touched counter in store statistics after opening a database of 100,000 Elements, cold). The reason for no proof: the bound is about I/O cost.

#### Scenario: Large database opens without a scan
- **GIVEN** a closed database holding 100,000 Elements
- **WHEN** it is opened
- **THEN** store statistics report at most 64 versions touched

### Requirement: Close and reopen preserve the store
Closing a durable store SHALL release the database. After the database is opened again, every view SHALL return what the same view returned before close, and the last commit's transaction time, the horizon and the number of retained versions SHALL be the same.
Verification: differential (reopen steps in generated sequences); integration (statistics and horizon).

#### Scenario: Reopen shows the same history
- **GIVEN** alice asserted at t1 and retracted at t3, and the store compacted to t2
- **WHEN** the store is closed and opened again
- **THEN** views as of t2 and as of now return what they returned before close, the horizon is t2 and the last commit is t3

### Requirement: Durable commit
When a commit returns success on a durable store, that commit SHALL survive any later crash: after the process is killed, or after the machine loses power, the reopened database SHALL hold the commit.
Verification: integration (kill-and-reopen tests and simulated power loss, see Crash-recovery testing). The reason for no proof: the requirement is about the operating system and disk, outside any model.

#### Scenario: Acknowledged commit survives a kill
- **GIVEN** a child process that commits alice and reports success
- **WHEN** the child process is killed and the database is opened again
- **THEN** alice is visible as of now

#### Scenario: Acknowledged commit survives power loss
- **GIVEN** a durable store over a storage layer that discards every write not yet synced when told to
- **WHEN** alice is committed with success and the storage layer then discards its unsynced writes
- **THEN** the reopened database shows alice

### Requirement: No partial commit after a crash
After a crash at any moment of a commit, the reopened database SHALL hold the state before that commit or the state after the whole commit, cascade included, and nothing in between. If the commit returned an error, either state is allowed; if it returned success, only the state after it.
Verification: integration (kill-and-reopen at random points, and fault injection at every write and sync of a commit). The reason for no proof: crash atomicity depends on the storage library and the disk.

#### Scenario: Crash in the middle of a commit
- **GIVEN** a commit that retracts alice, who has a name Link, and a storage layer that fails the n-th write of that commit, for every n up to the commit's write count
- **WHEN** the database is opened again after each failure
- **THEN** it shows alice and her name Link both live, or both retracted

### Requirement: Commits are visible only once durable
A view on a durable store SHALL NOT show a commit before that commit is durable.
Verification: integration (a storage layer that blocks the commit's sync while a reader opens views as of now). The reason for no proof: the requirement is about the ordering of I/O.

#### Scenario: Reader during a slow sync
- **GIVEN** a commit of alice whose sync is held back by the storage layer
- **WHEN** a reader opens a view as of now before the sync completes
- **THEN** the view does not show alice

### Requirement: Abandoned and failed commits leave nothing on disk
A write transaction that is dropped without commit, and a commit rejected with violations, SHALL write nothing to the database, so that the database after reopen is the database before the transaction.
Verification: integration (the database's primary records and header compared byte for byte before and after, through a reopen).

#### Scenario: Dropped transaction after reopen
- **WHEN** a write transaction that asserted alice is dropped, and the store is closed and opened again
- **THEN** alice is not visible in any view, and the last commit's transaction time is unchanged

#### Scenario: Rejected commit after reopen
- **WHEN** a commit that breaks containment is rejected, and the store is closed and opened again
- **THEN** none of its Elements is visible in any view

### Requirement: Durable compaction
A compaction that returns success on a durable store SHALL survive a crash. After a crash during compaction, the reopened database SHALL hold the horizon and retained versions from before it or from after it, nothing in between. Versions below the horizon still on disk SHALL be visible to no view and to no commit.
Verification: integration (kill and fault injection), because crash atomicity depends on the storage library and the disk.

#### Scenario: Crash during compaction
- **GIVEN** a compaction to t3 interrupted by a kill at a random moment
- **WHEN** the database is opened again
- **THEN** its horizon is t3 and views as of t3 or later answer as before compaction, or its horizon is the old one and every view answers as before compaction

### Requirement: On-disk format header
A database SHALL record, in a header written when it is created: a magic value, the store kind (`redb` or `sqlite`), the format version (1 for this change), the storage encoding version (`0x01`), the identity encoding (`metastrudel/v1`), the name of the content hash it was created with, and the index-set version. No operation other than an explicit upgrade SHALL change the format version.
Verification: integration (the header read back after create, commits, compaction and reopen).

#### Scenario: Header is written on create
- **WHEN** a redb store is created with the BLAKE3 hash
- **THEN** its header reads store kind `redb`, format version 1, storage encoding `0x01`, identity encoding `metastrudel/v1` and hash `blake3`

### Requirement: Incompatible databases are refused
Opening SHALL fail, and SHALL leave the file byte for byte unchanged, when the header's magic or store kind is not the store's, when its format version, storage encoding or identity encoding is not one the store supports, or when its hash name differs from the hash the store is opened with. The error SHALL name the path, the field, the value found and the values supported.
Verification: integration (doctored headers, one per field). The reason for no proof: the requirement is about files.

#### Scenario: Newer format is refused
- **GIVEN** a database whose header says format version 2
- **WHEN** a store that supports only format version 1 opens it
- **THEN** opening fails with an error naming the path, format version 2 and supported version 1, and the file is unchanged

#### Scenario: Other store kind is refused
- **WHEN** the SQLite store opens a database created by the redb store
- **THEN** opening fails with an error naming the store kind found, and the file is unchanged

#### Scenario: Different hash is refused
- **GIVEN** a database created with the BLAKE3 hash
- **WHEN** it is opened with the test hash `weak8`
- **THEN** opening fails with an error naming hashes `blake3` and `weak8`

### Requirement: Derived indexes are rebuilt
When the header's index-set version differs from the store's, opening SHALL rebuild every derived index from the primary records, write the store's index-set version to the header, and report that a rebuild happened, before any view or write transaction opens. The rebuilt store SHALL answer every lookup and scan as a store that never needed a rebuild.
Verification: integration (a database with a doctored index-set version and emptied index tables); differential (vector replay after the rebuild).

#### Scenario: Stale indexes are rebuilt on open
- **GIVEN** a database that replayed a vector, whose index tables were emptied and whose index-set version was changed
- **WHEN** it is opened
- **THEN** opening reports a rebuild, and every scan of the vector returns the vector's result

### Requirement: One process per database
A durable store SHALL hold an exclusive operating-system lock on its database from open until close, per [[tg.md/adr/0057-one-process-per-database]]. Opening a locked database, from any process, SHALL fail at once with a locked error naming the path. The lock SHALL be released on close and when the holding process ends.
Verification: integration, because locking is an operating-system facility.

#### Scenario: Second process is refused
- **GIVEN** a database open in one process
- **WHEN** a second process opens it
- **THEN** opening fails with a locked error naming the path

#### Scenario: Killed holder leaves no stale lock
- **GIVEN** a database open in a child process
- **WHEN** the child process is killed and the parent opens the database
- **THEN** opening succeeds

### Requirement: Reclaimed space is reused
Space that compaction frees in a durable store SHALL be reused by later writes. Repeating ten times a cycle that asserts 10,000 Atoms, retracts them, commits once more, and compacts to the last commit SHALL leave a database file no larger than twice its size after the first cycle.
Verification: integration (file sizes over the cycles). The reason for no proof: the requirement is about file size.

#### Scenario: Churn does not grow the file
- **WHEN** the assert, retract, commit and compact cycle runs ten times
- **THEN** the database file after the tenth cycle is at most twice its size after the first

### Requirement: Durable stores meet the index bound
On a durable store, the Logical indexes bound of the store capability SHALL hold for the versions decoded from disk, on a database just opened as well as on one that has been in use, and on a database after compaction the bound counts only retained versions.
Verification: integration (the index-bound tests of the conformance suite, run after a close and reopen, and after compaction). The reason for no proof: the bound is about I/O cost.

#### Scenario: Reverse adjacency after reopen
- **GIVEN** a closed database of 100,000 Elements, of which 10 are Links whose object is alice
- **WHEN** it is opened and a scan asks for Links whose object is alice
- **THEN** the store reads at most 84 versions

#### Scenario: Compacted history no longer counts
- **GIVEN** a name Link on alice that was retracted and re-asserted 1,000 times, and a store compacted to its last commit
- **WHEN** a scan asks for alice's name Links as of now
- **THEN** it returns one Link and the store reads at most 68 versions

### Requirement: Durable conformance suite
The conformance suite's durable entry point SHALL take a fixture that can create a database, open the same database again, and reach the store's storage layer to inject faults and doctor headers, and SHALL run, on the store it is given, every test of the store contract and every test of this capability that does not name one store.
Verification: integration.

#### Scenario: Durable suite runs on both stores with no store-specific tests
- **WHEN** the durable entry point runs against the redb store and against the SQLite store
- **THEN** it runs the same tests on both, and each store crate supplies only its fixture

### Requirement: Crash-recovery testing
A kill-and-reopen test SHALL run a scripted sequence of commits and compactions in a child process that reports each success, kill the child at a seeded random moment, reopen the database, and require the state to equal metastrudel-ref's state after a prefix of the sequence that includes every reported success.
Verification: integration, because a crash is a property of processes and disks; each run prints its seed, which replays it.

#### Scenario: Kill at a random moment
- **WHEN** a kill-and-reopen test runs 200 seeded kills against a sequence of 50 commits and 2 compactions
- **THEN** after every kill the reopened state equals metastrudel-ref's state after a prefix that includes every reported success

### Requirement: Fault-injection testing
A fault-injection test SHALL run the sequence of Crash-recovery testing over a storage layer that can fail any write or sync, or discard every write not yet synced, injecting a fault at each write and each sync of the sequence in turn, and SHALL reopen and compare as Crash-recovery testing does.
Verification: integration, because faults are I/O; each run prints its seed.

#### Scenario: Fault at every write
- **WHEN** a fault-injection test fails each write and each sync of the sequence in turn
- **THEN** after each fault the reopened state equals metastrudel-ref's state after a prefix that includes every reported success

### Requirement: Durable stores follow the store contract
Every requirement in the store capability SHALL hold for every durable store, including requirements a later change adds. A change that adds or changes a store requirement SHALL add its conformance test and implement it in the in-memory, redb and SQLite stores in the same change; continuous integration SHALL run the conformance suite on all three stores.
Verification: integration (continuous integration runs both entry points of the conformance suite on every store).

#### Scenario: New store requirement reaches every store
- **WHEN** a change adds a store requirement and its conformance test
- **THEN** continuous integration fails until the in-memory, redb and SQLite stores all pass that test

### Requirement: Differential testing with reopen and compaction
Property tests SHALL generate sequences of commits, compaction steps and close-and-reopen steps from a fresh database, run them on each durable store and on metastrudel-ref, and require identical commit results, violation sets, compaction results and scan results. On a divergence the test SHALL fail and print the shrunk sequence in vector format.
Verification: differential.

#### Scenario: Durable store agrees with the reference
- **WHEN** 200 generated sequences with compaction and reopen steps run on the redb store and on the SQLite store
- **THEN** every outcome equals metastrudel-ref's

#### Scenario: Divergence with a reopen is captured
- **WHEN** a generated sequence that contains a reopen step gives a different outcome on a durable store and in metastrudel-ref
- **THEN** the test fails and its output contains the shrunk sequence, reopen steps included, as a vector that replays the divergence

### Requirement: Retention policy
A durable store SHALL be opened with a retention policy: keep history for a duration, the last N commits, or both, checked at an interval. The default keeps everything and SHALL never compact on its own. A zero duration, count or interval SHALL fail opening with an invalid-retention error naming the field. Per [[tg.md/adr/0055-compaction-horizon]].
Verification: integration, as the policy is configuration; proof (`retention_keep_all`).

#### Scenario: Default policy never compacts
- **GIVEN** a durable store opened with the default policy, and alice asserted at t1 and retracted at t2
- **WHEN** 100 further commits are made and several check intervals pass
- **THEN** the horizon is still the minimum timestamp, and a view as of t1 shows alice

#### Scenario: Invalid policy is refused
- **WHEN** a durable store is opened at an empty path with a policy that keeps the last 0 commits
- **THEN** opening fails with an invalid-retention error naming the commit count, and no file is created

### Requirement: Retention target
A policy run SHALL compute its target as the earlier of the clock reading minus the duration and the transaction time of the N-th most recent commit, using each rule that is set (with fewer than N commits, that rule keeps everything), and never after the last commit's transaction time. It SHALL then compact to the target by the same operation as an explicit compaction call.
Verification: proof (`retention_target_le_last`, `retention_keeps_window`); differential.

#### Scenario: Duration rule
- **GIVEN** a policy that keeps 30 s of history, alice asserted at 10 s and retracted at 50 s, bob asserted at 50 s and retracted at 100 s, and a clock reading 105 s
- **WHEN** the policy runs
- **THEN** the horizon is 75 s, alice's version is removed and bob's is retained

#### Scenario: Commit-count rule
- **GIVEN** a policy that keeps the last 2 commits, commits at t1, t2, t3, t4 and t5, and alice retracted at t3
- **WHEN** the policy runs
- **THEN** the horizon is t4, alice's version is removed, and a view as of t4 opens

#### Scenario: Both rules keep the longer history
- **GIVEN** a policy that keeps 30 s of history and the last 2 commits, commits at 10 s, 50 s and 100 s, and a clock reading 105 s
- **WHEN** the policy runs
- **THEN** the horizon is 50 s

#### Scenario: Target never passes the last commit
- **GIVEN** a policy that keeps 1 s of history, a last commit at 100 s, and a clock reading 500 s
- **WHEN** the policy runs
- **THEN** the horizon is 100 s and no future-horizon error is reported

### Requirement: Policy compaction runs in the background
Under a policy other than the default, a durable store SHALL run the policy after each successful commit, without delaying that commit's return, and once every check interval, from open until close. Close SHALL stop the policy, waiting for a run in progress to finish. An explicit compaction call SHALL stay available beside the policy.
Verification: integration (a scripted clock and a run counter), because scheduling is about threads.

#### Scenario: Commit triggers a run
- **GIVEN** a policy that keeps the last 1 commit, and alice retracted at t2
- **WHEN** a commit is made at t3
- **THEN** the commit returns before the run, and once the next run completes the horizon is t3 and alice's version is removed

#### Scenario: Interval triggers a run without commits
- **GIVEN** a policy that keeps 30 s of history, alice retracted at 50 s, a last commit at 60 s, and a run at clock 70 s that kept alice
- **WHEN** the clock reaches 100 s and a check interval passes with no commit
- **THEN** a run sets the horizon to 60 s and alice's version is removed

#### Scenario: Explicit compaction beside a policy
- **GIVEN** a policy that keeps the last 100 commits, and five commits at t1 to t5
- **WHEN** the store is explicitly compacted to t3 and the policy then runs
- **THEN** the horizon is t3 after both, because the policy's target is the minimum timestamp and the horizon never decreases

### Requirement: Policy compaction yields to the writer
A policy run SHALL NOT start while a write transaction is open; it SHALL be skipped and run again at its next trigger. A write transaction or explicit compaction requested while a policy run holds the writer SHALL wait for that run to finish, never failing with a write-busy error. Open views SHALL clamp a policy run as they clamp any compaction.
Verification: integration (a run held mid-way by the fault layer's sync gate), because the requirement is about threads.

#### Scenario: Open writer defers the run
- **GIVEN** a policy whose target is t4, and a write transaction open
- **WHEN** a check interval passes
- **THEN** the run is skipped, the horizon does not change, and the write transaction commits normally

#### Scenario: Writer waits for a running policy compaction
- **GIVEN** a policy run whose sync is held back by the storage layer
- **WHEN** a write transaction is requested, and the sync is then released
- **THEN** the request waits, and opens after the run has finished, with no write-busy error

#### Scenario: Open view holds the policy back
- **GIVEN** a policy that keeps the last 1 commit, a view open as of t2, and a last commit at t5
- **WHEN** the policy runs
- **THEN** the horizon is t2, and the open view returns what it returned before

### Requirement: Policy runs are idempotent and survive crashes
A policy run with no new commit and the same clock reading as the run before it SHALL remove nothing. Each run SHALL be one compaction, durable and atomic as Durable compaction states; after a crash the reopened store SHALL go on under the policy it is opened with, with no recovery step. A storage fault during a run SHALL poison the store and stop the policy.
Verification: proof (`compact_idem`); integration (kill and fault injection), because crashes are I/O.

#### Scenario: Repeated run removes nothing
- **GIVEN** a policy run that reached horizon t4
- **WHEN** the policy runs again with no new commit and the same clock reading
- **THEN** the run reports horizon t4 and no version removed

#### Scenario: Crash during a policy run
- **GIVEN** a policy run to t3 interrupted by a kill at a random moment
- **WHEN** the database is opened again with the same policy
- **THEN** its horizon is t3 or the old one, as Durable compaction allows, and the next run reaches t3

#### Scenario: Storage fault stops the policy
- **GIVEN** a storage layer that fails the next sync
- **WHEN** a policy run compacts
- **THEN** the run fails with a storage error, no later run starts, and the next write transaction fails with a poisoned error

### Requirement: Retention is reported
Store statistics SHALL report the retention policy, the horizon, and for the last policy run its clock reading, target, horizon reached, number of versions removed and outcome: compacted, skipped because a write transaction was open, held back by an open view, or failed with its error.
Verification: integration, because statistics are store state outside the Lean model.

#### Scenario: Held-back run is reported
- **GIVEN** a policy that keeps the last 1 commit, a view open as of t2, and a last commit at t5
- **WHEN** the policy runs and statistics are read
- **THEN** they report target t5, horizon reached t2 and the outcome held back by an open view

#### Scenario: Skipped run is reported
- **GIVEN** a write transaction open when a check interval passes
- **WHEN** statistics are read
- **THEN** the last run's outcome is skipped because a write transaction was open, with no version removed
