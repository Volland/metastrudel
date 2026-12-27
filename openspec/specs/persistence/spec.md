# persistence Specification

## Purpose

Durable stores (redb and SQLite) that keep the store contract across process exits and crashes: what a successful commit guarantees under a stated crash model, how a database is created, opened, locked and refused, how compaction and a retention policy remove closed history below a horizon without changing any view at or above it, and how corruption is detected and recovered from offline.

## Requirements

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
A durable store SHALL keep, for each retained version, its canonical storage bytes followed by their CRC32C as the version's primary record, keyed by id and transaction start, and SHALL read every version by checking the CRC32C and decoding with the `metastrudel-core` codec. Per [[tg.md/adr/0059-on-disk-format-versioning]].
Verification: differential (stored bytes against vector bytes, before and after reopen).

#### Scenario: Stored bytes match the vectors
- **WHEN** a durable store replays a vector, is closed and is opened again
- **THEN** the primary record of every version equals that version's storage bytes in the vector followed by their CRC32C

#### Scenario: Retract rewrites the closed version
- **GIVEN** alice asserted at t1
- **WHEN** alice is retracted at t3
- **THEN** the primary record of alice's version decodes to a version whose transaction interval is t1 to t3

### Requirement: Opening a database
A durable store SHALL be opened with a path, a clock and a content hash. If nothing exists at the path, opening SHALL create a database holding exactly the prelude and the shipped vocabularies, a format header and the minimum timestamp as horizon; otherwise it SHALL open the database there. Opening SHALL fail, creating nothing, when the path's directory is missing or not writable, or is on a network file system the store detects.
Verification: integration, because opening is I/O.

#### Scenario: New database holds the prelude and the shipped vocabularies
- **WHEN** a durable store is opened at an empty path
- **THEN** a view as of now returns every prelude Element and every Element of the shipped vocabularies, and nothing else, and the horizon is the minimum timestamp

#### Scenario: Network file system is refused
- **WHEN** a durable store is opened at a path on an NFS mount
- **THEN** opening fails with a network-file-system error naming the path and the file-system type, and no file is created

#### Scenario: Missing directory
- **WHEN** a durable store is opened at a path whose directory does not exist
- **THEN** opening fails with an error naming the path, and no file is created

### Requirement: Creating a database is atomic
Creating a database SHALL be atomic, per [[tg.md/adr/0085-crash-model-and-synchronous-durability]]: the store writes the complete database under a temporary name in the same directory, syncs it, renames it to the path and syncs the directory. A file at the path without a complete header SHALL fail opening with an incomplete-create error naming the path; a leftover temporary file SHALL never be opened as a database.
Verification: integration (a kill during create; a truncated header).

#### Scenario: Interrupted create leaves no database
- **GIVEN** a child process that creates a database and is killed before the rename
- **WHEN** the parent opens the same path
- **THEN** opening creates a fresh database, and no leftover temporary file is opened

#### Scenario: Incomplete file is reported
- **GIVEN** a file at the path that holds only the first half of a database header
- **WHEN** a durable store is opened at that path
- **THEN** opening fails with an incomplete-create error naming the path, and the file is unchanged

### Requirement: Open cost does not grow with the database
Opening a cleanly closed database whose index-set version matches the store's SHALL read at most 64 versions, whatever its size. After a crash, the storage library's own recovery (redb's repair, SQLite's log replay) is not bounded here, and the open report SHALL say `recovered`.
Verification: integration (versions touched in the store counters on 100,000 Elements, cold; the open report after a kill). No proof: the bound is about I/O cost.

#### Scenario: Large database opens without a scan
- **GIVEN** a cleanly closed database holding 100,000 Elements
- **WHEN** it is opened
- **THEN** the store counters report at most 64 versions touched, and the open report does not say recovered

#### Scenario: Open after a kill reports recovery
- **GIVEN** a database whose holding process was killed in the middle of a commit
- **WHEN** it is opened
- **THEN** the open report says recovered, and the database holds the state before or after that commit

### Requirement: Close and reopen preserve the store
Closing a durable store SHALL release the database. After the database is opened again, every view SHALL return what the same view returned before close, and the last commit's transaction time, the horizon and the number of retained versions SHALL be the same.
Verification: differential (reopen steps in generated sequences); integration (store counters, horizon and last checker).

#### Scenario: Reopen shows the same history
- **GIVEN** alice asserted at t1 and retracted at t3, and the store compacted to t2
- **WHEN** the store is closed and opened again
- **THEN** views as of t2 and as of now return what they returned before close, the horizon is t2 and the last commit is t3

### Requirement: Durable commit
When a commit returns success on a durable store, that commit SHALL survive any later crash: after the process is killed or the machine loses power, the reopened database SHALL hold it. The crash model is [[tg.md/adr/0085-crash-model-and-synchronous-durability]]: flush and FUA are honoured, and unsynced writes may persist in any subset, the last one torn.
Verification: integration (kill-and-reopen and simulated power loss). No proof: the requirement is about the operating system and disk.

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

### Requirement: Refusal leaves the files unchanged
A refused open SHALL leave the database files (main, `-wal`, `-shm`) byte for byte unchanged. A store SHALL identify the store kind from the file signature before its storage library opens the file, and the SQLite store SHALL read the header through a read-only connection.
Verification: integration (file bytes before and after each refusal).

#### Scenario: Refused SQLite database keeps its write-ahead log
- **GIVEN** a SQLite database with a doctored format version whose `-wal` file holds commits not yet checkpointed
- **WHEN** the SQLite store opens it
- **THEN** opening fails, and the main, `-wal` and `-shm` files are byte for byte unchanged

### Requirement: Base version is checked on open
When the header's base version differs from the store's, opening SHALL fail with an incompatible-base error naming the base found and the base supported, and SHALL change nothing. Reserved and shipped ids are append-only, so an earlier base is part of a later one. Per [[tg.md/adr/0072-base-version-on-disk]].
Verification: integration (a database created with an earlier base).

#### Scenario: Different base is refused
- **GIVEN** a database whose header records an earlier base version
- **WHEN** it is opened
- **THEN** opening fails with an incompatible-base error naming the base found and the base supported, and the files are unchanged

### Requirement: Derived indexes are rebuilt
When the header's index-set version is older than the store's, opening SHALL rebuild every derived index from the primary records, write the store's index-set version, and report the rebuild, before any view or write transaction opens. The rebuilt store SHALL answer every lookup and scan as a store that never needed a rebuild.
Verification: integration (a doctored index-set version and emptied index tables); differential (vector replay after the rebuild).

#### Scenario: Stale indexes are rebuilt on open
- **GIVEN** a database that replayed a vector, whose index tables were emptied and whose index-set version was changed
- **WHEN** it is opened
- **THEN** opening reports a rebuild, and every scan of the vector returns the vector's result

### Requirement: One process per database
A durable store SHALL hold an exclusive operating-system lock on its main database file from open until close, per [[tg.md/adr/0057-one-process-per-database]], so every path to that file meets the same lock. Opening a locked database, from any process and through any path, SHALL fail at once with a locked error naming the path. The lock SHALL be released on close and when the holding process ends.
Verification: integration, because locking is an operating-system facility.

#### Scenario: Second process is refused
- **GIVEN** a database open in one process
- **WHEN** a second process opens it
- **THEN** opening fails with a locked error naming the path

#### Scenario: Symlinked path is refused
- **GIVEN** a database open in one process at path p, and a symlink q to p
- **WHEN** a second process opens q, and then opens `./` followed by the relative spelling of p
- **THEN** both openings fail with a locked error

#### Scenario: Killed holder leaves no stale lock
- **GIVEN** a database open in a child process
- **WHEN** the child process is killed and the parent opens the database
- **THEN** opening succeeds

### Requirement: Reclaimed space is reused
Space that compaction frees SHALL be reused by later writes. A database's size is its main file plus its write-ahead log. Ten cycles that each assert 10,000 Atoms, retract them, commit once more and compact to the last commit, with no view held across cycles, SHALL leave a database at most twice its size after the first cycle.
Verification: integration (file sizes over the cycles). No proof: the requirement is about file size.

#### Scenario: Churn does not grow the file
- **WHEN** the assert, retract, commit and compact cycle runs ten times
- **THEN** the main file plus the write-ahead log after the tenth cycle is at most twice their size after the first

### Requirement: Long-lived views defer reuse
A view held open MAY defer reuse of freed space; the size SHALL return under the bound of Reclaimed space is reused within one cycle after the last such view is dropped. The SQLite store SHALL checkpoint after a commit or compaction when its write-ahead log exceeds 64 MiB, and SHALL truncate the log when no view is open.
Verification: integration (file sizes with a view held across cycles).

#### Scenario: Long-lived view defers reuse
- **GIVEN** a view as of now opened before the first cycle and held through five cycles
- **WHEN** the view is dropped and one more cycle runs
- **THEN** the main file plus the write-ahead log is at most twice their size after the first cycle

### Requirement: Durable stores meet the index bound
On a durable store, the Logical indexes bound of the store capability SHALL hold for the versions decoded from disk, on a database just opened as well as on one that has been in use, and on a database after compaction the bound counts only retained versions.
Verification: integration (the index-bound tests of the conformance suite, run after a close and reopen, and after compaction). The reason for no proof: the bound is about I/O cost.

#### Scenario: Reverse adjacency after reopen
- **GIVEN** a closed database of 100,000 Elements, of which 10 are Links whose object is alice
- **WHEN** it is opened and a scan asks for Links whose object is alice
- **THEN** the store reads at most 84 versions

#### Scenario: History scan after reopen
- **GIVEN** a closed database of 1,000 commits of 100 asserts each, with 10 retracts in the last commit
- **WHEN** it is opened and a history scan asks for the range of the last commit
- **THEN** it returns 110 events and the store reads at most 284 versions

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
A fault-injection test SHALL run the sequence of Crash-recovery testing over a storage layer that can fail any write or sync (I/O or disk-full), drop every unsynced write, or keep a seeded subset of them with the last torn at a sector boundary ([[tg.md/adr/0085-crash-model-and-synchronous-durability]]). It SHALL inject a fault at each write and sync in turn, then reopen and compare as Crash-recovery testing does.
Verification: integration, because faults are I/O; each run prints its seed.

#### Scenario: Fault at every write
- **WHEN** a fault-injection test fails each write and each sync of the sequence in turn
- **THEN** after each fault the reopened state equals metastrudel-ref's state after a prefix that includes every reported success

#### Scenario: Subset persistence and a torn write
- **WHEN** a fault-injection test crashes at each sync of the sequence, keeping a seeded subset of the unsynced writes and tearing the last of them
- **THEN** after each crash the reopened state equals metastrudel-ref's state after a prefix that includes every reported success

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
A durable store SHALL be opened with a retention policy: keep history for a duration, the last N commits, or both, checked at an interval, with a maximum clock skew (1 hour by default). The default keeps everything and SHALL never compact on its own. A zero duration, count, interval or skew SHALL fail opening with an invalid-retention error naming the field. Per [[tg.md/adr/0087-retention-policy]].
Verification: integration, as the policy is configuration; proof (`retention_keep_all`).

#### Scenario: Default policy never compacts
- **GIVEN** a durable store opened with the default policy, and alice asserted at t1 and retracted at t2
- **WHEN** 100 further commits are made and several check intervals pass
- **THEN** the horizon is still the minimum timestamp, and a view as of t1 shows alice

#### Scenario: Invalid policy is refused
- **WHEN** a durable store is opened at an empty path with a policy that keeps the last 0 commits
- **THEN** opening fails with an invalid-retention error naming the commit count, and no file is created

### Requirement: Retention target
A policy run's target SHALL be the earlier of the targets of the rules set, never after the last commit. The duration rule's target is the earlier of the clock reading and the last commit's time, minus the duration; the commit-count rule's is the N-th most recent commit time. The run SHALL compact to the target as an explicit compaction does, per ADR 0087.
Verification: proof (`retention_target_le_last`, `retention_keeps_window`, `retention_clock_bounded`).

#### Scenario: Duration rule
- **GIVEN** a policy that keeps 30 s of history, alice asserted at 10 s and retracted at 50 s, bob asserted at 50 s and retracted at 100 s, a last commit at 100 s, and a clock reading 105 s
- **WHEN** the policy runs
- **THEN** the horizon is 70 s, alice's version is removed and bob's is retained

#### Scenario: Commit-count rule
- **GIVEN** a policy that keeps the last 2 commits, commits at t1, t2, t3, t4 and t5, and alice retracted at t3
- **WHEN** the policy runs
- **THEN** the horizon is t4, alice's version is removed, and a view as of t4 opens

#### Scenario: Both rules keep the longer history
- **GIVEN** a policy that keeps 30 s of history and the last 2 commits, commits at 10 s, 50 s and 100 s, and a clock reading 105 s
- **WHEN** the policy runs
- **THEN** the horizon is 50 s

#### Scenario: Target never passes the last commit
- **GIVEN** a policy that keeps the last 1 commit, a last commit at 100 s, and a clock reading 500 s
- **WHEN** the policy runs
- **THEN** the horizon is 100 s and no future-horizon error is reported

#### Scenario: Clock jump does not move the duration target
- **GIVEN** a policy that keeps 30 s of history, alice retracted at 80 s, a last commit at 100 s, and a clock that jumps from 105 s to 1,000 s
- **WHEN** the policy runs at clock 1,000 s
- **THEN** the horizon is 70 s, and alice's version is retained

### Requirement: Clock far ahead skips the run
When the clock reading is after the last commit's transaction time by more than the policy's maximum clock skew, a policy run SHALL be skipped with outcome clock-ahead and remove nothing.
Verification: proof (`retention_clock_ahead_skips`); integration (a scripted clock).

#### Scenario: Clock far ahead skips the run
- **GIVEN** a policy that keeps 30 s of history and the default maximum skew of 1 hour, a last commit at 100 s, and a clock reading 100 s plus 2 hours
- **WHEN** the policy runs
- **THEN** the run is skipped with outcome clock-ahead, the horizon is unchanged and no version is removed

### Requirement: Policy compaction runs in the background
Under a policy other than the default, a durable store SHALL run the policy after each successful commit, without delaying that commit's return, and once every check interval of elapsed wall-clock time, measured by the timer the store is opened with and never by the store clock, from open until close. Close SHALL stop the policy, waiting for a run in progress. Explicit compaction SHALL stay available.
Verification: integration (a scripted clock and timer), because scheduling is about threads.

#### Scenario: Commit triggers a run
- **GIVEN** a policy that keeps the last 1 commit, and alice retracted at t2
- **WHEN** a commit is made at t3
- **THEN** the commit returns before the run, and once the next run completes the horizon is t3 and alice's version is removed

#### Scenario: Interval retries a skipped run without commits
- **GIVEN** a policy that keeps 30 s of history, alice retracted at 50 s, a last commit at 100 s whose run was skipped because a write transaction was open, and that write transaction then dropped
- **WHEN** the timer passes one check interval with no commit
- **THEN** a run sets the horizon to 70 s and alice's version is removed

#### Scenario: Store clock does not drive the interval
- **GIVEN** a policy with a check interval of 60 s, and a timer that has not advanced
- **WHEN** the store clock jumps forward by one hour
- **THEN** no run starts until the timer passes 60 s

#### Scenario: Explicit compaction beside a policy
- **GIVEN** a policy that keeps the last 100 commits, and five commits at t1 to t5
- **WHEN** the store is explicitly compacted to t3 and the policy then runs
- **THEN** the horizon is t3 after both, because the policy's target is the minimum timestamp and the horizon never decreases

### Requirement: Policy compaction yields to the writer
A policy run SHALL NOT start while a write transaction is open; it SHALL be skipped and run again at its next trigger. A write transaction or explicit compaction requested while a policy run holds the writer SHALL wait for the current batch, never failing with a write-busy error. Open views SHALL clamp a policy run as they clamp any compaction. Per [[tg.md/adr/0087-retention-policy]].
Verification: integration (a run held mid-way by the fault layer's sync gate).

#### Scenario: Open writer defers the run
- **GIVEN** a policy whose target is t4, and a write transaction open
- **WHEN** a check interval passes
- **THEN** the run is skipped, the horizon does not change, and the write transaction commits normally

#### Scenario: Writer waits for a running policy compaction
- **GIVEN** a policy run whose sync is held back by the storage layer
- **WHEN** a write transaction is requested, and the sync is then released
- **THEN** the request waits, and opens after the run's batch has finished, with no write-busy error

#### Scenario: Open view holds the policy back
- **GIVEN** a policy that keeps the last 1 commit, a view open as of t2, and a last commit at t5
- **WHEN** the policy runs
- **THEN** the horizon is t2, and the open view returns what it returned before

### Requirement: Policy runs are batched
A policy run SHALL compact in batches to rising horizons, each one compaction that removes at most 10,000 versions, and between batches SHALL hand the writer to a waiting writer before it continues. The batches together SHALL leave the store as one compaction to the run's target does.
Verification: proof (`compact_compose`); integration (a held sync gate).

#### Scenario: Writer waits for one batch only
- **GIVEN** a policy run whose target removes 25,000 versions, and whose first batch's sync is held back by the storage layer
- **WHEN** a write transaction is requested and the sync is then released
- **THEN** the request opens after the first batch, before the run's last batch, and once the run completes the horizon is the run's target

### Requirement: Policy runs are idempotent and survive crashes
A policy run with no new commit and the same clock reading as the run before it SHALL remove nothing. Each run SHALL be durable and atomic as Durable compaction states; after a crash the store goes on under the policy it is reopened with. A fault with applied state unknown SHALL poison the store and stop the policy; one with applied state no SHALL fail only that run.
Verification: proof (`compact_idem`); integration (kill and fault injection).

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
- **THEN** the run fails with a storage error whose applied state is unknown, no later run starts, and the next write transaction fails with a poisoned error

#### Scenario: Disk full stops one run only
- **GIVEN** a storage layer that fails the next page write of a policy run with a disk-full error
- **WHEN** the run fails, the fault is cleared and the next trigger fires
- **THEN** the store is not poisoned, and the next run reaches the target

### Requirement: Retention is reported
A durable store's retention status (`retention_status()`, never the planner statistics) SHALL report the policy, the horizon, and for the last policy run its clock reading, target, horizon reached, versions removed and outcome: compacted, skipped for an open writer, skipped for clock ahead, held back by an open view, or failed with its error.
Verification: integration, because the status is store state outside the Lean model.

#### Scenario: Held-back run is reported
- **GIVEN** a policy that keeps the last 1 commit, a view open as of t2, and a last commit at t5
- **WHEN** the policy runs and the retention status is read
- **THEN** they report target t5, horizon reached t2 and the outcome held back by an open view

#### Scenario: Skipped run is reported
- **GIVEN** a write transaction open when a check interval passes
- **WHEN** the retention status is read
- **THEN** the last run's outcome is skipped because a write transaction was open, with no version removed

### Requirement: Explicit base upgrade
A durable store SHALL offer `upgrade_base(path, clock, hash)`, the only explicit upgrade in v1. When the database's base is one of the store's earlier bases, it SHALL commit, in one commit, every reserved Element of the store's base that the database lacks, and write the store's base version in the same storage transaction. An unknown base SHALL fail with an incompatible-base error and change nothing.
Verification: integration (a database created with an earlier base).

#### Scenario: Upgrade seeds the missing reserved Elements
- **GIVEN** a database created with an earlier base that lacks one shipped vocabulary, and a last commit at t5
- **WHEN** `upgrade_base` runs, and the store is then opened
- **THEN** opening succeeds, a view as of now shows every Element of the store's base, a view as of t5 does not show the new ones, and the upgrade commit's transaction time is after t5

#### Scenario: Unknown base cannot be upgraded
- **GIVEN** a database whose base version is not one of the store's bases
- **WHEN** `upgrade_base` runs
- **THEN** it fails with an incompatible-base error, and the database files are unchanged

### Requirement: Corruption is detected
A durable store SHALL detect a corrupt version record on decode, by its CRC32C, by decoding, and by re-hashing a content id, and SHALL report a corrupt-version error, per [[tg.md/adr/0086-corruption-detection-and-recovery]]. It SHALL NOT poison the store: views that do not read the record keep answering, and every commit and compaction SHALL fail with that error while the record is retained.
Verification: integration (records doctored on disk).

#### Scenario: Corrupt record blocks commits but not other reads
- **GIVEN** a durable store in which alice's record fails its checksum
- **WHEN** bob is looked up, and then a commit that asserts carol is made
- **THEN** the lookup returns bob, the commit fails with a corrupt-version error naming alice's id, and the store is not poisoned

### Requirement: Offline verification
A durable store SHALL offer `verify` on a database no process has open, taking its lock. It SHALL check the header, every record's checksum, decode and content id, that index entries and primary records agree both ways, and that the retained versions are well-formed, and SHALL report each problem.
Verification: integration (doctored records and index entries), because the operation is about files.

#### Scenario: Verify finds a stale index entry
- **GIVEN** a closed database with one by-object index entry that names no primary record
- **WHEN** `verify` runs, then `rebuild_indexes`, then `verify` again
- **THEN** the first `verify` reports the entry, and the second reports no problem

### Requirement: Offline recovery
A durable store SHALL offer, on a database no process has open, `rebuild_indexes`, which rebuilds every derived index from the primary records, and `export_retained(out)`, which copies every retained version whose record verifies into a new database at `out`, with the same header fields, horizon and last commit time, and reports every record it skipped.
Verification: integration (doctored records), because the operations are about files.

#### Scenario: Export salvages intact versions
- **GIVEN** a closed database in which bob's record fails its checksum
- **WHEN** `export_retained` runs to a new path
- **THEN** it reports bob's record as skipped, and the new database holds every other retained version with the same horizon and last commit time

### Requirement: Open views are bounded
A durable store MAY bound the number of views open at once. When it does, opening a view beyond the bound SHALL fail at once with a readers-exhausted error naming the bound, and SHALL NOT block. The SQLite store SHALL open reader connections on demand up to 64 by default, configurable at open.
Verification: integration, because the requirement is about connections.

#### Scenario: Reader pool exhausted
- **GIVEN** a SQLite store opened with at most 2 reader connections, and two views open
- **WHEN** a third view is opened
- **THEN** opening fails at once with a readers-exhausted error naming 2, and succeeds once one of the views is dropped

### Requirement: Last checker survives reopen
A durable store SHALL record the checker name of each commit's result as the database's last checker, in the same storage transaction as the commit, and after reopen SHALL report it, and the store identity fixed at create, unchanged, per [[tg.md/adr/0080-checker-lifetime-per-store]]. A database with no commit since it was created SHALL report the last checker as unknown.
Verification: integration (reopen), because the requirement is about files.

#### Scenario: Last checker after reopen
- **GIVEN** a durable store whose last commit was made by a checker named `none`
- **WHEN** the store is closed and opened again
- **THEN** it reports the last checker as `none` and the same store identity as before close, and a later commit by the FastChecker judges every closed Context, Signature and refinement

#### Scenario: New database has no last checker
- **WHEN** a durable store is created
- **THEN** it reports the last checker as unknown

### Requirement: Store identities are drawn at random
A durable store SHALL draw its store identity at random when the database is created, so that databases created by different processes differ, and no database shares an identity with an in-memory store ([[tg.md/adr/0080-checker-lifetime-per-store]]).
Verification: integration.

#### Scenario: Identity is not a process counter
- **WHEN** a database is the first one its process creates
- **THEN** its store identity is at least 2^62, which no in-memory store's is
