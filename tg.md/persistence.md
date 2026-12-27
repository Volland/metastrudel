---
type: [Concept, Decision]
openspec: [persistence, store]
---
# Persistence

How Metastrudel keeps a graph on disk: durable stores, the database file, compaction and the horizon, the view registry, the crash model, corruption recovery, the base version and the retention policy.

## Durable stores

A durable store is a store whose accepted commits survive a crash: `kernel::commit` returns only after the storage transaction is synced. Two exist, on redb and on SQLite, beside the in-memory store.

- decided_by:: [[tg.md/adr/0085-crash-model-and-synchronous-durability]] {aspect: "durable when commit returns"}
- decided_by:: [[tg.md/adr/0058-store-reads-are-fallible]] {aspect: "reads and scans return StoreError"}

Both follow the store contract of the in-memory store and pass the same conformance suite, plus the durable suite (`run_all_durable`) with its fault layer and kill harness. A store fault is classified by whether the commit's first sync happened: `Applied::No` before it, `Applied::Unknown` after it, which poisons the store until it is reopened. What the two have in common and touches neither storage library is in `metastrudel-store-kv` ([[decisions#Decisions#Durable stores share what does not touch their storage]]).

## The database file

One database is one file (plus SQLite's `-wal` and `-shm`) holding a header, a primary table of canonical version bytes with a CRC32C each, and derived indexes that can always be rebuilt from it.

- decided_by:: [[tg.md/adr/0059-on-disk-format-versioning]] {aspect: "header fields and index set"}
- decided_by:: [[tg.md/adr/0057-one-process-per-database]] {aspect: "exclusive open"}

Open reads the file signature, then only the header, and refuses a database of another kind, format, hash, base or a newer index set before writing anything. An older index set rebuilds the derived tables. One process holds a database at a time through a `flock` on the main file, so symlinks and other spellings of the path reach the same lock; network file systems are refused. On macOS, where that `flock` would block SQLite's own locks, the SQLite store locks a `.metastrudel-<dev>-<inode>.lock` file beside the database instead, named by the main file's device and inode ([[decisions#Decisions#Exclusive open locks the database file]]). Creating a database is atomic: it is built under a temporary name and renamed into place.

## Compaction and the horizon

Compaction removes every version closed at or before a horizon h and moves the store's horizon to h; views and history scans before the horizon are refused with a compacted-view error.

- decided_by:: [[tg.md/adr/0055-compaction-horizon]] {aspect: "the horizon and refused views"}
- decided_by:: [[tg.md/adr/0056-kernel-judges-retained-history]] {aspect: "the kernel reads retained versions only"}

Compaction finds the versions it removes by their end in `by_tx`, from the old horizon on, and reads no others. Only compaction removes versions; assert and retract only add and close them. The kernel's rules that speak of any version mean any retained version, so a commit after compaction is judged as it would have been before.

## The view registry

Views and history scans register their time before they check the horizon, and compaction publishes a pending horizon before it reads the least registered time, so neither can miss the other.

- decided_by:: [[tg.md/adr/0055-compaction-horizon]] {aspect: "compaction clamped by open views"}

A view below a running compaction's target waits for it and is then served or refused; a view at or above the target never waits. A `loom` model and a `stateright` model in `metastrudel-store-mem` check the protocol.

## The crash model

A crash may lose any write not yet synced, keep a subset of them, or tear the last one at a sector boundary; after reopening, the database holds the state after a prefix of the commits that includes every acknowledged one.

- decided_by:: [[tg.md/adr/0085-crash-model-and-synchronous-durability]] {aspect: "crash model"}

The fault layer of each store simulates exactly these losses, and the kill harness kills a child process at random moments of a scripted sequence of commits and compactions and checks the prefix property on reopen.

## Corruption recovery

Every decoded record checks its CRC32C; a record that fails is a `Corrupt` error naming its id, which fails the reads, commits and compactions that meet it and never poisons the store.

- decided_by:: [[tg.md/adr/0086-corruption-detection-and-recovery]] {aspect: "detect on decode, repair offline"}
- decided_by:: [[tg.md/adr/0092-commits-read-what-they-judge]] {aspect: "a commit fails only on corruption it reads"}

A corrupt record that no commit reads goes unnoticed until `verify` runs. Repair is offline: `verify` reports corrupt records, index entries out of step with the primary records, and well-formedness failures; `rebuild_indexes` recomputes the derived tables; `export_retained` copies every retained version that verifies into a new database and reports what it skipped. The new database takes the source's horizon before its indexes are rebuilt, so they hold no commit time below it.

## The base version

The header records the base version, the hash of the prelude and shipped-vocabulary tables, and open refuses any other base.

- decided_by:: [[tg.md/adr/0072-base-version-on-disk]] {aspect: "base version on disk"}

The binary knows its base versions oldest first, each a prefix of the append-only base tables. `upgrade_base` accepts an earlier one and commits the missing reserved Elements in one commit after the last, so views before the upgrade do not see them; an unknown base is refused and the files stay unchanged.

## The retention policy

A durable store may be opened with a retention policy that compacts in the background: keep history for a duration, for a number of commits, or both, whichever keeps more.

- decided_by:: [[tg.md/adr/0087-retention-policy]] {aspect: retention}

The duration rule measures back from the earlier of the clock reading and the last commit, so a clock jump forward does not move the target; the commit-count rule takes the N-th newest commit time; the target never passes the last commit. A clock far ahead of the last commit skips the run. A policy thread runs after each commit and on an interval of the store's `Timer`, and sleeps in between. It takes the writer slot only when free, removes versions in batches, and hands the slot to a waiting writer between batches, so a writer waits for one batch at most. An open view holds the run back to its time. Runs are idempotent and survive crashes. `retention_status()` reports the policy, the horizon, the last run with its outcome (compacted, skipped while a writer was open, skipped for a clock ahead, held back by a view, failed) and the number of finished runs; the default policy keeps everything and never runs.

## Differential testing with maintenance steps

Format 3 vectors put `compact`, `reopen` and `retain` steps between commits; the Rust replayer runs them on every store, and generated cases compare each store with `metastrudel-ref` after every step.

- decided_by:: [[tg.md/adr/0055-compaction-horizon]] {aspect: "reads through the horizon"}
- decided_by:: [[tg.md/adr/0087-retention-policy]] {aspect: "retain steps"}

Every read of a replay goes through the horizon: below it a view answers `compacted-view`. The generator of `metastrudel-ref-bridge` (`diff.rs`) adds compactions at commit times seen so far or past the last commit, reopens, and policy runs; the durable stores reopen for real and run `apply_retention` under the step's policy. A divergence prints its shrunk case as a format 3 vector, which `cargo xtask save-vector` writes under `testvectors/v3/regressions/`. The retain differential found that the redb store skipped the clock check for the keep-all policy; every policy now checks the clock first, as `Db.retain` does. A test with a store that forgets its horizon on reopen shows that the divergence is captured; its vector, cut down to lookups, is kept as `testvectors/v3/regressions/horizon-forgotten-on-reopen.json`, which every store replays.

The `Store conformance` CI job runs `scripts/store-conformance.sh` for each store on Linux and macOS: `run_all` and the query conformance suite on the in-memory store, and `run_all_durable` with and without the fault layer on redb and SQLite, which also run the query conformance suite through `run_all_with(make)`, a fresh database per test (task 11.4).

## Commit cost

A data commit costs what its delta reaches, not what the store holds. Only a commit that changes the schema, or runs under a Checker that needs it, reads every retained version.

- decided_by:: [[tg.md/adr/0092-commits-read-what-they-judge]] {aspect: "what a commit reads"}

The benchmark of add-persistent-stores 9.4 (`cargo bench --bench store`) measures it. On one laptop, a one-Atom commit takes 0.12 ms in memory at 10,000 and at 100,000 Elements, 5.0 and 5.8 ms on redb, and 19 and 21 ms on SQLite. Reading the whole store, it took 89, 140 and 104 ms at 100,000 (2026-12-27). Opening takes 15 to 19 ms on redb and under 1 ms on SQLite at both sizes, because open does not scan.
