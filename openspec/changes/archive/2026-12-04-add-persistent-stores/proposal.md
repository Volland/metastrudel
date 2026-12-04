# Proposal

## Why

Milestone **M5 Persistence** (`docs/predesign.md` §11): `metastrudel-store-redb` and `metastrudel-store-sqlite` pass the conformance suite, and compaction. Until now every Metastrudel store forgets everything when its process ends. M0 deferred durability on purpose: the store requirement "Durability is declared" says that "durable stores (M5) add their crash requirements then", and "Retraction never deletes" left physical removal "to a separate compaction process, outside this contract".

Both promises are due. A durable store has to say exactly what a successful commit guarantees across a crash, how it refuses a database it does not understand, and how two processes are kept from writing one database. Compaction has to remove history without breaking the bitemporal promise that a past as-of read is stable ([[tg.md/adr/0023-bitemporal-time-model]]) or the kernel rules that read retracted versions.

## What Changes

- **ADRs 0055–0059** (`tg.md/adr/`, status `accepted`, with round-3 amendment notes) and **ADRs 0072, 0085, 0086, 0087** (status `proposed`):
  - [[tg.md/adr/0055-compaction-horizon]]: compaction removes exactly the versions whose transaction interval ended before a horizon; views below the horizon are refused; the horizon is clamped by open views, and opening a view registers before it re-checks the horizon, so it cannot race with compaction.
  - [[tg.md/adr/0056-kernel-judges-retained-history]]: after compaction the kernel judges only retained versions, so `no-update`, `id-collision` and `key-mark` forget removed history.
  - [[tg.md/adr/0057-one-process-per-database]]: a durable store holds an exclusive operating-system lock on its main database file while it is open, and refuses network file systems it detects.
  - [[tg.md/adr/0058-store-reads-are-fallible]]: `ReadView` and the kernel's input read return `Result`, and a stream yields results then at most one error; a storage fault after the first sync (`applied: Unknown`) poisons the store until reopen, and one before it (`applied: No`) does not.
  - [[tg.md/adr/0059-on-disk-format-versioning]]: a database keeps each version's canonical storage bytes with a CRC32C, records a format header that open checks, rebuilds derived indexes when the index-set version is older, and refuses a newer one.
  - [[tg.md/adr/0072-base-version-on-disk]]: the header records the base version (prelude and shipped vocabularies); open refuses a mismatch, and `upgrade_base` is the only explicit upgrade.
  - [[tg.md/adr/0085-crash-model-and-synchronous-durability]]: the crash model, durability when `commit` returns, and atomic create.
  - [[tg.md/adr/0086-corruption-detection-and-recovery]]: per-record checksums, `Corrupt` does not poison, and `verify`, `rebuild_indexes` and `export_retained` recover offline.
  - [[tg.md/adr/0087-retention-policy]] (split out of 0055): the retention policy, measured from the last commit and skipped when the clock is far ahead; writers wait for one batch of a run.
- **Store contract** (`metastrudel-core::store`):
  - `Store` gains `compact(horizon) -> Result<Compaction, StoreError>` and `horizon()`. `Compaction` reports the horizon reached and the versions removed.
  - `ReadView::get`, `WriteTx::get` and `WriteTx::snapshot` return `Result<_, StoreError>`; M3's streaming `Scan` is already `Iterator<Item = Result<Element, StoreError>>` (results, then at most one error), and the durable stores are the first to yield errors.
  - `StoreError` gains `CompactedView { asked, horizon }`, `FutureHorizon { asked, last }`, `Storage { op, cause, applied: No | Unknown }`, `Corrupt { id, tx_start }`, `Poisoned` and `ReadersExhausted { max }`. `CommitError` gains `Storage`.
  - A new trait `OpenDurable: Store` with `open(path, clock, hash) -> Result<(Self, OpenReport), OpenError>`, `open_with(path, clock, hash, options)`, `apply_retention() -> Result<RetentionRun, StoreError>`, `retention_status()`, `last_checker()`, `close(self) -> Result<(), StoreError>`, and the offline operations `upgrade_base`, `verify`, `rebuild_indexes` and `export_retained`. `OpenError` covers `Locked`, `Incompatible { field, found, supported }`, `IncompatibleBase { found, supported }`, `IncompleteCreate { path }`, `NetworkFileSystem { path, fs }`, `InvalidRetention { field }`, `Io` and `Corrupt`. `OpenReport` says whether the database was created, whether indexes were rebuilt, and whether the storage library recovered from a crash (`recovered`).
  - M3's store requirements (streaming scans, history scans, the transaction-time index, `Stats`) are implemented in the redb and SQLite stores (design D12); history scans register in the view registry.
- **Retention policy** (design D11, [[tg.md/adr/0087-retention-policy]]): a durable store is opened with a policy that keeps history for a duration, the last N commits, or both, checked at an interval of elapsed wall-clock time. The default keeps everything, so nothing is removed unless a policy is configured. A background task computes a target (the duration measured back from the earlier of the clock and the last commit, never after the last commit, never lowering the horizon; skipped as clock-ahead when the clock is more than the maximum skew past the last commit) and calls the same compaction as `compact(horizon)`, which stays public, in batches of at most 10,000 versions; it skips while a write transaction is open, makes writers wait for at most one batch rather than fail, is clamped by open views, and reports each run through `retention_status()`, never through the planner `Stats`.
- **Lean** (`lean/Metastrudel/`):
  - New `Compaction.lean`: `retained`, `compact`, and `Db` (graph and horizon, starting at `Timestamp.min`) with `Db.compact`, `Db.view`, `Db.Inv` and `Db.compactClamped`; `Retention`, `Retention.target` and `Db.retain`. `Graph.lean`, `commit` and every M0 theorem are unchanged.
  - `metastrudel-ref` learns `compact`, `retain` and `reopen` steps (the last is a no-op for the reference) and the compacted-view and future-horizon errors.
- **New crates**:
  - `metastrudel-store-redb` (depends on `metastrudel-core` and `redb`).
  - `metastrudel-store-sqlite` (depends on `metastrudel-core` and `rusqlite` with bundled SQLite).
  - The in-memory store implements compaction and the view registry.
- **Conformance suite**: compaction tests in `run_all` for every store; a new `run_all_durable(fixture)` entry point for stores that declare durability (reopen, crash, format, lock, corruption, fault-injection tests); `run_all` fails when handed a durable store. A kill-and-reopen harness and a fault-injecting storage layer contract (`FaultPlan`, with subset persistence, torn writes and disk-full errors) live in the conformance crate.
- **Test vectors**: compaction, reopen and retain steps. Vector files that contain any of them declare format version 3 (format 2 is `add-typing`'s and `add-query-engine`'s, both landed before this change); the harness accepts every known format and still fails on an unknown one.
- **Out of scope:** compaction triggered by file size or version count; a retention policy for the in-memory store; an archive of compacted history; reader processes beside the owning process; network file systems (refused when detected); encryption at rest; online backup; a format upgrade (none in v1; `upgrade_base` upgrades the base version only); a disk-space headroom reserve; the engine configuration section `[store]` (`metastrudel-engine` is created by `add-reasoning`, M4, which lands after this change; that section only passes the policy through). Bounding the cost of commit on a large database (the kernel reads all retained versions per commit) is an open question in design.md.

**Milestone and ADRs realised:** M5. [[tg.md/adr/0008-immutable-elements]] (history is only removed by compaction, never by retract), [[tg.md/adr/0023-bitemporal-time-model]] (stable past views), [[tg.md/adr/0025-identity-and-storage-encodings]] (canonical storage bytes are the store API), [[tg.md/adr/0026-store-isolation]] (one writer), and the new ADRs 0055–0059, 0072 and 0085–0087. ADR 0080 (`add-typing`'s checker lifetime) is realised here for durable stores, which persist the last checker.

**Departures from accepted ADRs**, each with its amending ADR in this change:

| Accepted ADR | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0023-bitemporal-time-model]] | views below the compaction horizon are refused, like views after the last commit | [[tg.md/adr/0055-compaction-horizon]] |
| [[tg.md/adr/0026-store-isolation]] | compaction takes the writer and is clamped by open views; the single writer is enforced across processes; reads may fail and faults poison writes; a writer waits for a policy run instead of failing | [[tg.md/adr/0055-compaction-horizon]], [[tg.md/adr/0057-one-process-per-database]], [[tg.md/adr/0058-store-reads-are-fallible]], [[tg.md/adr/0087-retention-policy]] |
| [[tg.md/adr/0018-versions-and-reassertion]] | a new version agrees with every *retained* earlier version | [[tg.md/adr/0056-kernel-judges-retained-history]] |
| [[tg.md/adr/0034-key-marks-are-permanent-and-complete]] | marks are frozen while the type has a *retained* instance | [[tg.md/adr/0056-kernel-judges-retained-history]] |
| [[tg.md/adr/0020-identifier-space]] | collisions are detected against retained versions | [[tg.md/adr/0056-kernel-judges-retained-history]] |
| [[tg.md/adr/0025-identity-and-storage-encodings]] | durable stores keep the canonical bytes, with a checksum, as their primary record; format, index-set and base versions | [[tg.md/adr/0059-on-disk-format-versioning]], [[tg.md/adr/0072-base-version-on-disk]], [[tg.md/adr/0086-corruption-detection-and-recovery]] |

**Lean theorems this change states**, all to be proved in this change with no new `sorry` (the baseline stays at its value when the change starts):

| Theorem | Law |
|---|---|
| `compact_removes_exactly` | a version is in `compact h g` exactly when it is in `g` and its transaction end is open or not before h |
| `compact_visible` | for an as-of whose transaction time is at least h, `compact h g` and `g` show the same versions |
| `compact_idem`, `compact_compose` | compacting twice to h is compacting once; to h₁ then h₂ is compacting to `max h₁ h₂` |
| `compact_closed` | in a well-formed graph, every id a retained version names has a retained version |
| `compact_preserves_wf` | compacting a well-formed graph gives a well-formed graph |
| `compact_commit_accepts` | a delta accepted on `g` is accepted on `compact h g` with the same result, and the graphs after commit agree up to compaction |
| `compact_violations_agree` | for every rule other than `no-update`, `id-collision` and `key-mark`, the violation sets on `g` and `compact h g` are equal |
| `compact_lastTx` | compacting to a horizon at or before the last commit keeps the graph's last transaction time |
| `Db.compact_horizon_mono`, `Db.inv_preserved`, `Db.inv_commit` | on `Db`, the horizon never decreases, and `horizon ≤ lastTx`, well-formedness and "the graph is compacted to its horizon" are kept by compaction and commit |
| `Db.view_compact`, `Db.view_refused` | on `Db`, a view at or above the new horizon is unchanged by compaction; a view below the horizon is refused |
| `Db.clamp_keeps_views` | compaction clamped by registered view times never passes them, and keeps their views |
| `retention_target_le_last` | a policy's target is never after the last commit's transaction time, so a policy run never fails with a future horizon |
| `retention_clock_bounded` | with only a duration rule, the target is at most the last commit minus the duration, whatever the clock reads |
| `retention_clock_ahead_skips` | when the clock is more than the maximum skew past the last commit, a run changes nothing |
| `retention_keep_all` | under the default policy a run leaves the store unchanged and removes nothing |
| `retention_keeps_window` | a policy run retains every version that is live or ended within the policy's duration or at or after its N-th newest commit |

## Capabilities

### New Capabilities

- `persistence`: durable stores. It covers the redb and SQLite stores, canonical version bytes on disk, opening (atomically created), closing and reopening a database, durable commit under a stated crash model and crash atomicity, visibility only once durable, durable compaction, the retention policy and background compaction, the on-disk format header with its base version, refusal of incompatible databases, the explicit base upgrade, derived-index rebuild, corruption detection and offline recovery, one process per database, bounded open views, reuse of reclaimed space, the index bound on disk, the last checker across reopen, the durable conformance suite, crash-recovery and fault-injection testing, and differential testing with reopen and compaction.

### Modified Capabilities

- `store`: adds compaction (horizon, what it removes, views bounded by the horizon, views preserved above it, idempotence, well-formedness, commits after compaction, clamping by open views, race-free view opening, atomicity), fallible reads and streams, and poisoning on storage faults whose outcome is unknown; modifies Transaction time, Durability is declared, Retraction never deletes and Store conformance suite.

## Impact

- **New code:** `crates/metastrudel-store-redb`, `crates/metastrudel-store-sqlite`, `lean/Metastrudel/Compaction.lean`; changes in `metastrudel-core` (`store.rs` and a new `store/compaction.rs` holding `retained` and `retention_target`, `kernel.rs`), `metastrudel-query` (already consumes fallible scans since M3; task 4.1 checks), `metastrudel-store-mem`, `metastrudel-store-conformance` (new `durable.rs`, `crash.rs`), `metastrudel-ref-bridge`, `Metastrudel/Ref.lean`, `Metastrudel/Json.lean`, and `testvectors/`. `Metastrudel/Graph.lean` is not changed (task 2.1 checks that its diff is empty).
- **New dependencies:** Rust `redb` (2.x), `rusqlite` (with `bundled`), `fs4` (advisory file locks), `crc32c`, `tempfile` (dev), `loom` and `stateright` (dev). Lean: none.
- **Callers of `ReadView`:** every caller propagates `Result`. This includes `metastrudel-core::kernel`, the conformance suite, and the query engine of `add-query-engine` (M3), which lands before this change. Order: M0 → M1 → M2 → M3 → M5 → M4 → M6.
- **Docs and graph sections touched** (from `tg search`):
  - `[[decisions#Decisions#In-memory store concurrency]]` gains the view registry and compaction under the writer lock.
  - `[[concept-model#Concept model#Assert and retract]]` states that only compaction removes versions.
  - `[[kernel-invariants]]` `key-mark`, `no-update` and `id-collision`: "any version" is read as "any retained version" (a note citing ADR 0056, no rule change).
  - `CONTEXT.md` already holds the terms in Glossary additions below; the final review pass adds view registry, poisoned, policy run, index set, base version and the Counters/Stats distinction.
  - `docs/predesign.md` §8.1 and §8.4 are marked as history where the persistence spec covers them.
- **Decisions and constraints binding the area** (`tg cypher` over `motivated_by` and `constrains`): [[tg.md/adr/0026-store-isolation]], [[tg.md/adr/0033-violation-model-and-post-delta-view]], [[tg.md/adr/0027-proof-first-and-source-precedence]] (proof-first: compaction laws are proved; crash requirements are integration tests because they are I/O), and the crate dependency rule (store crates depend only on `metastrudel-core`).
- **Requirements added:**
  - Round 3: `[[openspec:persistence#Creating a database is atomic]]`, `#Refusal leaves the files unchanged`, `#Base version is checked on open`, `#Explicit base upgrade`, `#Long-lived views defer reuse`, `#Clock far ahead skips the run`, `#Policy runs are batched`, `#Corruption is detected`, `#Offline verification`, `#Offline recovery`, `#Open views are bounded`, `#Last checker survives reopen`; `[[openspec:store#Opening a view does not race with compaction]]`, `#Scans end at the first fault`, `#Faults before the sync do not poison`.
  - `[[openspec:persistence#Redb store]]`, `#SQLite store`, `#Canonical version bytes on disk`, `#Opening a database`, `#Open cost does not grow with the database`, `#Close and reopen preserve the store`, `#Durable commit`, `#No partial commit after a crash`, `#Commits are visible only once durable`, `#Abandoned and failed commits leave nothing on disk`, `#Durable compaction`, `#On-disk format header`, `#Incompatible databases are refused`, `#Derived indexes are rebuilt`, `#One process per database`, `#Reclaimed space is reused`, `#Durable stores meet the index bound`, `#Durable conformance suite`, `#Crash-recovery testing`, `#Fault-injection testing`, `#Durable stores follow the store contract`, `#Differential testing with reopen and compaction`, `#Retention policy`, `#Retention target`, `#Policy compaction runs in the background`, `#Policy compaction yields to the writer`, `#Policy runs are idempotent and survive crashes`, `#Retention is reported`.
  - `[[openspec:store#Compaction horizon]]`, `#Compaction removes closed history`, `#Views are bounded by the compaction horizon`, `#Compaction preserves views at or above the horizon`, `#Compaction is idempotent`, `#Compaction keeps the graph well-formed`, `#Commits after compaction`, `#Compaction is clamped by open views`, `#Compaction is atomic`, `#Reads report storage faults`, `#Storage faults stop writes`.
- **Requirements modified:** `[[openspec:store#Transaction time]]`, `[[openspec:store#Durability is declared]]`, `[[openspec:store#Retraction never deletes]]`, `[[openspec:store#Store conformance suite]]`.
- **For other milestones:** M3's store requirements (streaming scans, history scans, the transaction-time index, `Stats`) are implemented in the redb and SQLite stores by this change (task group 11, design D12). A store requirement that a change after this one adds is implemented in all three stores in that change (`[[openspec:persistence#Durable stores follow the store contract]]`). A new logical index is an index-set version bump, absorbed by a rebuild on open, not a format change; a change that grows the prelude or a shipped vocabulary changes the base version, and existing databases need `upgrade_base`. M4 and M6 build on fallible reads and on the persisted last checker (ADR 0080).

## Glossary additions

These six terms are already in `CONTEXT.md` under "Change over time" (task 1.3 checks them). The round-3 review adds the terms below them, and changes the wording of **Database** and **Retention policy**; the final review pass writes those edits into `CONTEXT.md`.

**Compaction**:
The one operation that removes **Versions**: it removes every version whose transaction interval ended before the **Horizon** it is given. It is not a commit and takes no transaction time.
_Avoid_: garbage collection, GC, vacuum, purge, delete

**Horizon**:
The transaction time below which a store has compacted its history. It never decreases. A view below the horizon is refused; every view at or after it answers as if no compaction had happened.
_Avoid_: cutoff, watermark, retention point

**Retained version**:
A **Version** that compaction has not removed: one that is **Live**, or whose transaction interval ends at or after the **Horizon**. The kernel judges commits against retained versions only.
_Avoid_: surviving version, kept row

**Durable store**:
A store whose successful commits survive a crash (the process being killed, or the machine losing power). The redb and SQLite stores are durable; the in-memory store is not.
_Avoid_: persistent store, disk store, database (for the store)

**Database**:
The files at one path that a **Durable store** opens (for SQLite, the main file and its `-wal` and `-shm` files): a format header, one checksummed record per retained version, and derived indexes. One process opens a database at a time. In the product sense, Metastrudel is "a database"; in the persistence capability the word always means these files.
_Avoid_: db file, data directory, store (for the files)

**Retention policy**:
The rule a **Durable store** is opened with that decides how much history to keep: a duration before the last commit, a number of recent commits, or both. A background task turns it into a **Horizon** and runs **Compaction** to it in **Policy runs**. The default keeps everything.
_Avoid_: TTL, retention period, auto-vacuum, GC schedule

**View registry**:
The store's count of open views by transaction time, including running history scans by the start of their range. **Compaction** never moves the **Horizon** past a registered time, and a view registers before it checks the horizon.
_Avoid_: reader table, snapshot list

**Policy run**:
One run of a **Retention policy**: it computes a target and compacts to it in batches, or is skipped (a write transaction is open, or the clock is ahead).
_Avoid_: GC cycle, vacuum pass

**Poisoned**:
The state of a **Durable store** after a storage fault whose effect on disk is unknown: every later write transaction, commit and compaction fails until the store is reopened, while views keep answering.
_Avoid_: broken, read-only mode, failed state

**Index set**:
The version number of the derived indexes a **Database** holds. An older index set is rebuilt on open; a newer one is refused.
_Avoid_: index version, schema version

**Base version**:
The hash of the prelude and shipped-vocabulary tables that a **Database** was seeded with, recorded in its header. A different base is refused on open until `upgrade_base` seeds the missing reserved Elements.
_Avoid_: prelude version, schema version

**Counters**:
A store's running counts (`versions`, `versions_touched`) and, for a **Durable store**, its retention status, read by tests and operators. Not the **Planner statistics**.
_Avoid_: stats (for the counters), metrics

**Planner statistics**:
What a read view tells the query planner (`Stats`: `versions`, `estimate`, `distinct`), advisory upper bounds that read no version. Introduced by `add-query-engine`; retention and counts read by operators are **Counters**, never planner statistics.
_Avoid_: store statistics, counters (for these)
