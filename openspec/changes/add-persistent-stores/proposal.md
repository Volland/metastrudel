# Proposal

## Why

Milestone **M5 Persistence** (`docs/predesign.md` §11): `metastrudel-store-redb` and `metastrudel-store-sqlite` pass the conformance suite, and compaction. Until now every Metastrudel store forgets everything when its process ends. M0 deferred durability on purpose: the store requirement "Durability is declared" says that "durable stores (M5) add their crash requirements then", and "Retraction never deletes" left physical removal "to a separate compaction process, outside this contract".

Both promises are due. A durable store has to say exactly what a successful commit guarantees across a crash, how it refuses a database it does not understand, and how two processes are kept from writing one database. Compaction has to remove history without breaking the bitemporal promise that a past as-of read is stable ([[tg.md/adr/0023-bitemporal-time-model]]) or the kernel rules that read retracted versions.

## What Changes

- **ADRs 0055–0059** (`tg.md/adr/`, status `accepted`):
  - [[tg.md/adr/0055-compaction-horizon]]: compaction removes exactly the versions whose transaction interval ended before a horizon; views below the horizon are refused; the horizon is clamped by open views; compaction is policy-driven, a retention policy compacting in the background through the explicit `compact(horizon)` primitive.
  - [[tg.md/adr/0056-kernel-judges-retained-history]]: after compaction the kernel judges only retained versions, so `no-update`, `id-collision` and `key-mark` forget removed history.
  - [[tg.md/adr/0057-one-process-per-database]]: a durable store holds an exclusive operating-system lock on its database while it is open.
  - [[tg.md/adr/0058-store-reads-are-fallible]]: `ReadView` and the kernel's input read return `Result`; a storage fault during a write poisons the store until reopen.
  - [[tg.md/adr/0059-on-disk-format-versioning]]: a database keeps each version's canonical storage bytes, records a format header that open checks, and rebuilds derived indexes when the index-set version differs.
- **Store contract** (`metastrudel-core::store`):
  - `Store` gains `compact(horizon) -> Result<Compaction, StoreError>` and `horizon()`. `Compaction` reports the horizon reached and the versions removed.
  - `ReadView::get`, `ReadView::scan`, `WriteTx::get` and `WriteTx::snapshot` return `Result<_, StoreError>`.
  - `StoreError` gains `CompactedView { asked, horizon }`, `FutureHorizon { asked, last }`, `Storage { op, cause }`, `Corrupt { id, tx_start }` and `Poisoned`. `CommitError` gains `Storage`.
  - A new trait `OpenDurable: Store` with `open(path, clock, hash) -> Result<(Self, OpenReport), OpenError>`, `open_with(path, clock, hash, retention)`, `apply_retention() -> Result<RetentionRun, StoreError>` and `close(self) -> Result<(), StoreError>`. `OpenError` covers `Locked`, `Incompatible { field, found, supported }`, `InvalidRetention { field }`, `Io` and `Corrupt`. `OpenReport` says whether the database was created and whether indexes were rebuilt.
- **Retention policy** (design D11): a durable store is opened with a policy that keeps history for a duration, the last N commits, or both, checked at an interval. The default keeps everything, so nothing is removed unless a policy is configured. A background task computes a target (never after the last commit, never lowering the horizon) and calls the same compaction as `compact(horizon)`, which stays public; it skips while a write transaction is open, makes writers wait rather than fail while it runs, is clamped by open views, and reports each run in store statistics.
- **Lean** (`lean/Metastrudel/`):
  - New `Compaction.lean`: `retained`, `compact`, and `Db` (graph and horizon) with `Db.compact` and `Db.view`; `Retention`, `Retention.target` and `Db.retain`. `Graph.lean`, `commit` and every M0 theorem are unchanged.
  - `metastrudel-ref` learns `compact`, `retain` and `reopen` steps (the second is a no-op for the reference) and the compacted-view and future-horizon errors.
- **New crates**:
  - `metastrudel-store-redb` (depends on `metastrudel-core` and `redb`).
  - `metastrudel-store-sqlite` (depends on `metastrudel-core` and `rusqlite` with bundled SQLite).
  - The in-memory store implements compaction and the view registry.
- **Conformance suite**: compaction tests in `run_all` for every store; a new `run_all_durable(fixture)` entry point for stores that declare durability (reopen, crash, format, lock, fault-injection tests); `run_all` fails when handed a durable store. A kill-and-reopen harness and a fault-injecting storage layer contract (`FaultPlan`) live in the conformance crate.
- **Test vectors**: compaction and reopen steps. Vector files that contain either declare format version 3 (`add-query-engine` takes 2; whichever change lands second takes the higher number); the harness accepts every known format and still fails on an unknown one.
- **Out of scope:** compaction triggered by file size or version count; a retention policy for the in-memory store; an archive of compacted history; reader processes beside the owning process; network file systems; encryption at rest; online backup; the engine configuration section `[store]` (`metastrudel-engine` does not exist yet). Bounding the cost of commit on a large database (the kernel reads all retained versions per commit) is an open question in design.md.

**Milestone and ADRs realised:** M5. [[tg.md/adr/0008-immutable-elements]] (history is only removed by compaction, never by retract), [[tg.md/adr/0023-bitemporal-time-model]] (stable past views), [[tg.md/adr/0025-identity-and-storage-encodings]] (canonical storage bytes are the store API), [[tg.md/adr/0026-store-isolation]] (one writer), and the new ADRs 0055–0059.

**Departures from accepted ADRs**, each with its amending ADR in this change:

| Accepted ADR | Departure | Amended by |
|---|---|---|
| [[tg.md/adr/0023-bitemporal-time-model]] | views below the compaction horizon are refused, like views after the last commit | [[tg.md/adr/0055-compaction-horizon]] |
| [[tg.md/adr/0026-store-isolation]] | compaction takes the writer and is clamped by open views; the single writer is enforced across processes; reads may fail and faults poison writes | [[tg.md/adr/0055-compaction-horizon]], [[tg.md/adr/0057-one-process-per-database]], [[tg.md/adr/0058-store-reads-are-fallible]] |
| [[tg.md/adr/0018-versions-and-reassertion]] | a new version agrees with every *retained* earlier version | [[tg.md/adr/0056-kernel-judges-retained-history]] |
| [[tg.md/adr/0034-key-marks-are-permanent-and-complete]] | marks are frozen while the type has a *retained* instance | [[tg.md/adr/0056-kernel-judges-retained-history]] |
| [[tg.md/adr/0020-identifier-space]] | collisions are detected against retained versions | [[tg.md/adr/0056-kernel-judges-retained-history]] |
| [[tg.md/adr/0025-identity-and-storage-encodings]] | durable stores keep the canonical bytes as their primary record; format and index-set versions | [[tg.md/adr/0059-on-disk-format-versioning]] |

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
| `retention_target_le_last` | a policy's target is never after the last commit's transaction time, so a policy run never fails with a future horizon |
| `retention_keep_all` | under the default policy a run leaves the store unchanged and removes nothing |
| `retention_keeps_window` | a policy run retains every version that is live or ended within the policy's duration or at or after its N-th newest commit |

## Capabilities

### New Capabilities

- `persistence`: durable stores. It covers the redb and SQLite stores, canonical version bytes on disk, opening, closing and reopening a database, durable commit and crash atomicity, visibility only once durable, durable compaction, the retention policy and background compaction, the on-disk format header and refusal of incompatible databases, derived-index rebuild, one process per database, reuse of reclaimed space, the index bound on disk, the durable conformance suite, crash-recovery and fault-injection testing, and differential testing with reopen and compaction.

### Modified Capabilities

- `store`: adds compaction (horizon, what it removes, views bounded by the horizon, views preserved above it, idempotence, well-formedness, commits after compaction, clamping by open views, atomicity), fallible reads and poisoning on storage faults; modifies Transaction time, Durability is declared, Retraction never deletes and Store conformance suite.

## Impact

- **New code:** `crates/metastrudel-store-redb`, `crates/metastrudel-store-sqlite`, `lean/Metastrudel/Compaction.lean`; changes in `metastrudel-core` (`store.rs`, `kernel.rs`), `metastrudel-store-mem`, `metastrudel-store-conformance` (new `durable.rs`, `crash.rs`), `metastrudel-ref-bridge`, `Metastrudel/Graph.lean`, `Metastrudel/Ref.lean`, `Metastrudel/Json.lean`, and `testvectors/`.
- **New dependencies:** Rust `redb` (2.x), `rusqlite` (with `bundled`), `fs4` (advisory file locks), `tempfile` (dev). Lean: none.
- **Callers of `ReadView`:** every caller propagates `Result`. This includes `metastrudel-core::kernel`, the conformance suite, and any code of the query engine (`add-query-engine`, M3) that lands before this change.
- **Docs and graph sections touched** (from `tg search`):
  - `[[decisions#Decisions#In-memory store concurrency]]` gains the view registry and compaction under the writer lock.
  - `[[concept-model#Concept model#Assert and retract]]` states that only compaction removes versions.
  - `[[kernel-invariants]]` `key-mark`, `no-update` and `id-collision`: "any version" is read as "any retained version" (a note citing ADR 0056, no rule change).
  - `CONTEXT.md` gains the terms in Glossary additions below.
  - `docs/predesign.md` §8.1 and §8.4 are marked as history where the persistence spec covers them.
- **Decisions and constraints binding the area** (`tg cypher` over `motivated_by` and `constrains`): [[tg.md/adr/0026-store-isolation]], [[tg.md/adr/0033-violation-model-and-post-delta-view]], [[tg.md/adr/0027-proof-first-and-source-precedence]] (proof-first: compaction laws are proved; crash requirements are integration tests because they are I/O), and the crate dependency rule (store crates depend only on `metastrudel-core`).
- **Requirements added:**
  - `[[openspec:persistence#Redb store]]`, `#SQLite store`, `#Canonical version bytes on disk`, `#Opening a database`, `#Open cost does not grow with the database`, `#Close and reopen preserve the store`, `#Durable commit`, `#No partial commit after a crash`, `#Commits are visible only once durable`, `#Abandoned and failed commits leave nothing on disk`, `#Durable compaction`, `#On-disk format header`, `#Incompatible databases are refused`, `#Derived indexes are rebuilt`, `#One process per database`, `#Reclaimed space is reused`, `#Durable stores meet the index bound`, `#Durable conformance suite`, `#Crash-recovery testing`, `#Fault-injection testing`, `#Durable stores follow the store contract`, `#Differential testing with reopen and compaction`, `#Retention policy`, `#Retention target`, `#Policy compaction runs in the background`, `#Policy compaction yields to the writer`, `#Policy runs are idempotent and survive crashes`, `#Retention is reported`.
  - `[[openspec:store#Compaction horizon]]`, `#Compaction removes closed history`, `#Views are bounded by the compaction horizon`, `#Compaction preserves views at or above the horizon`, `#Compaction is idempotent`, `#Compaction keeps the graph well-formed`, `#Commits after compaction`, `#Compaction is clamped by open views`, `#Compaction is atomic`, `#Reads report storage faults`, `#Storage faults stop writes`.
- **Requirements modified:** `[[openspec:store#Transaction time]]`, `[[openspec:store#Durability is declared]]`, `[[openspec:store#Retraction never deletes]]`, `[[openspec:store#Store conformance suite]]`.
- **For other milestones:** a requirement that a later change adds to the store capability (for example the transaction-time index and time-range scans of `add-query-engine`) is implemented in all three stores in that change (`[[openspec:persistence#Durable stores follow the store contract]]`). A new logical index is an index-set version bump, absorbed by a rebuild on open, not a format change.

## Glossary additions

To be added to `CONTEXT.md` under "Change over time" (task 1.3):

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
The files at one path that a **Durable store** opens: a format header, one record per retained version, and derived indexes. One process opens a database at a time.
_Avoid_: db file, data directory, store (for the files)

**Retention policy**:
The rule a **Durable store** is opened with that decides how much history to keep: a duration, a number of recent commits, or both. A background task turns it into a **Horizon** and runs **Compaction** to it. The default keeps everything.
_Avoid_: TTL, retention period, auto-vacuum, GC schedule
