# Design

## Context

M0 (`openspec/specs/kernel`, `openspec/specs/store`) built the kernel twice, in Lean and in Rust, and one store, the in-memory store, with a conformance suite generic over `S: Store` (`crates/metastrudel-store-conformance/src/suite.rs`, `run_all`). It deferred two things to M5 in writing: what a durable store promises across a crash ("Durability is declared"), and physical removal of history ("Retraction never deletes"). Source precedence is [[tg.md/adr/0027-proof-first-and-source-precedence]]: Lean source, then the specs, then the kernel invariants, then ADRs, then `docs/predesign.md`.

Motivation: see proposal.md (Why). Requirements: see `specs/persistence` and `specs/store`.

Constraints the design must respect, each of which can become a `Constraint` section:

- **Crate dependency rule** (`docs/predesign.md` §4). It binds `[[openspec:persistence#Redb store]]` and `[[openspec:persistence#SQLite store]]` (`strength: must`): `metastrudel-store-redb` and `metastrudel-store-sqlite` depend on `metastrudel-core` and their storage library only. Shared test machinery goes in `metastrudel-store-conformance`, a dev-dependency.
- **Proof-first policy** ([[tg.md/adr/0027-proof-first-and-source-precedence]]). It binds every requirement: compaction is a pure function of the graph and its laws are proved; crash, lock, format and space requirements are I/O and are integration tests, each stating that reason.
- **Toolchain** (`[[constraints#Constraints#lean-elpi platform]]`): Lean 4.35.0, no Mathlib. `Compaction.lean` uses only `List` lemmas from core.
- **Operating-system durability.** `fsync` (and `F_FULLFSYNC` on macOS) is the only promise a disk gives, and after a failed `fsync` the kernel may have dropped dirty pages. It binds `[[openspec:persistence#Durable commit]]` and `[[openspec:store#Storage faults stop writes]]`.
- **Advisory locks** (`flock` on Unix, `LockFileEx` on Windows) are released by the operating system when the process ends, and are unreliable on network file systems. It binds `[[openspec:persistence#One process per database]]`.

## Goals / Non-Goals

**Goals:**

- Two durable stores that pass the whole conformance suite, replay every vector byte for byte, and agree with `metastrudel-ref` on generated sequences that include compaction and reopen steps.
- Compaction specified once, in Lean, with its laws proved, and implemented in every store, including the in-memory one, so that all stores are tested by the same suite.
- A retention policy that compacts a durable store in the background, built on the same `compact` primitive, so that a database stops growing without an operator calling `compact`.
- Crash behaviour stated as requirements and tested by killing processes and by injecting faults below the storage library.

**Non-Goals:**

- Size-triggered compaction (by file size or version count). The retention policy (D11) is by time and by commit count only.
- A retention policy for the in-memory store, which forgets everything when its process ends.
- An archive tier for compacted history, online backup, encryption at rest, replication.
- Reader processes beside the owning process ([[tg.md/adr/0057-one-process-per-database]]); network file systems.
- Bounding the cost of a commit on a large database (see Open Questions).
- `metastrudel-engine` and its `[store]` configuration section, which do not exist yet.

## Decisions

### D1. Lean: compaction is a filter over transaction ends

Compaction is a function, not a judgment, so it has no Prop/Bool pair; its laws relate it to the existing `visible`, `WF`, `lastTx` and `commit`.

```lean
-- Compaction.lean
def retained (h : Timestamp) (e : Element) : Bool :=
  match e.tx.stop with
  | none   => true
  | some t => h ≤ t           -- removed only when the interval ended strictly before h

def compact (h : Timestamp) (g : Graph) : Graph := g.filter (retained h)

structure Db where
  graph   : Graph
  horizon : Timestamp         -- starts at 0 (the minimum the model uses), never decreases

def Db.compact (db : Db) (h : Timestamp) : Except CompactError (Db × Nat) :=
  if h > db.graph.lastTx then .error (.futureHorizon h db.graph.lastTx)
  else let h' := max db.horizon h
       .ok ({ db with graph := compact h' db.graph, horizon := h' }, db.graph.length - (compact h' db.graph).length)

def Db.view (db : Db) (a : AsOf) : Except ViewError (List Element) :=
  -- futureView after lastTx, compactedView below horizon, else the M0 as-of filter
```

The boundary is strict on purpose. A version that a commit at h closed keeps its retract at h, and every assert or retract at or after h stays recorded, so a history scan (the transaction-time index of `add-query-engine`) whose range starts at the horizon is exact. It also keeps `lastTx`: the last commit either asserted a version (start = last) or closed one (end = last), and both are retained when h ≤ last, so `compact_lastTx` holds and the M0 `commit`, which computes transaction time from `g.lastTx`, needs no change.

Laws, all proved in this change (no new `sorry`):

```lean
theorem compact_removes_exactly : e ∈ compact h g ↔ e ∈ g ∧ retained h e
theorem compact_visible   (hle : h ≤ a.txTime) : visibleIn (compact h g) a = visibleIn g a
theorem compact_idem      : compact h (compact h g) = compact h g
theorem compact_compose   : compact h₂ (compact h₁ g) = compact (max h₁ h₂) g
theorem compact_lastTx    (hl : h ≤ g.lastTx) : (compact h g).lastTx = g.lastTx
theorem compact_closed    (wf : WF g) (hl : h ≤ g.lastTx) : ∀ e ∈ compact h g, ∀ x ∈ e.refs, ∃ e' ∈ compact h g, e'.id = x
theorem compact_preserves_wf (wf : WF g) (hl : h ≤ g.lastTx) : WF (compact h g)
theorem compact_commit_accepts (wf : WF g) (hl : h ≤ g.lastTx) :
  commit H g d clock = .ok (g', r) → commit H (compact h g) d clock = .ok (compact h g', r)
theorem compact_violations_agree (wf : WF g) (hl : h ≤ g.lastTx) (hr : rule ∉ [.noUpdate, .idCollision, .keyMark]) :
  (violations H g d clock).filter (·.rule = rule) = (violations H (compact h g) d clock).filter (·.rule = rule)
```

`compact_visible` is a filter lemma: a version visible at transaction time t ≥ h has `t < tx.stop`, so `h ≤ tx.stop`. `compact_closed` uses the M0 rules that a link never outlives its subject or object (the cascade, `home-in-use`, `type-in-use`): the version a retained version names, live at its transaction start, ends no earlier than it. `compact_commit_accepts` holds because every kernel rule rejects on the *presence* of a version, never on its absence, every version a commit closes is live and hence retained, `compact_lastTx` gives both graphs the same transaction time, and new transaction ends are that time, after h, so commit and compaction commute.

Rust mirrors the functions, not the proofs: `metastrudel-core::kernel::retained(h, &Element) -> bool` is the one predicate every store uses to decide what to remove and what to hide. `metastrudel-ref` gains request steps `{"compact": "<µs>"}` and `{"reopen": true}` (identity for the reference), and the replies `compactedView`, `futureHorizon` and `{ "horizon": …, "removed": … }`.

- *Alternative:* remove versions that ended at or before h. Rejected: the last commit's retracts could be removed with it, which loses `lastTx` from the graph (the store would have to carry it beside the graph, and Lean's `commit` would need it as an argument), and a history scan starting at h would miss the retracts at h.
- *Alternative:* compaction as a kernel commit that "retracts history". Rejected: it would take a transaction time and appear in views as a change, and it would need rules about which versions it may close.

### D2. Horizon, refused views and the view registry ([[tg.md/adr/0055-compaction-horizon]])

The horizon is store state beside the last commit's transaction time. `Store::view(AsOf)` checks both bounds: after the last commit is `FutureView`, before the horizon is `CompactedView`.

Each store keeps a **view registry**: a map from transaction time to the number of open views at that time, incremented when a view opens and decremented when its `Drop` runs. `compact(h)` takes the writer, reads the least registered time m, and uses `h' = max(horizon, min(h, m))`. Because the registry is read under the writer lock and a view opens only at times at or after the horizon, no view can open below h' after the read.

- *Alternative:* fail compaction while any view below h is open. Rejected: a server with a long-running report would never compact, and the caller could not tell how far it got.

Motivated by `[[concept-model#Concept model#Assert and retract]]` and [[tg.md/adr/0023-bitemporal-time-model]].

### D3. The kernel judges retained versions ([[tg.md/adr/0056-kernel-judges-retained-history]])

`WriteTx::snapshot` returns the retained versions only: a store hides every version that `retained(horizon, _)` rejects, even if it is still on disk. `kernel::commit` is unchanged apart from fallible reads: by `compact_lastTx`, `kernel::last_tx` over the retained versions is still the last commit's transaction time.

- *Alternative:* an id ledger kept beside the graph so that compaction never changes a verdict. Rejected in ADR 0056: it keeps most of a link's bytes and adds a second structure the kernel must read and Lean must model.

### D4. Fallible reads and poisoning ([[tg.md/adr/0058-store-reads-are-fallible]])

```rust
pub trait ReadView {
    fn as_of(&self) -> AsOf;
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError>;
    fn scan(&self, pattern: &ScanPattern) -> Result<Vec<Element>, StoreError>;
}
pub enum StoreError { FutureView{..}, WriteBusy, CompactedView { asked: Timestamp, horizon: Timestamp },
                      FutureHorizon { asked: Timestamp, last: Timestamp }, Storage { op: &'static str, cause: String },
                      Corrupt { id: Id, tx_start: Timestamp }, Poisoned }
pub enum CommitError { Violations(Vec<Violation>), Storage(StoreError) }
```

`PostDeltaView` and the in-memory store always return `Ok`. A durable store sets a poisoned flag (an `AtomicBool`) when a storage error escapes a commit or a compaction; `write()` and `compact()` check it first. Views keep reading, because the storage libraries roll their own transaction back and the last successful state is intact on disk.

### D5. On-disk layout ([[tg.md/adr/0059-on-disk-format-versioning]])

Both stores use the same logical tables; keys are fixed-width big-endian, so byte order is tuple order and range scans over a prefix are index lookups. `Term` keys use the identity encoding of the term, which already sorts by primitive first.

| Table | Key | Value |
|---|---|---|
| `meta` | name | header fields, `last`, `horizon` |
| `versions` (primary) | id (16) ‖ tx start (8) | canonical storage bytes (`0x01`) |
| `spo` | subject ‖ type ‖ id ‖ tx start | — |
| `ops` | object identity bytes ‖ type ‖ subject ‖ id ‖ tx start | — |
| `by_home` | home ‖ type ‖ id ‖ tx start | — |
| `by_type` | type ‖ id ‖ tx start | — |
| `members` | context ‖ member ‖ entry id ‖ tx start | — |
| `commits` | tx time | — (one key per commit time at or after the horizon, for the commit-count rule of D11) |

redb stores each as a `TableDefinition<&[u8], &[u8]>`; SQLite as `WITHOUT ROWID` tables with a `BLOB PRIMARY KEY`. Timestamps are `i64` with the sign bit flipped, so that big-endian byte order is numeric order. The header (`meta`) holds `magic = "metastrudel"`, `kind`, `format = 1`, `storage = 0x01`, `identity = "metastrudel/v1"`, `hash`, `index_set = 1`, plus `last` and `horizon`, which change with commits and compactions. Retract rewrites the primary record of the closed version (its storage bytes include the transaction end) and leaves the index keys as they are, because they do not include the end.

Open reads only `meta` and checks it field by field before writing anything. A different `index_set` drops and rebuilds the derived tables (the five indexes and `commits`) in one write transaction, then writes the new `index_set`. A future logical index (the transaction-time index planned by `add-query-engine`) is `index_set = 2`.

- *Alternative:* field-per-column layout (rejected in ADR 0059).

### D6. Durability mechanics

- **redb:** every commit and compaction is one `WriteTransaction` with `Durability::Immediate`, committed before `kernel::commit` returns. redb's copy-on-write commit makes it atomic, and a read transaction begun after the commit returns sees it.
- **SQLite:** `journal_mode = WAL`, `synchronous = FULL`, `fullfsync = ON` on macOS; every commit and compaction is one `BEGIN IMMEDIATE … COMMIT` on the writer connection. Views read through a small pool of reader connections, each view in its own read transaction, so a view never sees a commit that has not finished. `locking_mode = EXCLUSIVE` is not used, because in WAL mode it would shut out the reader connections; exclusivity across processes comes from D7.
- **Visibility only once durable:** the in-process `last` is advanced after the storage commit returns, and `view(AsOf::Now)` resolves against `last`, so no view resolves to a commit that is not yet durable.
- **Compaction** removes, in one storage transaction, every primary record and index key whose version `retained(h', _)` rejects, and writes `horizon = h'`. Freed pages go to redb's free list or SQLite's freelist and are reused by later writes, which is what `[[openspec:persistence#Reclaimed space is reused]]` measures. Hiding by `retained` (D3) means a later change may move the physical removal into batches without changing any requirement.

- *Alternative:* a relaxed durability mode (commit returns before sync). Rejected for M5: it would add a third answer to "Durability is declared". It can be added later as a separate store setting with its own declaration.

### D7. Exclusive open ([[tg.md/adr/0057-one-process-per-database]])

Open creates or opens `<path>.lock` and takes `try_lock_exclusive` (`fs4`) on it before touching the database; failure is `OpenError::Locked { path }`. `flock` locks belong to the open file description, so a second open in the same process also fails. The lock file stays on disk; the lock is released by `close`, by `Drop`, and by the operating system on process exit.

- *Alternative:* rely on redb's own file lock and SQLite's `locking_mode = EXCLUSIVE`. Rejected as the only mechanism: SQLite takes its exclusive lock only at the first write, and the two stores would report different errors.

### D8. The conformance suite for durable stores

```rust
pub trait DurableFixture {
    type S: OpenDurable;
    fn open(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<(Self::S, OpenReport), OpenError>;
    fn faults(&self) -> &dyn FaultPlan;                          // the store's fault-injecting storage layer
    fn set_header(&self, dir: &Path, field: &str, value: &str);  // doctor a header field, store closed
    fn primary_records(&self, dir: &Path) -> Vec<(Id, Timestamp, Vec<u8>)>;
}
pub trait FaultPlan { fn fail_write(&self, n: u64); fn fail_sync(&self, n: u64); fn hold_sync(&self) -> SyncGate; fn drop_unsynced(&self); fn clear(&self); fn writes(&self) -> u64; }
pub fn run_all<S: Store>(make: impl Fn(Arc<dyn Clock>) -> S);              // fails if make(..).durable()
pub fn run_all_durable<F: DurableFixture>(fixture: F);                      // run_all's tests + durable tests
```

The fault layer is a redb `StorageBackend` wrapper and a SQLite VFS shim (through `libsqlite3-sys`, which `rusqlite` already depends on), each behind a `fault-injection` cargo feature of its store crate. The power-loss mode keeps writes after the last sync in memory and drops them on `drop_unsynced`.

The kill-and-reopen harness (`crash.rs`) re-executes the current test binary with `METASTRUDEL_CRASH_CHILD=<seed>`; the child runs the scripted sequence and prints `ok <step>` to stdout after each success; the parent kills it with `SIGKILL` after a seeded number of acknowledgements plus a seeded delay, reopens the database, and compares every view with `metastrudel-ref`'s state after each prefix of length ≥ the acknowledged count. Kill tests run on Unix only; fault-injection tests run everywhere.

The in-memory store runs `run_all`, which now includes every compaction requirement; its compaction filters the version vector and the index sets under the write lock, and a `loom` model checks one compaction against two readers.

### D9. Vectors and differential tests

Requests gain two step kinds: `compact` (with the expected result or error) and `reopen`. Vector files with either step use format version 3 (`add-query-engine` takes 2 for history scans and queries; if that change has not landed, this change takes 2 and the query change the next one); format-1 files stay valid; an unknown format still fails the harness. The in-memory store treats `reopen` as no step. The generators of task 12.1 (M0) gain both steps (about one compaction and one reopen per five commits), with compaction horizons drawn from the commit times so far, and run 1,000 cases on the in-memory store and 200 cases on each durable store (I/O makes each case slower).

### D10. Verification mapping

| Verified by | Requirement |
|---|---|
| `compact_removes_exactly` (proof) | Compaction removes closed history, Retraction never deletes |
| `compact_visible` (proof) | Compaction preserves views at or above the horizon |
| `compact_idem`, `compact_compose` (proof) | Compaction is idempotent, Compaction horizon |
| `compact_closed`, `compact_preserves_wf` (proof) | Compaction keeps the graph well-formed |
| `compact_commit_accepts`, `compact_violations_agree` (proof) | Commits after compaction |
| `compact_lastTx` (proof) | Transaction time (after compaction) |
| `retention_keep_all`, `retention_target_le_last`, `retention_keeps_window` (proof) | Retention policy, Retention target |
| `compact_idem` (proof) | Policy runs are idempotent and survive crashes |
| differential (vectors and generated sequences) | every compaction requirement on every store; Retention target (`retain` steps); Canonical version bytes on disk; Close and reopen preserve the store; Differential testing with reopen and compaction |
| integration, because the requirement is about I/O, processes or the operating system | Views are bounded by the compaction horizon; Compaction is clamped by open views; Compaction is atomic; Reads report storage faults; Storage faults stop writes; Opening a database; Open cost; Durable commit; No partial commit after a crash; Commits are visible only once durable; Abandoned and failed commits leave nothing on disk; Durable compaction; On-disk format header; Incompatible databases are refused; Derived indexes are rebuilt; One process per database; Reclaimed space is reused; Durable stores meet the index bound; Retention policy; Policy compaction runs in the background; Policy compaction yields to the writer; Policy runs are idempotent and survive crashes; Retention is reported; Durable conformance suite; Crash-recovery testing; Fault-injection testing; Durable stores follow the store contract |

### D11. Retention policy: background compaction through `compact` ([[tg.md/adr/0055-compaction-horizon]])

Compaction is policy-driven. A durable store is opened with a **retention policy**; a background task turns it into a horizon and calls the same compaction as `compact(h)`, which stays public and is the only primitive that removes versions.

Lean first. The policy is a pure function from the store's state and a clock reading to a target; `Db.retain` is `Db.compact` at that target.

```lean
-- Compaction.lean
structure Retention where
  keepFor     : Option Int    -- a duration in µs; > 0 when set
  keepCommits : Option Nat    -- N; > 0 when set

def Retention.keepAll : Retention := ⟨none, none⟩

-- distinct transaction starts and ends at or after h, newest first: the commit times the store still knows
def commitTimes (h : Timestamp) (g : Graph) : List Timestamp

def Retention.target (p : Retention) (now : Timestamp) (db : Db) : Timestamp :=
  let byTime  := p.keepFor.map (fun d => max Timestamp.min (now - d))
  let byCount := p.keepCommits.map (fun n => ((commitTimes db.horizon db.graph).get? (n - 1)).getD Timestamp.min)
  let t := match byTime, byCount with
    | none,   none   => Timestamp.min
    | some a, none   => a
    | none,   some b => b
    | some a, some b => min a b          -- keep what either rule asks for
  min t db.graph.lastTx

def Db.retain (db : Db) (p : Retention) (now : Timestamp) : Except CompactError (Db × Nat) :=
  db.compact (p.target now db)
```

Laws, proved in this change:

```lean
theorem retention_target_le_last : p.target now db ≤ db.graph.lastTx    -- so Db.retain never returns futureHorizon
theorem retention_keep_all       : db.retain .keepAll now = .ok (db, 0)  -- via compact Timestamp.min g = g
theorem retention_keeps_window   (he : e ∈ db.graph) (hw : InWindow p now db e) : e ∈ (db.retain p now).graph
  -- InWindow: e is live, or its end is at or after now − keepFor, or at or after the N-th newest commit time
```

`commitTimes` over the retained versions is exact at and after the horizon: a commit at t ≥ h asserted versions that start at t or closed versions that end at t, and `retained h` keeps both. Durable stores keep it as the derived `commits` table of D5 (rebuilt with the other indexes, pruned below the horizon by each compaction), so the commit-count rule reads N keys, not the database.

Rust mirrors it:

```rust
pub struct RetentionPolicy { pub keep_for: Option<Duration>, pub keep_commits: Option<u32>, pub check_every: Duration } // Default: keep all, 60 s
pub enum RetentionOutcome { Compacted, SkippedWriterOpen, HeldBackByView, Failed(StoreError) }
pub struct RetentionRun { pub clock: Timestamp, pub target: Timestamp, pub horizon: Timestamp, pub removed: u64, pub outcome: RetentionOutcome }
pub trait OpenDurable: Store {
    fn open(path, clock, hash) -> Result<(Self, OpenReport), OpenError>;                         // = open_with(.., RetentionPolicy::default())
    fn open_with(path, clock, hash, retention: RetentionPolicy) -> Result<(Self, OpenReport), OpenError>;
    fn apply_retention(&self) -> Result<RetentionRun, StoreError>;                               // one policy run, synchronously
    fn close(self) -> Result<(), StoreError>;
}
// OpenError gains InvalidRetention { field }; Stats gains retention and last_retention_run.
```

`kernel::retention_target` is the Rust twin of `Retention.target`; `metastrudel-ref` gains a request step `{"retain": {"keepFor": µs?, "keepCommits": n?, "now": µs}}` whose reply is the target and the compaction result.

**When it runs.** Under a policy other than the default, `open_with` starts one thread per store. It wakes on a channel that a commit signals after `last` has advanced (so the commit has already returned, and is durable), and on a timer every `check_every`. Each wake calls `apply_retention`. A burst of commits coalesces into one pending wake. The default policy starts no thread.

**Coordination with the one writer.** The writer slot (ADR 0026) gains a third state beside free and held-by-a-write-transaction: held-by-policy. A run takes the slot only if it is free (try-acquire); if a write transaction holds it, the run is recorded as `SkippedWriterOpen` and the next trigger tries again, so the policy never makes a commit wait or fail at its start. While a run holds the slot, `write()` and `compact()` wait on a condition variable instead of returning `WriteBusy`; a write transaction holding the slot still makes a second `write()` fail with `WriteBusy`, as in M0. The run reads the view registry under the slot, as `compact` does (D2), so open views clamp it; a clamped run is `HeldBackByView`.

**Idempotence.** The target depends only on the clock reading, the policy, the horizon and the commit times; with no new commit and the same reading it is unchanged, and `compact_idem`/`compact_compose` make the run remove nothing. Because the horizon is `max(horizon, ·)`, a policy can never undo an explicit compaction to a later horizon, and changing the policy at reopen never lowers the horizon.

**Crash and faults.** A run is one compaction: one storage transaction (D6), with the horizon written in it. A crash leaves the old or the new horizon ("Durable compaction"). The policy is configuration, not database state, so there is no intent record to recover; the next trigger after reopen computes the target afresh. A storage fault in a run poisons the store (D4) and ends the thread; the error is kept as the last run's outcome.

**Close.** `close` and `Drop` signal the thread and join it; a run in progress finishes (commits or fails) first.

- *Alternative:* manual only, `compact(h)` as the only trigger (the earlier M5 default). Rejected: every deployment would need its own scheduler, and a database without one grows without bound.
- *Alternative:* the policy run fails writers with `WriteBusy`, as an explicit compaction does when a writer is open. Rejected: a background task would make application commits fail at random moments.
- *Alternative:* the policy stored in the database header. Rejected: it would change the header that ADR 0059 versions, and a policy is an operator's choice per deployment, not a property of the data.
- *Alternative:* trigger on file size or version count. Rejected for M5: the target would not be a pure function of time and commits, so it could not be stated in Lean and replayed by `metastrudel-ref`.

Motivated by [[tg.md/adr/0055-compaction-horizon]] (the horizon and the clamp), [[tg.md/adr/0026-store-isolation]] (one writer) and [[tg.md/adr/0058-store-reads-are-fallible]] (poisoning).

## Risks / Trade-offs

- **[Commit reads every retained version]** → `kernel::commit` calls `snapshot()`, which on a durable store decodes every retained version from disk per commit. Acceptable for the M5 test sizes; a benchmark task records commit latency at 10,000 and 100,000 Elements, and compaction bounds the growth. A bounded kernel is an open question.
- **[ADR 0056 forgets ids]** → After compaction, a removed fresh id can be reused with different fields, and marks of a type with no retained instance can change. Documented in CONTEXT.md (Retained version) and in the kernel invariants note.
- **[`ReadView` becomes fallible]** → Every caller changes once. Done in this change for the kernel and the suite; the query engine (M3) follows the same signature.
- **[A forgotten historical view blocks compaction]** → The result reports the horizon reached, so the caller sees it.
- **[SQLite VFS shim is unsafe code]** → It is confined to the `fault-injection` feature, used only by tests, and never compiled into a release build.
- **[Kill tests are timing-dependent]** → Every run is seeded and prints its seed; the assertion holds for every interleaving, so a seed that fails is a real defect, never flakiness to retry.
- **[A long policy run stalls writers]** → Writers wait for a running policy compaction (D11) instead of failing, so a run that removes much history delays the next commit. The removal is one storage transaction; by `compact_compose`, a later change may split a run into several smaller compactions to rising horizons without changing any requirement. Statistics report each run.
- **[A retention policy is configuration, not database state]** → Reopening with the default policy silently stops background compaction. The horizon already reached stays, and statistics report the policy in force.
- **[Index rebuild on a large database is slow]** → It happens only when the index-set version changes, and open reports it.

## Migration Plan

There are no durable databases before this change, so nothing on disk migrates. In code: `ReadView` and `WriteTx` reads become fallible, and the in-memory store adds compaction and the view registry. Format-1 vectors stay valid. Rollback means reverting the change; databases created by it cannot be opened by an older binary, which has no durable store.

## Open Questions

- **Bounded commit cost.** Default for M5: keep `snapshot()` (the kernel reads all retained versions per commit) and record the latency benchmark. A follow-up change would let the kernel read through indexes, with a refinement proof against the list model.
- **Automatic compaction.** Decided (D11, [[tg.md/adr/0055-compaction-horizon]]): a retention policy given at open compacts in the background; the default keeps everything. The engine's `[store]` section, when it exists, only passes the policy through.
- **ADR status.** Resolved: ADRs 0055–0059 are `accepted` (0055 as revised for the retention policy); task 0.1 is done.
- **Library versions.** Default: `redb` 2.x and `rusqlite` with `bundled` (pinned in `Cargo.lock`); a redb file-format change is absorbed by the store's own format version.
- **Vector format number.** Default: 3, after `add-query-engine`'s format 2; whichever change lands second takes the higher number (D9).
