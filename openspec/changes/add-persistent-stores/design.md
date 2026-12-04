# Design

## Context

M0 (`openspec/specs/kernel`, `openspec/specs/store`) built the kernel twice, in Lean and in Rust, and one store, the in-memory store, with a conformance suite generic over `S: Store` (`crates/metastrudel-store-conformance/src/suite.rs`, `run_all`). It deferred two things to M5 in writing: what a durable store promises across a crash ("Durability is declared"), and physical removal of history ("Retraction never deletes"). Source precedence is [[tg.md/adr/0027-proof-first-and-source-precedence]]: Lean source, then the specs, then the kernel invariants, then ADRs, then `docs/predesign.md`.

Motivation: see proposal.md (Why). Requirements: see `specs/persistence` and `specs/store`.

Constraints the design must respect, each of which can become a `Constraint` section:

- **Crate dependency rule** (`docs/predesign.md` §4). It binds `[[openspec:persistence#Redb store]]` and `[[openspec:persistence#SQLite store]]` (`strength: must`): `metastrudel-store-redb` and `metastrudel-store-sqlite` depend on `metastrudel-core` and their storage library only. Shared test machinery goes in `metastrudel-store-conformance`, a dev-dependency.
- **Proof-first policy** ([[tg.md/adr/0027-proof-first-and-source-precedence]]). It binds every requirement: compaction is a pure function of the graph and its laws are proved; crash, lock, format and space requirements are I/O and are integration tests, each stating that reason.
- **Toolchain** (`[[constraints#Constraints#lean-elpi platform]]`): Lean 4.35.0, no Mathlib. `Compaction.lean` uses only `List` lemmas from core.
- **Operating-system durability.** `fsync` (and `F_FULLFSYNC` on macOS) is the only promise a disk gives, and after a failed `fsync` the kernel may have dropped dirty pages. It binds `[[openspec:persistence#Durable commit]]` and `[[openspec:store#Storage faults stop writes]]`.
- **Advisory locks** (`flock` on Unix, `LockFileEx` on Windows) belong to the file, not the path, are released by the operating system when the process ends, and are unreliable on network file systems. It binds `[[openspec:persistence#One process per database]]`.
- **Crash model** ([[tg.md/adr/0085-crash-model-and-synchronous-durability]]). The device honours flush and FUA; writes issued after the last sync may persist in any subset, and the last of them may be torn at sector granularity; a rename is durable once its directory is synced. A commit is durable when `commit` returns. It binds `[[openspec:persistence#Durable commit]]`, `#No partial commit after a crash`, `#Opening a database` and `#Fault-injection testing`.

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
- The engine configuration section `[store]`. `metastrudel-engine` is created by `add-reasoning` (M4), which lands after this change; that section only passes the retention policy through.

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
  horizon : Timestamp         -- starts at Timestamp.min, never decreases; invariant horizon ≤ graph.lastTx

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

-- the store-level laws, stated on Db, which the requirements are about
def Db.empty (g : Graph) : Db := ⟨g, Timestamp.min⟩
def Db.Inv (db : Db) : Prop := WF db.graph ∧ db.horizon ≤ db.graph.lastTx ∧ db.graph = compact db.horizon db.graph
theorem Db.compact_horizon_mono : db.compact h = .ok (db', n) → db.horizon ≤ db'.horizon
theorem Db.view_compact (ht : db'.horizon ≤ a.txTime) :
  db.compact h = .ok (db', n) → db'.view a = db.view a                 -- preserved at or above the new horizon
theorem Db.view_refused (ht : a.txTime < db.horizon) : db.view a = .error (.compactedView a.txTime db.horizon)
theorem Db.inv_preserved : db.Inv → db.compact h = .ok (db', n) → db'.Inv
theorem Db.inv_commit : db.Inv → commit H db.graph d clock = .ok (g', r) → Db.Inv ⟨g', db.horizon⟩
-- the clamp: compaction with registered view times vs reaches the least of h and vs, never below the horizon
def Db.compactClamped (db : Db) (h : Timestamp) (vs : List Timestamp) : Except CompactError (Db × Nat) :=
  db.compact (vs.foldl min h)
theorem Db.clamp_keeps_views (hv : t ∈ vs) (ht : db.horizon ≤ t) :
  db.compactClamped h vs = .ok (db', n) → db'.horizon ≤ t ∧ db'.view ⟨t, v⟩ = db.view ⟨t, v⟩
```

`compact_visible` is a filter lemma: a version visible at transaction time t ≥ h has `t < tx.stop`, so `h ≤ tx.stop`. `compact_closed` uses the M0 rules that a link never outlives its subject or object (the cascade, `home-in-use`, `type-in-use`): the version a retained version names, live at its transaction start, ends no earlier than it. `compact_commit_accepts` holds because every kernel rule rejects on the presence of a version or on the absence of a *live* version (`unknown-id`, `dangling-ref`), compaction never removes a live version, every version a commit closes is live and hence retained, `compact_lastTx` gives both graphs the same transaction time, and new transaction ends are that time, after h, so commit and compaction commute.

The initial horizon is `Timestamp.min` (= −2⁶³ µs) in Lean and in Rust alike, so the two agree on negative transaction times. `Db.Inv` is the invariant every store keeps; `Db.inv_preserved` and `Db.inv_commit` show that compaction and commit keep it.

Rust mirrors the functions, not the proofs: `metastrudel-core::kernel::retained(h, &Element) -> bool` is the one predicate every store uses to decide what to remove and what to hide. `metastrudel-ref` gains request steps `{"compact": "<µs>"}` and `{"reopen": true}` (identity for the reference), and the replies `"compacted-view"`, `{"err": {"future-horizon": {"horizon": …, "last": …}}}` and `{"ok": {"horizon": …, "removed": …}}`, spelled in kebab case like the existing `"future-view"`.

- *Alternative:* remove versions that ended at or before h. Rejected: the last commit's retracts could be removed with it, which loses `lastTx` from the graph (the store would have to carry it beside the graph, and Lean's `commit` would need it as an argument), and a history scan starting at h would miss the retracts at h.
- *Alternative:* compaction as a kernel commit that "retracts history". Rejected: it would take a transaction time and appear in views as a change, and it would need rules about which versions it may close.

### D2. Horizon, refused views and the view registry ([[tg.md/adr/0055-compaction-horizon]])

The horizon is store state beside the last commit's transaction time. `Store::view(AsOf)` checks both bounds: after the last commit is `FutureView`, before the horizon is `CompactedView`.

Each store keeps a **view registry**: a map from transaction time to the number of open views at that time, incremented when a view opens and decremented when its `Drop` runs. A streaming scan belongs to its view; a history scan registers the start of its range for as long as it runs.

Opening a view and compacting are not atomic with each other, so the protocol is **register, then re-check** ([[openspec:store#Opening a view does not race with compaction]]):

1. *View open at t:* register t; read `horizon` and `pending`; if `t < horizon`, deregister and refuse with `CompactedView`; if `pending = some p` and `t < p`, wait on the registry's condition variable until `pending` clears, then re-check; otherwise open.
2. *Compaction to h, holding the writer:* set `pending := max(horizon, h)`; read the least registered time m; `h' := max(horizon, min(h, m))`; set `pending := h'`; remove (one storage transaction, D6); on success set `horizon := h'`; in every case clear `pending` and notify.

If the view's registration precedes compaction's registry read, then `m ≤ t` and `h' ≤ t`, so the view opens and loses nothing. Otherwise the view's re-check follows `pending := max(horizon, h)`, so it either is at or above every pending value (and `h' ≤ t`) or waits for the end and is refused. `horizon` and `pending` are read and written under the registry mutex, so the argument needs no memory-ordering reasoning beyond the mutex. Views below a compaction's target wait during its storage transaction; views at or above it never wait. A `loom` model checks the protocol on the in-memory store, and a `stateright` model checks it for any number of views (task 5.3).

- *Alternative:* fail compaction while any view below h is open. Rejected: a server with a long-running report would never compact, and the caller could not tell how far it got.

Motivated by `[[concept-model#Concept model#Assert and retract]]` and [[tg.md/adr/0023-bitemporal-time-model]].

### D3. The kernel judges retained versions ([[tg.md/adr/0056-kernel-judges-retained-history]])

`WriteTx::snapshot` returns the retained versions only: a store hides every version that `retained(horizon, _)` rejects, even if it is still on disk. `kernel::commit` is unchanged apart from fallible reads: by `compact_lastTx`, `kernel::last_tx` over the retained versions is still the last commit's transaction time.

- *Alternative:* an id ledger kept beside the graph so that compaction never changes a verdict. Rejected in ADR 0056: it keeps most of a link's bytes and adds a second structure the kernel must read and Lean must model.

### D4. Fallible reads and poisoning ([[tg.md/adr/0058-store-reads-are-fallible]])

M3 (`add-query-engine`) lands before this change and introduces streaming scans, already typed as fallible ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]), `Stats` and `Counters`; this change makes `get` and the kernel's reads fallible as well, and its durable stores are the first to yield errors:

```rust
pub type Scan<'a> = Box<dyn Iterator<Item = Result<Element, StoreError>> + 'a>;   // results, then at most one error
pub trait ReadView: Stats {
    fn as_of(&self) -> AsOf;
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError>;
    fn scan(&self, pattern: &ScanPattern) -> Scan<'_>;
    fn scan_all(&self, pattern: &ScanPattern) -> Result<Vec<Element>, StoreError>;   // drains scan
}
pub enum Applied { No, Unknown }
pub enum StoreError { FutureView{..}, WriteBusy, CompactedView { asked: Timestamp, horizon: Timestamp },
                      FutureHorizon { asked: Timestamp, last: Timestamp },
                      Storage { op: &'static str, cause: String, applied: Applied },
                      Corrupt { id: Id, tx_start: Timestamp }, Poisoned, ReadersExhausted { max: u32 } }
pub enum CommitError { Violations(Vec<Violation>), Storage(StoreError) }
```

A scan that yields an `Err` yields nothing after it; the M3 executor ends the run `failed(StoreError)`, keeping the answers it already returned. `Store::history` returns `Result<Vec<Event>, StoreError>` as in M3.

`PostDeltaView` and the in-memory store always return `Ok`. A durable store classifies each fault by where it happened: before the storage transaction's first sync (any read, including inside `snapshot()`; a page write, including `ENOSPC`) it is `Applied::No`, the library has rolled back, and the store is not poisoned; at or after the first sync it is `Applied::Unknown` and sets the poisoned flag (an `AtomicBool`), which `write()` and `compact()` check first. `Corrupt` never poisons ([[tg.md/adr/0086-corruption-detection-and-recovery]]). Views keep answering as before the failed call because they read only through the in-process `last` and `horizon`, which advance only after the storage commit returns (D6); a failed compaction never publishes its horizon (D2), and removed records are not yet visible to any view because no view below the pending horizon is open.

### D5. On-disk layout ([[tg.md/adr/0059-on-disk-format-versioning]])

Both stores use the same logical tables; keys are fixed-width big-endian, so byte order is tuple order and range scans over a prefix are index lookups. `Term` keys use the identity encoding of the term, which already sorts by primitive first.

| Table | Key | Value |
|---|---|---|
| `meta` | name | header fields, `last`, `horizon` |
| `versions` (primary) | id (16) ‖ tx start (8) | canonical storage bytes (`0x01`) ‖ CRC32C (4) |
| `spo` | subject ‖ type ‖ id ‖ tx start | — |
| `ops` | object identity bytes ‖ type ‖ subject ‖ id ‖ tx start | — |
| `by_home` | home ‖ type ‖ id ‖ tx start | — |
| `by_type` | type ‖ id ‖ tx start | — |
| `members` | context ‖ member ‖ entry id ‖ tx start | — |
| `by_tx` | tx time ‖ kind (retract < assert) ‖ id ‖ tx start | — (the transaction-time index of M3's history scans) |
| `commits` | tx time | — (one key per commit time at or after the horizon, for the commit-count rule of D11) |

redb stores each as a `TableDefinition<&[u8], &[u8]>`; SQLite as `WITHOUT ROWID` tables with a `BLOB PRIMARY KEY`. Timestamps are `i64` with the sign bit flipped, so that big-endian byte order is numeric order. The header (`meta`) holds `magic = "metastrudel"`, `kind`, `format = 1`, `storage = 0x01`, `identity = "metastrudel/v1"`, `hash`, `index_set = 1`, `base` (D14), `store_id` (fixed at create, [[tg.md/adr/0080-checker-lifetime-per-store]]), plus `last`, `horizon` and `last_checker`, which change with commits and compactions. Index set 1 already contains `by_tx`, because M3 lands before this change: there are no durable databases without it. Retract rewrites the primary record of the closed version (its storage bytes include the transaction end) and leaves the index keys as they are, because they do not include the end.

Open first reads the file signature (redb's magic bytes, or `SQLite format 3\0`) and refuses a file of the other kind, or of no known kind, before any storage library touches it. It then reads only `meta`, the SQLite store through a connection opened with `SQLITE_OPEN_READONLY`, and checks it field by field before writing anything, so a refused database's files (main, `-wal`, `-shm`) are unchanged. An older `index_set` drops and rebuilds the derived tables (the six indexes and `commits`) in one write transaction, then writes the new `index_set`; a newer one is refused ([[tg.md/adr/0059-on-disk-format-versioning]], amendment). A later logical index is `index_set = 2`.

- *Alternative:* field-per-column layout (rejected in ADR 0059).

### D6. Durability mechanics

- **redb:** every commit and compaction is one `WriteTransaction` with `Durability::Immediate`, committed before `kernel::commit` returns. redb's copy-on-write commit makes it atomic, and a read transaction begun after the commit returns sees it.
- **SQLite:** `journal_mode = WAL`, `synchronous = FULL`, `fullfsync = ON` on macOS; every commit and compaction is one `BEGIN IMMEDIATE … COMMIT` on the writer connection. Views read through a pool of reader connections opened on demand up to `max_readers` (64 by default); each view holds one connection in its own read transaction, so a view never sees a commit that has not finished, and a view beyond the bound fails at once with `ReadersExhausted` instead of blocking. `locking_mode = EXCLUSIVE` is not used, because in WAL mode it would shut out the reader connections; exclusivity across processes comes from D7. **Checkpoint policy:** automatic checkpoints are off; after each commit or compaction the writer runs a `PASSIVE` checkpoint when the WAL exceeds 64 MiB, and a `TRUNCATE` checkpoint when no view is open. A view held open pins the WAL from its read mark, so long-lived views defer reuse; `Reclaimed space is reused` measures the main file plus the WAL and allows one cycle after the last such view is dropped.
- **Create** is atomic ([[tg.md/adr/0085-crash-model-and-synchronous-durability]]): the store builds the database (header, prelude, shipped vocabularies) at `<path>.creating-<random>` in the same directory, syncs it (the SQLite store checkpoints and closes it first, so no `-wal` remains), renames it to the path and syncs the directory. A file at the path whose header is missing or incomplete is `OpenError::IncompleteCreate`; leftover `.creating-*` files are never opened, and the next successful create in the directory removes them.
- **Disk full.** An `ENOSPC` while writing pages comes before the first sync, so it is `Applied::No` (D4): the library has rolled back, and the operator can free space and retry, including a compaction. The store reserves no headroom in v1 (see Risks).
- **Visibility only once durable:** the in-process `last` (and `horizon`, and `last_checker`) is advanced after the storage commit returns, and `view(AsOf::Now)` resolves against `last`, so no view resolves to a commit that is not yet durable.
- **Compaction** removes, in one storage transaction, every primary record and index key whose version `retained(h', _)` rejects, and writes `horizon = h'`. Freed pages go to redb's free list or SQLite's freelist and are reused by later writes, which is what `[[openspec:persistence#Reclaimed space is reused]]` measures. Hiding by `retained` (D3) lets physical removal lag the horizon without changing any requirement; policy runs remove in batches (D11).

- *Alternative:* a relaxed durability mode (commit returns before sync). Rejected for M5: it would add a third answer to "Durability is declared". It can be added later as a separate store setting with its own declaration.

### D7. Exclusive open ([[tg.md/adr/0057-one-process-per-database]])

Open first checks the file system: `statfs` (`f_type` on Linux, `f_fstypename` on macOS) or the Windows volume type, and refuses NFS, SMB/CIFS, AFP, 9p and sshfs with `OpenError::NetworkFileSystem { path, fs }`. It then opens the main database file itself and takes `try_lock_exclusive` (`fs4`) on that descriptor before any storage library reads it; failure is `OpenError::Locked { path }`. The lock belongs to the file (its device and inode), so a symlink, a hard link or another spelling of the path reaches the same lock, and `flock` locks belong to the open file description, so a second open in the same process also fails. The redb store hands the locked file to redb through its own `StorageBackend` (the same wrapper as the fault layer, D8), so the file is locked once. The SQLite store keeps the locked descriptor open beside SQLite's connections; SQLite's own locks are POSIX record locks on fixed byte ranges, which `flock` does not conflict with on Linux and macOS (task 8.1 checks this on every supported platform). The lock is released by `close`, by `Drop`, and by the operating system on process exit; the database creation of D6 takes the lock on the temporary file before it is renamed.

- *Alternative:* a `<path>.lock` file beside the database (the earlier design). Rejected: the lock is named by the path string, so a symlink, a hard link or a different relative spelling gets a different lock, and two processes could write one SQLite database.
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
pub enum FaultKind { Io, DiskFull }
pub trait FaultPlan {
    fn fail_write(&self, n: u64, kind: FaultKind); fn fail_read(&self, n: u64); fn fail_sync(&self, n: u64);
    fn hold_sync(&self) -> SyncGate;
    fn drop_unsynced(&self);                         // every unsynced write is lost
    fn keep_unsynced_subset(&self, seed: u64);       // a seeded subset of unsynced writes survives (ADR 0085)
    fn tear_last_unsynced(&self, sector: usize);     // the last unsynced write is cut at a sector boundary
    fn clear(&self); fn writes(&self) -> u64;
}
pub fn run_all<S: Store>(make: impl Fn(Arc<dyn Clock>) -> S);              // fails if make(..).durable()
pub fn run_all_durable<F: DurableFixture>(fixture: F);                      // run_all's tests + durable tests
```

The fault layer is a redb `StorageBackend` wrapper and a SQLite VFS shim (through `libsqlite3-sys`, which `rusqlite` already depends on), each behind a `fault-injection` cargo feature of its store crate. The power-loss mode keeps writes after the last sync in memory; on a simulated crash it drops them all (`drop_unsynced`), or keeps a seeded subset and optionally tears the last one, which is the adversary the crash model of [[tg.md/adr/0085-crash-model-and-synchronous-durability]] allows.

The kill-and-reopen harness (`crash.rs`) re-executes the current test binary with `METASTRUDEL_CRASH_CHILD=<seed>`; the child runs the scripted sequence and prints `ok <step>` to stdout after each success; the parent kills it with `SIGKILL` after a seeded number of acknowledgements plus a seeded delay, reopens the database, and compares every view with `metastrudel-ref`'s state after each prefix of length ≥ the acknowledged count. Kill tests run on Unix only; fault-injection tests run everywhere.

The in-memory store runs `run_all`, which now includes every compaction requirement; its compaction filters the version vector and the index sets under the write lock, and a `loom` model checks one compaction against two readers.

### D9. Vectors and differential tests

Requests gain the step kinds `compact` (with the expected result or error), `reopen` and `retain`. Vector files with any of them use format version 3 (format 2 belongs to `add-typing` and `add-query-engine`, which land before this change; the registry is ADR 0073); format-1 and format-2 files stay valid; an unknown format still fails the harness. A durable database is seeded with the prelude and the shipped vocabularies, so the corpora are those the base of the binary produces. The in-memory store treats `reopen` as no step. The generators of task 12.1 (M0) gain both steps (about one compaction and one reopen per five commits), with compaction horizons drawn from the commit times so far, and run 1,000 cases on the in-memory store and 200 cases on each durable store (I/O makes each case slower).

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
| `compact_compose` (proof) | Policy runs are batched (batches equal one compaction) |
| `retention_clock_bounded` (proof) | Retention target |
| `retention_clock_ahead_skips` (proof) | Clock far ahead skips the run |
| `Db.compact_horizon_mono`, `Db.view_compact`, `Db.view_refused`, `Db.inv_preserved`, `Db.inv_commit` (proof) | Compaction horizon, Views are bounded by the compaction horizon, Compaction preserves views at or above the horizon, Compaction keeps the graph well-formed |
| `Db.clamp_keeps_views` (proof) | Compaction is clamped by open views (the clamp arithmetic; the registry is integration) |
| differential (vectors and generated sequences) | every compaction requirement on every store; Retention target (`retain` steps); Canonical version bytes on disk; Close and reopen preserve the store; Differential testing with reopen and compaction |
| integration, because the requirement is about I/O, processes or the operating system | Views are bounded by the compaction horizon; Compaction is clamped by open views; Opening a view does not race with compaction (`loom`, `stateright`); Compaction is atomic; Reads report storage faults; Storage faults stop writes; Opening a database; Open cost; Durable commit; No partial commit after a crash; Commits are visible only once durable; Abandoned and failed commits leave nothing on disk; Durable compaction; On-disk format header; Incompatible databases are refused; Derived indexes are rebuilt; One process per database; Reclaimed space is reused; Durable stores meet the index bound; Retention policy; Policy compaction runs in the background; Policy compaction yields to the writer; Policy runs are idempotent and survive crashes; Retention is reported; Clock far ahead skips the run (also proof); Policy runs are batched (also proof); Creating a database is atomic; Refusal leaves the files unchanged; Base version is checked on open; Explicit base upgrade; Long-lived views defer reuse; Corruption is detected; Offline verification; Offline recovery; Open views are bounded; Last checker survives reopen; Scans end at the first fault; Faults before the sync do not poison; Durable conformance suite; Crash-recovery testing; Fault-injection testing; Durable stores follow the store contract |

### D11. Retention policy: background compaction through `compact` ([[tg.md/adr/0087-retention-policy]])

Compaction is policy-driven. A durable store is opened with a **retention policy**; a background task turns it into a horizon and calls the same compaction as `compact(h)`, which stays public and is the only primitive that removes versions.

Lean first. The policy is a pure function from the store's state and a clock reading to a target; `Db.retain` is `Db.compact` at that target.

```lean
-- Compaction.lean
structure Retention where
  keepFor     : Option Int    -- a duration in µs; > 0 when set
  keepCommits : Option Nat    -- N; > 0 when set
  maxSkew     : Int           -- µs; > 0; default 3,600,000,000 (1 h)

def Retention.keepAll : Retention := ⟨none, none, 3600000000⟩

-- distinct transaction starts and ends at or after h, newest first: the commit times the store still knows
def commitTimes (h : Timestamp) (g : Graph) : List Timestamp

def Retention.target (p : Retention) (now : Timestamp) (db : Db) : Timestamp :=
  let byTime  := p.keepFor.map (fun d => max Timestamp.min (min now db.graph.lastTx - d))   -- measured from the last commit
  let byCount := p.keepCommits.map (fun n => ((commitTimes db.horizon db.graph).get? (n - 1)).getD Timestamp.min)
  let t := match byTime, byCount with
    | none,   none   => Timestamp.min
    | some a, none   => a
    | none,   some b => b
    | some a, some b => min a b          -- keep what either rule asks for
  min t db.graph.lastTx

inductive RetainOutcome | compacted | clockAhead

def Db.retain (db : Db) (p : Retention) (now : Timestamp) : Except CompactError (Db × Nat × RetainOutcome) :=
  if now - db.graph.lastTx > p.maxSkew then .ok (db, 0, .clockAhead)
  else (db.compact (p.target now db)).map (fun (db', n) => (db', n, .compacted))
```

Laws, proved in this change:

```lean
theorem retention_target_le_last : p.target now db ≤ db.graph.lastTx    -- so Db.retain never returns futureHorizon
theorem retention_keep_all       (hs : now - db.graph.lastTx ≤ Retention.keepAll.maxSkew) :
  db.retain .keepAll now = .ok (db, 0, .compacted)                       -- via compact Timestamp.min g = g, under Db.Inv
theorem retention_clock_bounded  (hc : p.keepCommits = none) (hd : p.keepFor = some d) :
  p.target now db ≤ max Timestamp.min (db.graph.lastTx - d)             -- a forward clock jump never moves the target
theorem retention_clock_ahead_skips (hs : now - db.graph.lastTx > p.maxSkew) : db.retain p now = .ok (db, 0, .clockAhead)
theorem retention_keeps_window   (he : e ∈ db.graph) (hw : InWindow p now db e) : e ∈ (db.retain p now).graph
  -- InWindow: e is live, or its end is at or after min(now, lastTx) − keepFor, or at or after the N-th newest commit time
```

`commitTimes` over the retained versions is exact at and after the horizon: a commit at t ≥ h asserted versions that start at t or closed versions that end at t, and `retained h` keeps both. Durable stores keep it as the derived `commits` table of D5 (rebuilt with the other indexes, pruned below the horizon by each compaction), so the commit-count rule reads N keys, not the database.

Rust mirrors it:

```rust
pub struct RetentionPolicy { pub keep_for: Option<Duration>, pub keep_commits: Option<u32>, pub check_every: Duration,
                             pub max_clock_skew: Duration, pub batch_versions: u32 }   // Default: keep all, 60 s, 1 h, 10,000
pub enum RetentionOutcome { Compacted, SkippedWriterOpen, ClockAhead, HeldBackByView, Failed(StoreError) }
pub struct RetentionStatus { pub policy: RetentionPolicy, pub horizon: Timestamp, pub last_run: Option<RetentionRun> }
pub struct RetentionRun { pub clock: Timestamp, pub target: Timestamp, pub horizon: Timestamp, pub removed: u64, pub outcome: RetentionOutcome }
pub trait OpenDurable: Store {
    fn open(path, clock, hash) -> Result<(Self, OpenReport), OpenError>;                         // = open_with(.., RetentionPolicy::default())
    fn open_with(path, clock, hash, opts: OpenOptions) -> Result<(Self, OpenReport), OpenError>;   // retention, timer, max_readers
    fn apply_retention(&self) -> Result<RetentionRun, StoreError>;                               // one policy run, synchronously
    fn retention_status(&self) -> RetentionStatus;                                               // never part of `Stats`
    fn last_checker(&self) -> Option<CheckerName>;                                               // None = unknown
    fn close(self) -> Result<(), StoreError>;
    fn upgrade_base(path, clock, hash) -> Result<OpenReport, OpenError>;                         // D14
    fn verify(path, hash) -> Result<VerifyReport, OpenError>;                                    // D13, database closed
    fn rebuild_indexes(path, hash) -> Result<(), OpenError>;
    fn export_retained(path, hash, out: &Path) -> Result<ExportReport, OpenError>;
}
pub struct OpenReport { pub created: bool, pub rebuilt_indexes: bool, pub recovered: bool }
pub trait Timer: Send + Sync { fn now(&self) -> std::time::Instant; }                          // drives check_every; scripted in tests
// OpenError: Locked, Incompatible { field, found, supported }, IncompatibleBase { found, supported }, IncompleteCreate { path },
//            NetworkFileSystem { path, fs }, InvalidRetention { field }, Io, Corrupt.
```

The retention status is reported by `retention_status()`, beside `Store::counters()` (M3's `Counters`, which keeps `versions` and `versions_touched`), and never on the planner `Stats` trait, which reads no store state beyond its counts. `metastrudel-core::store::compaction::retention_target` (not in the kernel module, because a retention policy is store configuration, not a kernel rule) is the Rust twin of `Retention.target`; `metastrudel-ref` gains a request step `{"retain": {"keepFor": µs?, "keepCommits": n?, "now": µs}}` whose reply is the target and the compaction result.

**When it runs.** Under a policy other than the default, `open_with` starts one thread per store. It wakes on a channel that a commit signals after `last` has advanced (so the commit has already returned, and is durable), and every `check_every` of elapsed time on the `Timer` the store was opened with (the monotonic clock by default), never on the store clock, whose jumps are what `max_clock_skew` guards against. Each wake calls `apply_retention`. A burst of commits coalesces into one pending wake. The default policy starts no thread.

**Coordination with the one writer.** The writer slot (ADR 0026) gains a third state beside free and held-by-a-write-transaction: held-by-policy. A run takes the slot only if it is free (try-acquire); if a write transaction holds it, the run is recorded as `SkippedWriterOpen` and the next trigger tries again, so the policy never makes a commit wait or fail at its start. While a run holds the slot, `write()` and `compact()` wait on a condition variable instead of returning `WriteBusy`; a write transaction or an explicit compaction holding the slot still makes a second `write()` fail with `WriteBusy`, as in M0. The run reads the view registry under the slot, as `compact` does (D2), so open views clamp it; a clamped run is `HeldBackByView`. When `now − lastTx > max_clock_skew` the run is `ClockAhead` and takes no slot.

**Batches.** A run compacts to its target in batches: each batch is one compaction to the greatest horizon that removes at most `batch_versions` versions (found from the `by_tx` index, whose retract entries are exactly the versions' transaction ends), so horizons rise from batch to batch. Between batches the run releases the slot if a writer waits, and takes it again afterwards with the same try-acquire. A writer therefore waits for at most one batch, and by `compact_compose` the batches together equal one compaction to the target.

**Idempotence.** The target depends only on the clock reading, the policy, the horizon and the commit times; with no new commit and the same reading it is unchanged, and `compact_idem`/`compact_compose` make the run remove nothing. Because the horizon is `max(horizon, ·)`, a policy can never undo an explicit compaction to a later horizon, and changing the policy at reopen never lowers the horizon.

**Crash and faults.** A run is one compaction: one storage transaction (D6), with the horizon written in it. A crash leaves the old or the new horizon ("Durable compaction"). The policy is configuration, not database state, so there is no intent record to recover; the next trigger after reopen computes the target afresh. A storage fault with `Applied::Unknown` in a run poisons the store (D4) and ends the thread; one with `Applied::No` (a disk-full write) fails the run and leaves the thread running. The error is kept as the last run's outcome.

**Close.** `close` and `Drop` signal the thread and join it; a run in progress finishes (commits or fails) first.

- *Alternative:* manual only, `compact(h)` as the only trigger (the earlier M5 default). Rejected: every deployment would need its own scheduler, and a database without one grows without bound.
- *Alternative:* the policy run fails writers with `WriteBusy`, as an explicit compaction does when a writer is open. Rejected: a background task would make application commits fail at random moments.
- *Alternative:* the policy stored in the database header. Rejected: it would change the header that ADR 0059 versions, and a policy is an operator's choice per deployment, not a property of the data.
- *Alternative:* trigger on file size or version count. Rejected for M5: the target would not be a pure function of time and commits, so it could not be stated in Lean and replayed by `metastrudel-ref`.

- *Alternative:* the duration rule measured from the store clock (`now − d`). Rejected ([[tg.md/adr/0087-retention-policy]]): one forward clock jump would remove all closed history irreversibly.

Motivated by [[tg.md/adr/0055-compaction-horizon]] (the horizon and the clamp), [[tg.md/adr/0087-retention-policy]] (the policy), [[tg.md/adr/0026-store-isolation]] (one writer) and [[tg.md/adr/0058-store-reads-are-fallible]] (poisoning).

### D12. M3's store requirements in the durable stores

`add-query-engine` (M3) lands before this change, so its store requirements (Streaming scans, History scans, History scan limits, Transaction-time index, Planner statistics, Estimates bound scans) are part of the store contract this change's stores must meet ([[openspec:persistence#Durable stores follow the store contract]]):

- **Streaming scans.** A redb view holds one `ReadTransaction` and iterates the index range lazily, decoding each primary record as it is taken; a SQLite view steps a prepared statement on its reader connection. Each yields `Result<Element, StoreError>` (D4).
- **History scans** read the `by_tx` table of D5, ranged by transaction time, and register the start of their range in the view registry (D2) for as long as they run, so compaction cannot pass them; a range starting below the horizon is `CompactedView`.
- **`Stats`.** The `meta` table keeps per-index key counts and distinct-key counts, updated in each commit's storage transaction and rebuilt with the indexes, so `estimate` and `distinct` read no version.
- **Counters** (`versions`, `versions_touched`) count decoded records, which is what the index-bound and open-cost requirements measure.

### D13. Corruption detection and recovery ([[tg.md/adr/0086-corruption-detection-and-recovery]])

Every decode checks the record's CRC32C, decodes the canonical bytes, and re-hashes the content id of a version whose id is a content id; any failure is `Corrupt { id, tx_start }`, which never poisons. Because `snapshot()` decodes every retained version, a corrupt retained record makes every commit and compaction fail until it is repaired. Recovery is offline and takes the database lock: `verify` reads every record and every index entry and runs the kernel's `check` over the retained versions; `rebuild_indexes` is the index-set rebuild of D5 forced; `export_retained` writes a new database (created as in D6) with every retained version whose record verifies, the same header, horizon, last commit time and last checker, and lists what it skipped.

### D14. Base version ([[tg.md/adr/0072-base-version-on-disk]])

`base` in the header is the identity hash of the canonical encoding of the prelude table followed by each shipped-vocabulary table, in a fixed order. The binary carries the list of its base versions, oldest first (each the hash of a prefix of the append-only tables). Open refuses `base ≠ current` with `IncompatibleBase`. `upgrade_base` accepts a `base` in the list, commits the missing reserved Elements as one ordinary kernel commit (a new transaction time, so views below it see the old base, which is the truth about that past), and writes `base` in the same storage transaction.

## Risks / Trade-offs

- **[Commit reads every retained version]** → `kernel::commit` calls `snapshot()`, which on a durable store decodes every retained version from disk per commit. Acceptable for the M5 test sizes; a benchmark task records commit latency at 10,000 and 100,000 Elements, and compaction bounds the growth. A bounded kernel is an open question.
- **[ADR 0056 forgets ids]** → After compaction, a removed fresh id can be reused with different fields, and marks of a type with no retained instance can change. Documented in CONTEXT.md (Retained version) and in the kernel invariants note.
- **[`ReadView` becomes fallible]** → Every caller changes once. Done in this change for the kernel, the suite and the M3 query engine, which landed before this change; M4 is written against fallible reads.
- **[A forgotten historical view blocks compaction]** → The result reports the horizon reached, so the caller sees it.
- **[SQLite VFS shim is unsafe code]** → It is confined to the `fault-injection` feature, used only by tests, and never compiled into a release build.
- **[Kill tests are timing-dependent]** → Every run is seeded and prints its seed; the assertion holds for every interleaving, so a seed that fails is a real defect, never flakiness to retry.
- **[A long policy run stalls writers]** → Writers wait for a running policy compaction (D11) instead of failing, but only for one batch of at most `batch_versions` versions; by `compact_compose` the batches equal one compaction. The retention status reports each run.
- **[A retention policy is configuration, not database state]** → Reopening with the default policy silently stops background compaction. The horizon already reached stays, and the retention status reports the policy in force.
- **[Views below a compaction's target wait]** → The register-then-recheck protocol (D2) makes a view opened below a running compaction's pending horizon wait for that compaction, and then refuses it. Views at or above the target never wait.
- **[Disk full]** → An `ENOSPC` before the first sync is `Applied::No` and does not poison, so the operator can free space and retry. Compaction itself needs free pages, and no headroom is reserved in v1, so a completely full disk may need space freed outside the store first.
- **[A corrupt retained record stops commits]** → `Corrupt` does not poison, but the kernel reads every retained version, so commits fail until `verify` and `export_retained` (or `rebuild_indexes`, for an index fault) repair the database offline.
- **[Network file systems]** → Open refuses those it detects; an undetectable one (an unusual FUSE mount) remains unprotected by the lock.
- **[Index rebuild on a large database is slow]** → It happens only when the index-set version changes, and open reports it.

## Migration Plan

Order: M0 → M1 → M2 → M3 → M5 → M4 → M6. There are no durable databases before this change, so nothing on disk migrates. In code: `ReadView` and `WriteTx` reads become fallible, M3's `Scan` yields `Result`, and the in-memory store adds compaction and the view registry. Format-1 and format-2 vectors stay valid. Rollback means reverting the change; databases created by it cannot be opened by an older binary, which has no durable store. A later change that grows the prelude or a shipped vocabulary makes existing databases refuse to open until `upgrade_base` runs (D14).

## Open Questions

- **Bounded commit cost.** Default for M5: keep `snapshot()` (the kernel reads all retained versions per commit) and record the latency benchmark. A follow-up change would let the kernel read through indexes, with a refinement proof against the list model.
- **Automatic compaction.** Decided (D11, [[tg.md/adr/0087-retention-policy]]): a retention policy given at open compacts in the background; the default keeps everything. The engine's `[store]` section, when it exists, only passes the policy through.
- **ADR status.** ADRs 0055–0059 are `accepted`, with amendment notes from the round-3 review; the retention policy moved from 0055 to [[tg.md/adr/0087-retention-policy]]. ADRs 0072, 0085, 0086 and 0087 were accepted on 2026-12-03 (task 0.2).
- **Library versions.** Default: `redb` 2.x and `rusqlite` with `bundled` (pinned in `Cargo.lock`); a redb file-format change is absorbed by the store's own format version.
- **Vector format number.** Resolved: 3 (D9; the registry is ADR 0073).
