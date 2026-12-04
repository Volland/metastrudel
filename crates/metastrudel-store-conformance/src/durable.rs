//! The durable entry point of the conformance suite (add-persistent-stores
//! design D8): a fixture that creates and reopens databases and reaches the
//! store's storage layer, and `run_all_durable`, which runs every test of the
//! store contract and every durable test on the store the fixture opens.
use crate::suite::{Make, ScriptedClock};
use metastrudel_core::identity::{blake3, HashFn};
use metastrudel_core::store::durable::{OpenDurable, OpenError, OpenOptions, OpenReport};
use std::collections::BTreeMap;
use metastrudel_core::*;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

/// The kind of an injected write failure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FaultKind {
    /// An I/O error.
    Io,
    /// No space left on the device.
    DiskFull,
}

/// A held sync: the store's next sync blocks until this is released or dropped.
pub struct SyncGate(Option<Box<dyn FnOnce() + Send>>);

impl SyncGate {
    pub fn new(release: impl FnOnce() + Send + 'static) -> SyncGate {
        SyncGate(Some(Box::new(release)))
    }
    pub fn release(mut self) {
        if let Some(f) = self.0.take() {
            f()
        }
    }
}

impl Drop for SyncGate {
    fn drop(&mut self) {
        if let Some(f) = self.0.take() {
            f()
        }
    }
}

/// The store's fault-injecting storage layer (a redb `StorageBackend` wrapper
/// or a SQLite VFS shim, behind each store's `fault-injection` feature).
/// Counts start at the store's next operation of that kind, from 1.
pub trait FaultPlan: Send + Sync {
    /// Whether this plan injects anything: the fault tests skip, with a
    /// message, on a store built without its fault layer.
    fn enabled(&self) -> bool {
        true
    }
    /// The `n`-th next write fails with `kind`.
    fn fail_write(&self, n: u64, kind: FaultKind);
    /// The `n`-th next read fails.
    fn fail_read(&self, n: u64);
    /// The `n`-th next sync fails.
    fn fail_sync(&self, n: u64);
    /// Hold the next sync until the gate is released.
    fn hold_sync(&self) -> SyncGate;
    /// Simulate power loss: every write since the last sync is lost.
    fn drop_unsynced(&self);
    /// Simulate power loss that keeps a seeded subset of the unsynced writes (ADR 0085).
    fn keep_unsynced_subset(&self, seed: u64);
    /// Cut the last unsynced write at a sector boundary.
    fn tear_last_unsynced(&self, sector: usize);
    /// Remove every planned fault.
    fn clear(&self);
    /// Writes the storage layer has seen.
    fn writes(&self) -> u64;
}

/// A fault plan for a store with no fault layer: every injection is a no-op.
#[derive(Default)]
pub struct NoFaults;

impl FaultPlan for NoFaults {
    fn enabled(&self) -> bool {
        false
    }
    fn fail_write(&self, _: u64, _: FaultKind) {}
    fn fail_read(&self, _: u64) {}
    fn fail_sync(&self, _: u64) {}
    fn hold_sync(&self) -> SyncGate {
        SyncGate(None)
    }
    fn drop_unsynced(&self) {}
    fn keep_unsynced_subset(&self, _: u64) {}
    fn tear_last_unsynced(&self, _: usize) {}
    fn clear(&self) {}
    fn writes(&self) -> u64 {
        0
    }
}

/// What a durable store crate supplies to the suite, and nothing else.
pub trait DurableFixture: Sync {
    type S: OpenDurable;
    /// Open or create the database in `dir` with these options.
    fn open_with(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions)
        -> Result<(Self::S, OpenReport), OpenError>;
    /// Open or create the database in `dir` with the default options.
    fn open(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<(Self::S, OpenReport), OpenError> {
        self.open_with(dir, clock, hash, OpenOptions::default())
    }
    /// The store kind its header names (`redb`, `sqlite`).
    fn kind(&self) -> &'static str;
    /// Whether the databases are files in `dir`: the tests about files,
    /// processes and the storage layer are skipped, with a message, when not.
    fn files(&self) -> bool {
        true
    }
    /// Whether the store runs retention policies (a policy thread); the
    /// policy tests are skipped, with a message, when not.
    fn policies() -> bool
    where
        Self: Sized,
    {
        true
    }
    /// The store's fault-injecting storage layer.
    fn faults(&self) -> &dyn FaultPlan;
    /// The main database file in `dir`.
    fn file(&self, dir: &Path) -> PathBuf;
    /// A name a create in progress in `dir` writes under before its rename.
    fn leftover_create(&self, dir: &Path) -> PathBuf;
    /// The header fields of the closed database in `dir`.
    fn header(&self, dir: &Path) -> BTreeMap<String, String>;
    /// Doctor a header field of the closed database in `dir`. A SQLite
    /// fixture leaves the change in the `-wal`, not yet checkpointed (Refused
    /// SQLite database keeps its write-ahead log relies on it).
    fn set_header(&self, dir: &Path, field: &str, value: &str);
    /// Empty every derived index of the closed database in `dir`.
    fn clear_indexes(&self, dir: &Path);
    /// The primary records of the closed database in `dir`: id, transaction
    /// start and the stored record (version bytes, then their CRC32C).
    fn primary_records(&self, dir: &Path) -> Vec<(Id, Timestamp, Vec<u8>)>;
    /// Overwrite one primary record of the closed database in `dir`.
    fn set_record(&self, dir: &Path, id: Id, start: Timestamp, raw: &[u8]);
    /// Delete every primary record of these ids from the closed database in
    /// `dir`, leaving the derived indexes as they are.
    fn remove_records(&self, dir: &Path, ids: &[Id]);
    /// Add one by-object index entry that names no primary record to the
    /// closed database in `dir`.
    fn add_stale_index_entry(&self, dir: &Path);
}

/// A fresh directory for one database, removed by [`Scratch`]'s drop.
pub struct Scratch {
    root: PathBuf,
    next: AtomicU64,
}

impl Scratch {
    pub fn new(tag: &str) -> Scratch {
        static N: AtomicU64 = AtomicU64::new(0);
        let root = std::env::temp_dir().join(format!(
            "metastrudel-{tag}-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(&root).expect("scratch directory");
        Scratch { root, next: AtomicU64::new(0) }
    }
    /// A new, empty directory.
    pub fn dir(&self) -> PathBuf {
        let d = self.root.join(self.next.fetch_add(1, Ordering::SeqCst).to_string());
        std::fs::create_dir_all(&d).expect("database directory");
        d
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.root);
    }
}

/// A durable test: it gets the fixture and a scratch area.
pub type DurableTest<F> = fn(&F, &Scratch);

/// The durable tests, in the order `run_all_durable` runs them. Every test is
/// written against the fixture only, never against one store.
pub fn durable_tests<F: DurableFixture>() -> Vec<(&'static str, DurableTest<F>)> {
    let mut v: Vec<(&'static str, DurableTest<F>)> =
        vec![("fresh_database_is_created", fresh_database_is_created::<F>), ("reopen_keeps_the_store", reopen_keeps_the_store::<F>)];
    v.extend(crate::durable_tests::tests::<F>());
    v.extend(crate::durable_faults::tests::<F>());
    v.extend(crate::crash::tests::<F>());
    if F::policies() {
        v.extend(crate::durable_retention::tests::<F>());
    } else {
        eprintln!("conformance (durable): SKIPPED the retention-policy tests: the store runs no policy");
    }
    v
}

/// Run every test of the store contract on fresh databases the fixture
/// creates, then every durable test. Returns the names of the tests run.
///
/// Run from a test function: the kill tests re-execute the test binary with
/// that test's name, and the child process enters here and runs its job.
// @tg: implements:: [[openspec:store#Store conformance suite]]
// @tg: implements:: [[openspec:persistence#Durable conformance suite]]
pub fn run_all_durable<F: DurableFixture>(fixture: F) -> Vec<&'static str> {
    if let Ok(spec) = std::env::var(crate::child::CHILD_ENV) {
        crate::child::child_main(&fixture, &spec);
    }
    crate::child::remember_test_name();
    let scratch = Scratch::new("durable");
    let opened = Mutex::new(0u64);
    let make = |clock: Arc<dyn Clock>| -> F::S {
        let (s, report) = fixture.open(&scratch.dir(), clock, blake3).unwrap_or_else(|e| panic!("open: {e}"));
        assert!(report.created, "a fresh directory creates a database");
        assert!(s.durable(), "run_all_durable is for stores that declare durability");
        *opened.lock().unwrap() += 1;
        s
    };
    let make: Make<F::S> = &make;
    // METASTRUDEL_DURABLE_ONLY=<a,b,..> runs only the durable tests whose name contains one of the parts.
    let only = std::env::var("METASTRUDEL_DURABLE_ONLY").ok();
    let mut names = if only.is_some() { Vec::new() } else { crate::suite::run_store_tests(make) };
    for (name, t) in durable_tests::<F>() {
        if only.as_deref().is_some_and(|o| !o.split(',').any(|o| name.contains(o))) {
            continue;
        }
        eprintln!("conformance (durable): {name}");
        t(&fixture, &scratch);
        names.push(name);
    }
    names
}

/* ---------- Durable tests ---------- */

pub(crate) fn open<F: DurableFixture>(f: &F, dir: &Path, clock: &Arc<ScriptedClock>) -> (F::S, OpenReport) {
    f.open(dir, clock.clone(), blake3).unwrap_or_else(|e| panic!("open {}: {e}", dir.display()))
}

/// A fresh directory creates a database holding the base graph.
pub fn fresh_database_is_created<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let (s, report) = open(f, &dir, &ScriptedClock::new(0));
    assert!(report.created);
    assert!(s.durable());
    assert_eq!(s.horizon(), MIN_TIMESTAMP);
    s.close().unwrap();
}

/// What a store holds survives close and reopen: the last commit, the
/// horizon and every view at or after it.
pub fn reopen_keeps_the_store<F: DurableFixture>(f: &F, scratch: &Scratch) {
    use crate::suite::{atom, ALICE, BOB, PERSON};
    use metastrudel_core::prelude as p;
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let commit = |s: &F::S, d: &[Op], at: Timestamp| -> Timestamp {
        clock.set(at);
        let mut tx = s.write().unwrap();
        for op in d {
            match op {
                Op::Assert(n) => tx.put(n.clone()),
                Op::Retract(x) => tx.retract(*x),
            }
        }
        kernel::commit(tx, &store::NoopChecker).unwrap().tx
    };
    let t1 = commit(&s, &[atom(PERSON, p::ROOT, p::TYPE), atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON)], 10);
    let t2 = commit(&s, &[Op::Retract(ALICE)], 20);
    let t3 = commit(&s, &[atom(Id(70_005), p::ROOT, PERSON)], 30);
    s.compact(t2).unwrap();
    let reads = |s: &F::S, t: Timestamp| -> Vec<Element> {
        let mut v = s.view(AsOf::Tx(t)).unwrap().scan_all(&ScanPattern::default()).unwrap();
        v.sort_by_key(|e| (e.id, e.tx.start));
        v
    };
    let before = (reads(&s, t2), reads(&s, t3), s.counters().versions);
    s.close().unwrap();
    let (s, report) = open(f, &dir, &clock);
    assert!(!report.created, "reopening finds the database");
    assert_eq!(s.last_commit(), t3);
    assert_eq!(s.horizon(), t2);
    assert_eq!((reads(&s, t2), reads(&s, t3), s.counters().versions), before);
    assert!(matches!(s.view(AsOf::Tx(t1)), Err(StoreError::CompactedView { .. })));
    s.close().unwrap();
}
