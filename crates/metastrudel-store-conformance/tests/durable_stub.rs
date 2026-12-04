//! The durable entry point, checked with a stub durable store: the suite's
//! list store, declared durable, whose databases live in a per-path registry
//! of this process so that close and reopen keep them.
mod common;
use common::{ListStore, Reg};
use metastrudel_core::identity::HashFn;
use metastrudel_core::store::compaction::{clock_ahead, commit_times, retention_target};
use metastrudel_core::store::durable::*;
use metastrudel_core::*;
use metastrudel_store_conformance::durable::{FaultPlan, NoFaults};
use metastrudel_store_conformance::{run_all, run_all_durable, DurableFixture};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

/// A stub database: what survives close.
#[derive(Clone)]
struct Db {
    versions: Arc<RwLock<Vec<Element>>>,
    reg: Arc<Mutex<Reg>>,
    last_checker: Arc<RwLock<Option<String>>>,
    policy: RetentionPolicy,
    id: StoreId,
}

fn dbs() -> &'static Mutex<HashMap<PathBuf, Db>> {
    static DBS: OnceLock<Mutex<HashMap<PathBuf, Db>>> = OnceLock::new();
    DBS.get_or_init(Default::default)
}

impl OpenDurable for ListStore {
    fn open_with(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions)
        -> Result<(Self, OpenReport), OpenError> {
        opts.retention.validate()?;
        let mut m = dbs().lock().unwrap();
        let created = !m.contains_key(path);
        let db = m.entry(path.to_path_buf()).or_insert_with(|| {
            let fresh = ListStore::fresh(clock.clone());
            Db { versions: fresh.versions, reg: fresh.reg, last_checker: fresh.last_checker, policy: opts.retention.clone(), id: fresh.id }
        });
        db.policy = opts.retention.clone();
        let mut s = ListStore::fresh(clock);
        s.versions = db.versions.clone();
        s.reg = db.reg.clone();
        s.last_checker = db.last_checker.clone();
        s.id = db.id;
        s.hash = hash;
        s.durable = true;
        Ok((s, OpenReport { created, ..OpenReport::default() }))
    }
    fn apply_retention(&self) -> Result<RetentionRun, StoreError> {
        let policy = RetentionPolicy::default();
        let (now, last) = (self.clock.now(), self.last_commit());
        if clock_ahead(&policy, now, last) {
            let horizon = self.horizon();
            return Ok(RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome: RetentionOutcome::ClockAhead });
        }
        let target = retention_target(&policy, now, last, &commit_times(self.horizon(), &self.versions.read().unwrap()));
        let c = self.compact(target)?;
        Ok(RetentionRun { clock: now, target, horizon: c.horizon, removed: c.removed, outcome: RetentionOutcome::Compacted })
    }
    fn retention_status(&self) -> RetentionStatus {
        RetentionStatus { policy: RetentionPolicy::default(), horizon: self.horizon(), last_run: None, runs: 0 }
    }
    fn last_checker(&self) -> Option<String> {
        self.last_checker.read().unwrap().clone()
    }
    fn close(self) -> Result<(), StoreError> {
        Ok(())
    }
    // the stub has no files, so the offline operations are not supported
    fn upgrade_base(_: &Path, _: Arc<dyn Clock>, _: HashFn) -> Result<OpenReport, OpenError> {
        Err(OpenError::Io("not supported by the stub".into()))
    }
    fn verify(_: &Path, _: HashFn) -> Result<VerifyReport, OpenError> {
        Err(OpenError::Io("not supported by the stub".into()))
    }
    fn rebuild_indexes(_: &Path, _: HashFn) -> Result<(), OpenError> {
        Err(OpenError::Io("not supported by the stub".into()))
    }
    fn export_retained(_: &Path, _: HashFn, _: &Path) -> Result<ExportReport, OpenError> {
        Err(OpenError::Io("not supported by the stub".into()))
    }
}

struct StubFixture;

impl DurableFixture for StubFixture {
    type S = ListStore;
    fn open_with(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions) -> Result<(ListStore, OpenReport), OpenError> {
        ListStore::open_with(dir, clock, hash, opts)
    }
    fn kind(&self) -> &'static str {
        "stub"
    }
    /// The stub's databases live in this process's memory.
    fn files(&self) -> bool {
        false
    }
    /// The stub ignores the policy it is opened with.
    fn policies() -> bool {
        false
    }
    fn faults(&self) -> &dyn FaultPlan {
        &NoFaults
    }
    fn file(&self, dir: &Path) -> PathBuf {
        dir.to_path_buf()
    }
    fn leftover_create(&self, dir: &Path) -> PathBuf {
        dir.join("leftover")
    }
    fn header(&self, _: &Path) -> BTreeMap<String, String> {
        BTreeMap::new()
    }
    fn set_header(&self, _: &Path, _: &str, _: &str) {}
    fn clear_indexes(&self, _: &Path) {}
    fn primary_records(&self, dir: &Path) -> Vec<(Id, Timestamp, Vec<u8>)> {
        let m = dbs().lock().unwrap();
        m.get(dir).map(|db| {
            db.versions.read().unwrap().iter().map(|e| {
                let mut b = codec::encode(e);
                b.extend_from_slice(&codec::crc32c(&b).to_be_bytes());
                (e.id, e.tx.start, b)
            }).collect()
        }).unwrap_or_default()
    }
    fn set_record(&self, _: &Path, _: Id, _: Timestamp, _: &[u8]) {}
    fn remove_records(&self, _: &Path, _: &[Id]) {}
    fn add_stale_index_entry(&self, _: &Path) {}
}

// @tg: verifies:: [[openspec:store#Store conformance suite#Durable store needs the durable entry point]] {level: integration}
#[test]
fn durable_store_needs_the_durable_entry_point() {
    let built = Mutex::new(0);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run_all(|clock| {
            *built.lock().unwrap() += 1;
            let mut s = ListStore::fresh(clock);
            s.durable = true;
            s
        })
    }));
    let msg = r.expect_err("run_all must refuse a durable store");
    let msg = msg.downcast_ref::<String>().cloned().or_else(|| msg.downcast_ref::<&str>().map(|s| s.to_string()));
    assert!(msg.as_deref().unwrap_or("").contains("run_all_durable"), "{msg:?}");
    assert_eq!(*built.lock().unwrap(), 1, "only the probe store was built: no test ran");
}

// @tg: verifies:: [[openspec:persistence#Durable conformance suite#Durable suite runs on both stores with no store-specific tests]] {level: integration}
#[test]
fn durable_suite_runs_with_only_a_fixture() {
    let names = run_all_durable(StubFixture);
    if std::env::var("METASTRUDEL_DURABLE_ONLY").is_ok() {
        return;
    }
    assert!(names.contains(&"reopen_keeps_the_store"), "{names:?}");
    assert!(names.contains(&"future_horizon_is_refused"), "the store contract runs too: {names:?}");
}

/// A store that acknowledges a step before it writes it is caught by the
/// harness, and the failure names the seed that replays it.
// @tg: verifies:: [[openspec:persistence#Crash-recovery testing]] {level: integration}
#[test]
fn harness_catches_an_early_acknowledgement() {
    use metastrudel_store_conformance::crash::check_kill;
    let s = |t: Timestamp| (Vec::new(), MIN_TIMESTAMP, t);
    let refs = vec![s(0), s(10), s(20), s(30)];
    // three steps acknowledged, and the database holds only two of them
    let r = std::panic::catch_unwind(|| check_kill(&refs, 3, &s(20), 4242));
    let msg = r.expect_err("the harness fails");
    let msg = msg.downcast_ref::<String>().cloned().unwrap_or_default();
    assert!(msg.contains("4242") && msg.contains("METASTRUDEL_CRASH_SEED"), "{msg}");
    check_kill(&refs, 2, &s(30), 1);
}
