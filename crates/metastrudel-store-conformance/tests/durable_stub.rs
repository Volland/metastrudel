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
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock, RwLock};

/// A stub database: what survives close.
#[derive(Clone)]
struct Db {
    versions: Arc<RwLock<Vec<Element>>>,
    reg: Arc<Mutex<Reg>>,
    last_checker: Arc<RwLock<Option<String>>>,
    policy: RetentionPolicy,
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
            Db { versions: fresh.versions, reg: fresh.reg, last_checker: fresh.last_checker, policy: opts.retention.clone() }
        });
        db.policy = opts.retention.clone();
        let mut s = ListStore::fresh(clock);
        s.versions = db.versions.clone();
        s.reg = db.reg.clone();
        s.last_checker = db.last_checker.clone();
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
        RetentionStatus { policy: RetentionPolicy::default(), horizon: self.horizon(), last_run: None }
    }
    fn last_checker(&self) -> Option<String> {
        self.last_checker.read().unwrap().clone()
    }
    fn close(self) -> Result<(), StoreError> {
        Ok(())
    }
}

struct StubFixture;

impl DurableFixture for StubFixture {
    type S = ListStore;
    fn open(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<(ListStore, OpenReport), OpenError> {
        ListStore::open(dir, clock, hash)
    }
    fn faults(&self) -> &dyn FaultPlan {
        &NoFaults
    }
    fn set_header(&self, _: &Path, _: &str, _: &str) {}
    fn primary_records(&self, dir: &Path) -> Vec<(Id, Timestamp, Vec<u8>)> {
        let m = dbs().lock().unwrap();
        m.get(dir).map(|db| {
            db.versions.read().unwrap().iter().map(|e| (e.id, e.tx.start, codec::encode(e))).collect()
        }).unwrap_or_default()
    }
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
    assert!(names.contains(&"reopen_keeps_the_store"), "{names:?}");
    assert!(names.contains(&"future_horizon_is_refused"), "the store contract runs too: {names:?}");
}
