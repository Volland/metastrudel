//! A durable store as a vector [`Target`] (add-persistent-stores 9.1, 9.5):
//! a `reopen` step closes the store and opens the database again, and a
//! `retain` step reopens it with the step's policy, runs `apply_retention`
//! once at the step's clock reading, and reopens it with the default policy,
//! so the background thread never runs on its own (its timer never advances
//! and no commit happens while the policy is in force).
use crate::durable::DurableFixture;
use crate::durable_retention::ScriptedTimer;
use crate::suite::{Harness, ScriptedClock};
use crate::vectors::{self, HistoryPage, RetainSpec, Target};
use metastrudel_core::identity::HashFn;
use metastrudel_core::store::durable::{OpenDurable, OpenOptions, RetentionOutcome};
use metastrudel_core::*;
use std::path::PathBuf;
use std::sync::Arc;

pub struct DurableTarget<'f, F: DurableFixture> {
    f: &'f F,
    dir: PathBuf,
    hash: HashFn,
    clock: Arc<ScriptedClock>,
    h: Option<Harness<F::S>>,
}

impl<'f, F: DurableFixture> DurableTarget<'f, F> {
    /// Create the database in `dir` (a fresh directory).
    pub fn new(f: &'f F, dir: PathBuf, hash: HashFn) -> Self {
        let mut t = DurableTarget { f, dir, hash, clock: ScriptedClock::new(0), h: None };
        t.open(OpenOptions::default());
        t
    }

    fn open(&mut self, opts: OpenOptions) {
        let (store, _) = self
            .f
            .open_with(&self.dir, self.clock.clone(), self.hash, opts)
            .unwrap_or_else(|e| panic!("open {}: {e}", self.dir.display()));
        self.h = Some(Harness { store, clock: self.clock.clone(), checkers: Vec::new() });
    }

    fn close(&mut self) {
        if let Some(h) = self.h.take() {
            h.store.close().expect("close");
        }
    }

    fn h(&self) -> &Harness<F::S> {
        self.h.as_ref().expect("an open store")
    }

    fn hm(&mut self) -> &mut Harness<F::S> {
        self.h.as_mut().expect("an open store")
    }
}

impl<F: DurableFixture> Drop for DurableTarget<'_, F> {
    fn drop(&mut self) {
        self.close();
    }
}

impl<F: DurableFixture> Target for DurableTarget<'_, F> {
    fn commit(&mut self, d: &Delta, clock: Timestamp, checker: &str) -> Result<CommitResult, Vec<Violation>> {
        Target::commit(self.hm(), d, clock, checker)
    }
    fn last(&self) -> Timestamp {
        Target::last(self.h())
    }
    fn scan(&self, at: AsOf, p: &ScanPattern) -> Option<Vec<Element>> {
        Target::scan(self.h(), at, p)
    }
    fn lookup(&self, at: AsOf, id: Id) -> Option<Option<Element>> {
        Target::lookup(self.h(), at, id)
    }
    fn history(&self, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions)
        -> Option<Result<HistoryPage, StoreError>> {
        Target::history(self.h(), lo, hi, p, opts)
    }
    fn horizon(&self) -> Timestamp {
        Target::horizon(self.h())
    }
    fn compact(&mut self, h: Timestamp) -> Option<Result<Compaction, StoreError>> {
        Target::compact(self.hm(), h)
    }
    fn reopen(&mut self) {
        self.close();
        self.open(OpenOptions::default());
    }
    fn retain(&mut self, p: &RetainSpec) -> Option<Result<Option<Compaction>, StoreError>> {
        self.close();
        self.open(OpenOptions { retention: p.policy(), timer: ScriptedTimer::new(), ..Default::default() });
        self.clock.set(p.now);
        let run = self.h().store.apply_retention();
        self.close();
        self.open(OpenOptions::default());
        Some(run.map(|r| match r.outcome {
            RetentionOutcome::ClockAhead => None,
            _ => Some(Compaction { horizon: r.horizon, removed: r.removed }),
        }))
    }
}

/// Run `case` on a fresh database of `f` in `dir`.
pub fn replay<F: DurableFixture>(f: &F, dir: PathBuf, request: &vectors::Request) -> serde_json::Value {
    let hash = vectors::hash_named(&request.hash).expect("a known hash");
    let mut t = DurableTarget::new(f, dir, hash);
    vectors::run_request(&mut t, request)
}
