//! The retention policy (design D11): one run, and the thread that starts runs.
//! A store supplies its reads and its compaction through [`Maintained`].

use crate::slot::Slot;
use metastrudel_core::store::compaction::{clock_ahead, retention_target};
use metastrudel_core::store::durable::*;
use metastrudel_core::*;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{sync_channel, RecvTimeoutError, SyncSender};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;

/// What a store keeps for its policy: the writer slot, the thread's signal and
/// the report of the last run.
#[derive(Default)]
pub struct Retention {
    pub slot: Slot,
    /// Wakes the policy thread after a commit; `None` under the default policy.
    signal: Mutex<Option<SyncSender<()>>>,
    runs: AtomicU64,
    last_run: Mutex<Option<RetentionRun>>,
}

impl Retention {
    /// Wake the policy thread after a durable commit; a burst coalesces.
    pub fn signal_commit(&self) {
        if let Some(tx) = self.signal.lock().unwrap().as_ref() {
            let _ = tx.try_send(());
        }
    }

    // @tg: implements:: [[openspec:persistence#Retention is reported]]
    pub fn status(&self, policy: RetentionPolicy, horizon: Timestamp) -> RetentionStatus {
        RetentionStatus {
            policy,
            horizon,
            last_run: self.last_run.lock().unwrap().clone(),
            runs: self.runs.load(Ordering::SeqCst),
        }
    }
}

/// A store a retention policy can run on.
// @tg: implements:: [[decisions#Durable stores share what does not touch their storage]]
pub trait Maintained: Send + Sync + 'static {
    fn options(&self) -> &OpenOptions;
    fn retention(&self) -> &Retention;
    fn now(&self) -> Timestamp;
    fn last_commit(&self) -> Timestamp;
    fn horizon(&self) -> Timestamp;
    fn is_poisoned(&self) -> bool;
    /// The newest `n` commit times at or after the horizon, newest first.
    fn commit_times(&self, n: usize) -> Result<Vec<Timestamp>, StoreError>;
    /// The greatest horizon at most `target` whose compaction removes at most
    /// `batch` versions ([`BatchHorizon`]).
    fn batch_horizon(&self, target: Timestamp, batch: u32) -> Result<Timestamp, StoreError>;
    /// Compact to `h`; the caller holds the slot.
    fn compact_locked(&self, h: Timestamp) -> Result<Compaction, StoreError>;
}

/// Finds a batch's horizon from the retract entries of `by_tx`, which are
/// exactly the transaction ends of the closed versions still stored.
pub struct BatchHorizon {
    batch: usize,
    ends: Vec<Timestamp>,
}

impl BatchHorizon {
    pub fn new(batch: u32) -> BatchHorizon {
        BatchHorizon { batch: batch.max(1) as usize, ends: Vec::new() }
    }

    /// The next retract time, in ascending order; the horizon once it is known.
    pub fn next(&mut self, at: Timestamp) -> Option<Timestamp> {
        if self.ends.len() <= self.batch {
            self.ends.push(at);
            // the (batch+1)-th end: compaction to it removes the ends before it
            (self.ends.len() == self.batch + 1 && self.ends[0] < at).then_some(at)
        } else {
            // the first batch+1 ends share one time: the next later time is the least step
            (at > self.ends[self.batch]).then_some(at)
        }
    }
}

/// One policy run (design D11): skipped when the clock is far ahead or a
/// writer holds the slot; else batches of compaction to rising horizons
/// up to the target, handing the slot to waiting writers between them.
// @tg: implements:: [[openspec:persistence#Retention policy]]
// @tg: implements:: [[openspec:persistence#Policy runs are batched]]
// @tg: implements:: [[openspec:persistence#Policy runs are idempotent and survive crashes]]
// @tg: implements:: [[openspec:persistence#Clock far ahead skips the run]]
pub fn retention_run<S: Maintained + ?Sized>(s: &S) -> RetentionRun {
    let policy = s.options().retention.clone();
    let now = s.now();
    let last = s.last_commit();
    let horizon = s.horizon();
    let skip = |outcome| RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome };
    // the clock check comes first, for every policy (`Db.retain`)
    let run = if clock_ahead(&policy, now, last) {
        skip(RetentionOutcome::ClockAhead)
    } else if policy.keeps_all() {
        skip(RetentionOutcome::Compacted)
    } else if let Some(mut slot) = s.retention().slot.try_policy() {
        let n = policy.keep_commits.map(|n| n as usize).unwrap_or(0);
        match s.commit_times(n).map(|ts| retention_target(&policy, now, last, &ts)) {
            Err(e) => RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome: RetentionOutcome::Failed(e) },
            Ok(target) => {
                let mut run = RetentionRun { clock: now, target, horizon, removed: 0, outcome: RetentionOutcome::Compacted };
                loop {
                    let step = match s.batch_horizon(target, policy.batch_versions) {
                        Ok(h) => h.max(s.horizon()).min(target),
                        Err(e) => {
                            run.outcome = RetentionOutcome::Failed(e);
                            break;
                        }
                    };
                    let r = if s.is_poisoned() { Err(StoreError::Poisoned) } else { s.compact_locked(step) };
                    match r {
                        Err(e) => {
                            run.outcome = RetentionOutcome::Failed(e);
                            break;
                        }
                        Ok(c) => {
                            run.removed += c.removed;
                            run.horizon = c.horizon;
                            if c.horizon < step {
                                run.outcome = RetentionOutcome::HeldBackByView;
                                break;
                            }
                            if c.horizon >= target {
                                break;
                            }
                        }
                    }
                    slot = s.retention().slot.hand_over(slot);
                }
                run
            }
        }
    } else {
        skip(RetentionOutcome::SkippedWriterOpen)
    };
    *s.retention().last_run.lock().unwrap() = Some(run.clone());
    s.retention().runs.fetch_add(1, Ordering::SeqCst);
    run
}

/// The policy thread, stopped by [`PolicyThread::stop`] or on drop.
pub struct PolicyThread<S: Maintained> {
    store: Arc<S>,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
}

impl<S: Maintained> PolicyThread<S> {
    /// A run after each commit's signal, and one every `check_every` of the
    /// store's `Timer`, never of its clock. Between them the thread sleeps for
    /// as long as the timer allows ([`Timer::sleep_for`]).
    // @tg: implements:: [[openspec:persistence#Policy compaction runs in the background]]
    pub fn start(store: &Arc<S>) -> PolicyThread<S> {
        let (tx, rx) = sync_channel::<()>(1);
        *store.retention().signal.lock().unwrap() = Some(tx);
        let stop = Arc::new(AtomicBool::new(false));
        let (stopped, s) = (stop.clone(), store.clone());
        // the interval counts from open, not from when the thread gets to run
        let opened = store.options().timer.now();
        let handle = std::thread::Builder::new()
            .name("metastrudel-retention".into())
            .spawn(move || {
                let (every, timer) = (s.options().retention.check_every, s.options().timer.clone());
                let mut last_check = opened;
                while !stopped.load(Ordering::SeqCst) {
                    let left = every.saturating_sub(timer.now().saturating_duration_since(last_check));
                    let woke = match rx.recv_timeout(timer.sleep_for(left)) {
                        Ok(()) => true,
                        Err(RecvTimeoutError::Timeout) => false,
                        // the store is closing
                        Err(RecvTimeoutError::Disconnected) => break,
                    };
                    let due = timer.now().saturating_duration_since(last_check) >= every;
                    if !(woke || due) {
                        continue;
                    }
                    if due {
                        last_check = timer.now();
                    }
                    let run = retention_run(&*s);
                    let stop_now = matches!(
                        run.outcome,
                        RetentionOutcome::Failed(StoreError::Poisoned)
                            | RetentionOutcome::Failed(StoreError::Storage { applied: Applied::Unknown, .. })
                    );
                    if stop_now {
                        break;
                    }
                }
            })
            .expect("the retention thread starts");
        PolicyThread { store: store.clone(), stop, handle: Some(handle) }
    }

    /// Stop the thread; a run in progress finishes first.
    pub fn stop(&mut self) {
        if let Some(h) = self.handle.take() {
            self.stop.store(true, Ordering::SeqCst);
            // closing the channel wakes the thread
            *self.store.retention().signal.lock().unwrap() = None;
            let _ = h.join();
        }
    }
}

impl<S: Maintained> Drop for PolicyThread<S> {
    fn drop(&mut self) {
        self.stop();
    }
}
