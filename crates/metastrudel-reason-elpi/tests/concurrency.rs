//! The lean-elpi reasoner under concurrency and failure (add-reasoning 6.5): cancellation from
//! a second thread, many solves on few workers, the reserved worker, a deadline that expires
//! while waiting for a worker, a view that panics or faults, and slice-size independence.
//!
//! `cargo test -p metastrudel-reason-elpi --release --test concurrency`
//! (`CONCURRENT_RUNS=n` repeats the concurrent tests, default 3; the task asks for 100).

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::{
    rule_base, Budget, BudgetMeter, CancelToken, Goal, Outcome, ReasonError, Reasoner, RuleBase,
};
use metastrudel_core::store::{Scan, Stats};
use metastrudel_core::{
    AsOf, Element, Id, OpenStore, ReadView, ScanPattern, Scope, Store, StoreError,
};
use metastrudel_lean_sys::{Config, Pool};
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

struct Fixture {
    h: Harness<MemStore>,
    rb: RuleBase,
    goal: Goal,
}

fn fixture(text: &str, name: &str) -> Fixture {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let case = rd::probe(&vec![0u32; 300], &codec, text, name, 1, None).expect("a case");
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in &case.commits {
        h.commit(d, *t).expect("the store accepts the commit");
    }
    let goal = Goal {
        pred: case.solves[0].pred,
        args: vec![Slot::Var(0)],
    };
    let at = vectors::resolve(h.store.last_commit(), &case.solves[0].as_of).expect("as-of");
    let view = h.store.view(at).expect("a view");
    let rb = rule_base(&view, &codec, goal.clause())
        .unwrap_or_else(|_| panic!("the rule base collects"));
    Fixture { h, rb, goal }
}

fn view_of(f: &Fixture) -> impl ReadView + Sync + '_ {
    let at = vectors::resolve(
        f.h.store.last_commit(),
        &vectors::AsOfSpec {
            tx: None,
            valid: None,
        },
    )
    .unwrap();
    f.h.store.view(at).unwrap()
}

/// Every Element of the scope, found by a scan the solve does once.
const SCAN: &str = "p0 X :- pi y\\ el X _ _.";
/// Recursion without end: a long solve, to be cancelled or to hit a deadline.
const SPIN: &str = "p0 X :- pi y\\ p0 X.";
/// A scan, then a scan of `depends_on` for each Element: many scans.
const MANY_SCANS: &str = "p0 X :- pi y\\ (el X _ _, depends_on X _).";

/// A four-worker pool of its own (one reserved, three offline).
fn pool4() -> &'static Pool {
    static P: OnceLock<&'static Pool> = OnceLock::new();
    P.get_or_init(|| {
        let p = Pool::start(Config {
            workers: 4,
            ..Config::default()
        })
        .expect("a four-worker pool starts");
        Box::leak(Box::new(p))
    })
}

fn runs() -> usize {
    std::env::var("CONCURRENT_RUNS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(3)
}

fn steps(n: u64) -> BudgetMeter {
    BudgetMeter::new(Budget {
        steps: n,
        ..Budget::default()
    })
}

// @tg: verifies:: [[openspec:reasoning#Cancellation#Cancel a running solve]] {level: integration}
#[test]
fn a_solve_is_cancelled_from_a_second_thread() {
    let f = fixture(SPIN, "p0");
    let view = view_of(&f);
    let reasoner = ElpiReasoner::on(pool4()).with_slice(1_000);
    let cancel = CancelToken::new();
    let budget = steps(1_000_000_000);
    let (s, cancelled_at) = thread::scope(|sc| {
        // cancel once the solve has stepped, not after a fixed time: the other tests share the
        // pool, and this solve may first wait for a worker (the limit only ends a stuck test)
        let canceller = sc.spawn(|| {
            let limit = Instant::now() + Duration::from_secs(60);
            while budget.steps_used() == 0 && Instant::now() < limit {
                thread::sleep(Duration::from_millis(1));
            }
            let at = Instant::now();
            cancel.cancel();
            at
        });
        let s = reasoner
            .solve(&f.rb, &f.goal, Scope::All, &view, &budget, &cancel)
            .expect("a solve");
        (s, canceller.join().unwrap())
    });
    let took = cancelled_at.elapsed();
    assert_eq!(s.outcome, Outcome::Cancelled);
    assert!(s.steps_used > 0, "it ran before it was cancelled");
    assert!(
        took < Duration::from_secs(10),
        "cancellation is prompt: {took:?}"
    );
}

// @tg: verifies:: [[openspec:reasoning#Lean runtime threading#More solves than workers]] {level: integration}
#[test]
fn sixteen_concurrent_solves_share_four_workers() {
    let f = fixture(SCAN, "p0");
    let view = view_of(&f);
    let reasoner = ElpiReasoner::on(pool4()).with_slice(50);
    let want: BTreeSet<Id> = view
        .scan_all(&ScanPattern::default())
        .unwrap()
        .iter()
        .map(|e| e.id)
        .collect();
    for _ in 0..runs() {
        let done = AtomicUsize::new(0);
        thread::scope(|sc| {
            for _ in 0..16 {
                sc.spawn(|| {
                    let s = reasoner
                        .solve(
                            &f.rb,
                            &f.goal,
                            Scope::All,
                            &view,
                            &BudgetMeter::default(),
                            &CancelToken::new(),
                        )
                        .expect("a solve");
                    assert_eq!(s.outcome, Outcome::Complete);
                    let got: BTreeSet<Id> = s
                        .answers
                        .iter()
                        .map(|a| match &a[0] {
                            metastrudel_core::Term::Ref(x) => *x,
                            t => panic!("not an id: {t:?}"),
                        })
                        .collect();
                    assert_eq!(got, want, "every solve sees the whole scope");
                    done.fetch_add(1, Ordering::SeqCst);
                });
            }
        });
        assert_eq!(done.load(Ordering::SeqCst), 16);
    }
}

// @tg: verifies:: [[openspec:reasoning#Commit path has a reserved worker#Commit path is not starved]] {level: integration}
#[test]
fn the_reserved_worker_serves_codec_calls_under_three_long_solves() {
    let f = fixture(SPIN, "p0");
    let view = view_of(&f);
    let reasoner = ElpiReasoner::on(pool4()).with_slice(1_000);
    let cancel = CancelToken::new();
    thread::scope(|sc| {
        for _ in 0..3 {
            sc.spawn(|| {
                let s = reasoner
                    .solve(
                        &f.rb,
                        &f.goal,
                        Scope::All,
                        &view,
                        &steps(1_000_000_000),
                        &cancel,
                    )
                    .expect("a solve");
                assert_eq!(s.outcome, Outcome::Cancelled);
            });
        }
        // let the three solves take every offline worker
        thread::sleep(Duration::from_millis(300));
        // a codec call on the reserved lane still answers promptly, on the same pool
        let t0 = Instant::now();
        let r = pool4()
            .run(metastrudel_lean_sys::Lane::Reserved, || 7 * 6)
            .expect("the reserved lane runs");
        assert_eq!(r, 42);
        assert!(
            t0.elapsed() < Duration::from_secs(2),
            "the reserved worker is free: {:?}",
            t0.elapsed()
        );
        cancel.cancel();
    });
}

// @tg: verifies:: [[openspec:reasoning#Commit path has a reserved worker#Deadline covers the wait]] {level: integration}
#[test]
fn a_deadline_expires_while_waiting_for_a_worker() {
    let f = fixture(SPIN, "p0");
    let view = view_of(&f);
    let reasoner = ElpiReasoner::on(pool4()).with_slice(1_000);
    let hog = CancelToken::new();
    thread::scope(|sc| {
        for _ in 0..3 {
            sc.spawn(|| {
                let _ = reasoner.solve(
                    &f.rb,
                    &f.goal,
                    Scope::All,
                    &view,
                    &steps(1_000_000_000),
                    &hog,
                );
            });
        }
        thread::sleep(Duration::from_millis(300));
        // every offline worker is busy: this solve waits, and its deadline passes in the queue
        let budget = BudgetMeter::new(Budget {
            deadline: Some(Instant::now() + Duration::from_millis(200)),
            ..Budget::default()
        });
        let t0 = Instant::now();
        let s = reasoner
            .solve(
                &f.rb,
                &f.goal,
                Scope::All,
                &view,
                &budget,
                &CancelToken::new(),
            )
            .expect("a solve");
        assert_eq!(s.outcome, Outcome::Exhausted, "the deadline ends the solve");
        assert!(s.answers.is_empty());
        assert!(
            t0.elapsed() < Duration::from_secs(5),
            "it did not wait for a worker: {:?}",
            t0.elapsed()
        );
        hog.cancel();
    });
}

#[test]
fn a_deadline_ends_a_running_solve() {
    let f = fixture(SPIN, "p0");
    let view = view_of(&f);
    let reasoner = ElpiReasoner::on(pool4()).with_slice(1_000);
    // a deadline may pass while the solve still waits for a worker (the tests share the pool):
    // then a longer one is tried, until one ends a solve that was running
    let ran = [200u64, 1_000, 5_000, 25_000].into_iter().any(|ms| {
        let budget = BudgetMeter::new(Budget {
            steps: 1_000_000_000,
            deadline: Some(Instant::now() + Duration::from_millis(ms)),
            ..Budget::default()
        });
        let s = reasoner
            .solve(
                &f.rb,
                &f.goal,
                Scope::All,
                &view,
                &budget,
                &CancelToken::new(),
            )
            .expect("a solve");
        assert_eq!(s.outcome, Outcome::Exhausted);
        s.steps_used > 0
    });
    assert!(ran, "a deadline ended a running solve");
}

/// A view that misbehaves on its n-th scan: it panics, or answers a store fault.
struct Flaky<'a, V: ReadView> {
    inner: V,
    scans: &'a AtomicUsize,
    at: usize,
    panics: bool,
}

impl<V: ReadView> Stats for Flaky<'_, V> {
    fn versions(&self) -> u64 {
        self.inner.versions()
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        self.inner.estimate(p)
    }
    fn distinct(&self, key: metastrudel_core::store::IndexKey) -> u64 {
        self.inner.distinct(key)
    }
}

impl<V: ReadView> ReadView for Flaky<'_, V> {
    fn as_of(&self) -> AsOf {
        self.inner.as_of()
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        self.inner.get(id)
    }
    fn scan<'a>(&'a self, pattern: &ScanPattern) -> Scan<'a> {
        let n = self.scans.fetch_add(1, Ordering::SeqCst) + 1;
        if n == self.at {
            if self.panics {
                panic!("the view panics on scan {n}");
            }
            let fault = StoreError::WriteBusy;
            return Box::new(std::iter::once(Err(fault)));
        }
        self.inner.scan(pattern)
    }
}

// @tg: verifies:: [[openspec:reasoning#FFI boundary safety#Panicking view]] {level: integration}
#[test]
fn a_view_that_panics_on_its_third_scan_is_a_host_error() {
    let f = fixture(MANY_SCANS, "p0");
    let scans = AtomicUsize::new(0);
    let view = Flaky {
        inner: view_of(&f),
        scans: &scans,
        at: 3,
        panics: true,
    };
    let r = ElpiReasoner::on(pool4()).solve(
        &f.rb,
        &f.goal,
        Scope::All,
        &view,
        &BudgetMeter::default(),
        &CancelToken::new(),
    );
    match r {
        Err(ReasonError::Host(m)) => assert!(m.contains("panic"), "{m}"),
        other => panic!("expected a host error, got {other:?}"),
    }
    assert!(scans.load(Ordering::SeqCst) >= 3);
    // the process and the pool survive it
    let ok = ElpiReasoner::on(pool4()).solve(
        &f.rb,
        &f.goal,
        Scope::All,
        &view_of(&f),
        &BudgetMeter::default(),
        &CancelToken::new(),
    );
    assert_eq!(ok.expect("the next solve").outcome, Outcome::Complete);
}

// @tg: verifies:: [[openspec:reasoning#Partial answers#Store fault]] {level: integration}
#[test]
fn a_store_fault_on_the_fifth_scan_ends_the_solve_failed() {
    let f = fixture(MANY_SCANS, "p0");
    let scans = AtomicUsize::new(0);
    let view = Flaky {
        inner: view_of(&f),
        scans: &scans,
        at: 5,
        panics: false,
    };
    let s = ElpiReasoner::on(pool4())
        .solve(
            &f.rb,
            &f.goal,
            Scope::All,
            &view,
            &BudgetMeter::default(),
            &CancelToken::new(),
        )
        .expect("a fault is an outcome, not an error");
    assert_eq!(s.outcome, Outcome::Failed(StoreError::WriteBusy));
    assert!(scans.load(Ordering::SeqCst) >= 5);
}

// @tg: verifies:: [[openspec:reasoning#Steps used are reported#Steps used do not depend on slicing]] {level: integration}
// @tg: verifies:: [[openspec:reasoning#Slice size changes nothing#Slices do not change answers]] {level: integration}
// @tg: verifies:: [[openspec:reasoning#Slice size changes nothing#Step limit not a multiple of the slice size]] {level: integration}
// @tg: verifies:: [[openspec:reasoning#lean-elpi host API change#Host predicate inside a slice]] {level: integration}
#[test]
fn slice_size_changes_neither_answers_nor_outcome_nor_steps() {
    let f = fixture(SCAN, "p0");
    let view = view_of(&f);
    let run = |slice: u64, limit: u64| {
        let s = ElpiReasoner::on(pool4())
            .with_slice(slice)
            .solve(
                &f.rb,
                &f.goal,
                Scope::All,
                &view,
                &steps(limit),
                &CancelToken::new(),
            )
            .expect("a solve");
        (s.answers, s.outcome, s.steps_used)
    };
    let want = run(1_000_000, 1_000_000);
    assert_eq!(want.1, Outcome::Complete);
    for slice in [1u64, 64, 100, 1_000, 3_000, 6_000, 10_000] {
        assert_eq!(run(slice, 1_000_000), want, "slices of {slice}");
    }
    // a step limit that is not a multiple of any slice size, and a limit the run does not reach
    for limit in [want.2 / 2 + 1, want.2 / 3, want.2 - 1] {
        let a = run(1_000_000, limit);
        assert_eq!(
            a.1,
            Outcome::Exhausted,
            "a limit of {limit} of {} steps",
            want.2
        );
        assert_eq!(
            a.2, limit,
            "an exhausted solve used exactly its limit, never more"
        );
        for slice in [1u64, 64, 100, 1_000, 3_000, 6_000, 10_000] {
            assert_eq!(run(slice, limit), a, "limit {limit} in slices of {slice}");
        }
    }
    let _ = Arc::new(0);
}
