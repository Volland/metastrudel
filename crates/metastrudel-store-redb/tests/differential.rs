//! The differential with compaction, reopen and retain steps on the redb
//! store (add-persistent-stores 9.1, 9.5): each generated case runs on a fresh
//! database, `reopen` closes and reopens it, and `retain` runs
//! `apply_retention` under the step's policy.
//!
//! `cargo test -p metastrudel-store-redb --features differential --release --test differential -- --nocapture`
#![cfg(feature = "differential")]

mod fixture;
use fixture::RedbFixture;
use metastrudel_ref_bridge::diff;
use metastrudel_store_conformance::durable::Scratch;
use metastrudel_store_conformance::durable_diff::DurableTarget;
use metastrudel_store_conformance::vectors;
use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError, TestRunner};
use std::sync::Mutex;

fn run(cases: u32, steps: diff::Steps) -> diff::Tally {
    let config = Config { cases, failure_persistence: None, ..Config::default() };
    let mut runner = if std::env::var_os("DIFF_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(
            config,
            proptest::test_runner::TestRng::deterministic_rng(proptest::test_runner::RngAlgorithm::ChaCha),
        )
    };
    let f = RedbFixture::default();
    let scratch = Scratch::new("redb-differential");
    let tally = Mutex::new(diff::Tally::default());
    let result = runner.run(&prop::collection::vec(any::<u32>(), 64..512), |ch| {
        let case = diff::generate(&ch, steps).map_err(TestCaseError::fail)?;
        let hash = vectors::hash_named(&case.request.hash).unwrap();
        let mut t = DurableTarget::new(&f, scratch.dir(), hash);
        diff::check(&case, &mut t, &mut tally.lock().unwrap()).map_err(TestCaseError::fail)
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    let t = tally.into_inner().unwrap();
    eprintln!("differential (redb): {t:?}");
    t
}

fn cases() -> u32 {
    std::env::var("DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(200)
}

// @tg: verifies:: [[openspec:persistence#Differential testing with reopen and compaction#Durable store agrees with the reference]] {level: differential}
// @tg: verifies:: [[openspec:store#Compaction preserves views at or above the horizon#Views after the horizon are unchanged]] {level: differential}
// @tg: verifies:: [[openspec:store#Commits after compaction#Accepted delta is accepted after compaction]] {level: differential}
#[test]
fn redb_store_with_compaction_and_reopen_agrees_with_metastrudel_ref() {
    let t = run(cases(), diff::Steps { retain: false });
    assert!(t.removing > 0, "no compaction removed a version");
    assert!(t.reopens >= t.cases, "fewer than one reopen per case: {t:?}");
}

// @tg: verifies:: [[openspec:persistence#Retention target]] {level: differential}
#[test]
fn redb_retain_steps_agree_with_metastrudel_ref() {
    let t = run(cases(), diff::Steps { retain: true });
    assert!(t.retains > 0 && t.removing > 0, "no retain step removed a version: {t:?}");
}

/// A deliberately broken durable store: it forgets its horizon on reopen.
struct Forgetful<T> {
    t: T,
    forgot: bool,
}

impl<T: vectors::Target> vectors::Target for Forgetful<T> {
    fn commit(&mut self, d: &metastrudel_core::Delta, clock: metastrudel_core::Timestamp, checker: &str)
        -> Result<metastrudel_core::CommitResult, Vec<metastrudel_core::Violation>> {
        self.t.commit(d, clock, checker)
    }
    fn last(&self) -> metastrudel_core::Timestamp {
        self.t.last()
    }
    fn scan(&self, at: metastrudel_core::AsOf, p: &metastrudel_core::ScanPattern) -> Option<Vec<metastrudel_core::Element>> {
        self.t.scan(at, p)
    }
    fn lookup(&self, at: metastrudel_core::AsOf, id: metastrudel_core::Id) -> Option<Option<metastrudel_core::Element>> {
        self.t.lookup(at, id)
    }
    fn horizon(&self) -> metastrudel_core::Timestamp {
        if self.forgot { metastrudel_core::MIN_TIMESTAMP } else { self.t.horizon() }
    }
    fn compact(&mut self, h: metastrudel_core::Timestamp)
        -> Option<Result<metastrudel_core::Compaction, metastrudel_core::StoreError>> {
        self.forgot = false;
        self.t.compact(h)
    }
    fn reopen(&mut self) {
        self.t.reopen();
        self.forgot = true;
    }
}

// @tg: verifies:: [[openspec:persistence#Differential testing with reopen and compaction#Divergence with a reopen is captured]] {level: differential}
#[test]
fn divergence_with_a_reopen_is_captured() {
    let f = RedbFixture::default();
    let scratch = Scratch::new("redb-divergence");
    // every shrink step is a reference round trip: a few dozen keep the test short
    let config = Config { cases: 200, max_shrink_iters: 24, failure_persistence: None, ..Config::default() };
    let mut runner = TestRunner::new_with_rng(
        config,
        proptest::test_runner::TestRng::deterministic_rng(proptest::test_runner::RngAlgorithm::ChaCha),
    );
    let result = runner.run(&prop::collection::vec(any::<u32>(), 64..512), |ch| {
        let case = diff::generate(&ch, diff::Steps { retain: false }).map_err(TestCaseError::fail)?;
        let hash = vectors::hash_named(&case.request.hash).unwrap();
        let mut t = Forgetful { t: DurableTarget::new(&f, scratch.dir(), hash), forgot: false };
        diff::check(&case, &mut t, &mut diff::Tally::default()).map_err(TestCaseError::fail)
    });
    let msg = match result {
        Err(proptest::test_runner::TestError::Fail(m, _)) => m.to_string(),
        other => panic!("forgetting the horizon on reopen must diverge: {other:?}"),
    };
    eprintln!("{msg}");
    // the printed vector holds the shrunk sequence, its reopen step included,
    // and a correct store replays it to the reference's reply
    let json = msg.split_once("VECTOR: ").expect("a VECTOR line").1;
    let v: serde_json::Value = serde_json::Deserializer::from_str(json).into_iter().next().unwrap().unwrap();
    assert_eq!(v["format"], 3);
    let request = vectors::parse_request(&v["request"]).unwrap();
    assert!(request.steps().contains(&vectors::Step::Reopen), "the vector keeps its reopen step");
    let got = vectors::normalise(metastrudel_store_conformance::durable_diff::replay(&f, scratch.dir(), &request));
    assert_eq!(got, vectors::normalise(v["expected"].clone()), "a correct store replays the captured vector");
}
