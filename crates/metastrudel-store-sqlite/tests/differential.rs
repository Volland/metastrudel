//! The differential with compaction, reopen and retain steps on the SQLite
//! store (add-persistent-stores 9.1, 9.5): each generated case runs on a fresh
//! database, `reopen` closes and reopens it, and `retain` runs
//! `apply_retention` under the step's policy.
//!
//! `cargo test -p metastrudel-store-sqlite --features differential --release --test differential -- --nocapture`
#![cfg(feature = "differential")]

mod fixture;
use fixture::SqliteFixture;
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
    let f = SqliteFixture::default();
    let scratch = Scratch::new("sqlite-differential");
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
    eprintln!("differential (sqlite): {t:?}");
    t
}

fn cases() -> u32 {
    std::env::var("DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(200)
}

// @tg: verifies:: [[openspec:persistence#Differential testing with reopen and compaction#Durable store agrees with the reference]] {level: differential}
// @tg: verifies:: [[openspec:store#Compaction preserves views at or above the horizon#Views after the horizon are unchanged]] {level: differential}
// @tg: verifies:: [[openspec:store#Commits after compaction#Accepted delta is accepted after compaction]] {level: differential}
#[test]
fn sqlite_store_with_compaction_and_reopen_agrees_with_metastrudel_ref() {
    let t = run(cases(), diff::Steps { retain: false });
    assert!(t.removing > 0, "no compaction removed a version");
    assert!(t.reopens >= t.cases, "fewer than one reopen per case: {t:?}");
}

// @tg: verifies:: [[openspec:persistence#Retention target]] {level: differential}
#[test]
fn sqlite_retain_steps_agree_with_metastrudel_ref() {
    let t = run(cases(), diff::Steps { retain: true });
    assert!(t.retains > 0 && t.removing > 0, "no retain step removed a version: {t:?}");
}
