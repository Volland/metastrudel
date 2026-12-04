//! Generated differential testing (`openspec:store#Generated differential testing`):
//! proptest generates sequences of commits from the prelude, runs them on the
//! in-memory store and on `metastrudel-ref serve`, and requires identical
//! outcomes, all 64 scan-pattern combinations included. Every kernel check
//! runs on the Rust state after every accepted commit.
//!
//! `cargo test -p metastrudel-store-mem --features differential --release -- --nocapture`
#![cfg(feature = "differential")]

use metastrudel_core::kernel::{self, live_set};
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, AsOfSpec, Request, ScanSpec};
use metastrudel_store_mem::MemStore;
use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError, TestRunner};
use std::collections::BTreeMap;
use std::sync::Mutex;

mod gen;
use gen::*;

struct Case {
    request: Request,
    accepted: usize,
    commits: usize,
}

fn generate(ch: &[u32]) -> Result<Case, String> {
    let mut c = Choices { ch, i: 0 };
    let hash_name = if c.chance(30) { "weak8" } else { "blake3" };
    let mut w = World {
        g: metastrudel_core::vocab::base(),
        hash: vectors::hash_named(hash_name).unwrap(),
        next: 1_000_000,
        clock: 0,
    };
    let n_commits = 1 + c.next(10);
    let mut commits = Vec::new();
    let mut accepted = 0;
    for _ in 0..n_commits {
        w.clock = if c.chance(10) {
            w.clock - 5
        } else {
            w.clock + 100
        };
        let mut d = Vec::new();
        let fault = c.chance(25);
        for k in 0..1 + c.next(2) {
            d.extend(action(&mut w, &mut c, fault && k == 0));
        }
        d.truncate(20);
        if live_set(&w.g).len() > 230 {
            d.clear();
        }
        if let Ok((g, _)) = kernel::commit_graph(w.hash, &w.g, &d, w.clock) {
            kernel::wf_check(w.hash, &g)
                .map_err(|e| format!("Rust state not well-formed after {d:?}: {e}"))?;
            w.g = g;
            accepted += 1;
        }
        commits.push((d, w.clock));
    }
    // all 64 combinations of the six scan constraints, as of the last commit
    let s = w.live();
    let client = w.client();
    let ty = client
        .iter()
        .find(|e| e.ty == p::TYPE)
        .map(|e| e.id)
        .unwrap_or(p::TYPE);
    let x = client
        .iter()
        .find(|e| e.is_atom() && e.ty != p::TYPE)
        .map(|e| e.id)
        .unwrap_or(p::ROOT);
    let m = client
        .iter()
        .find(|e| s.is_context(e.id))
        .map(|e| e.id)
        .unwrap_or(p::ROOT);
    let scans = (0u32..64)
        .map(|mask| ScanSpec {
            name: format!("p{mask}"),
            as_of: AsOfSpec {
                tx: None,
                valid: None,
            },
            pattern: ScanPattern {
                shape: (mask & 1 != 0).then_some(Shape::Atom),
                home: (mask & 2 != 0).then_some(p::ROOT),
                ty: (mask & 4 != 0).then_some(TyFilter::WithSubtypes(ty)),
                subject: (mask & 8 != 0).then_some(x),
                object: (mask & 16 != 0).then_some(Term::Ref(x)),
                member_of: (mask & 32 != 0).then_some(m),
            },
        })
        .collect();
    Ok(Case {
        request: Request {
            hash: hash_name.into(),
            commits,
            scans,
            lookups: vec![],
            decodes: vec![],
            ..Request::default()
        },
        accepted,
        commits: n_commits,
    })
}

/* ---------- the property ---------- */

#[derive(Default)]
struct Tally {
    commits: usize,
    accepted: usize,
    rules: BTreeMap<String, usize>,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

fn check(ch: &[u32]) -> Result<(), TestCaseError> {
    let case = generate(ch).map_err(TestCaseError::fail)?;
    let req = vectors::request_j(&case.request);
    let lean = vectors::normalise(metastrudel_ref_bridge::ask(&req));
    let hash = vectors::hash_named(&case.request.hash).unwrap();
    let mut h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    let rust = vectors::normalise(vectors::run_request(&mut h, &case.request));
    compare(&req, &lean, &rust).map_err(TestCaseError::fail)?;
    let mut t = TALLY.lock().unwrap();
    let t = t.get_or_insert_with(Tally::default);
    t.commits += case.commits;
    t.accepted += case.accepted;
    for c in lean["commits"].as_array().unwrap() {
        for v in c["result"]["err"].as_array().into_iter().flatten() {
            *t.rules
                .entry(v["rule"].as_str().unwrap().to_string())
                .or_default() += 1;
        }
    }
    Ok(())
}

/// Compare the two replies; on a divergence, the message carries the case in vector format.
fn compare(
    req: &serde_json::Value,
    lean: &serde_json::Value,
    rust: &serde_json::Value,
) -> Result<(), String> {
    if lean == rust {
        return Ok(());
    }
    let vector = serde_json::json!({ "format": 1, "capability": "regressions", "requirement": "generated",
        "scenario": "divergence", "request": req, "expected": lean });
    Err(format!(
        "Rust and metastrudel-ref diverge.\nVECTOR: {}",
        vector
    ))
}

// @tg: verifies:: [[openspec:store#Generated differential testing#Divergence is captured]] {level: differential}
#[test]
fn divergence_is_captured() {
    let ch: Vec<u32> = (0..256u32).map(|i| i.wrapping_mul(2_654_435_761)).collect();
    let case = generate(&ch).unwrap();
    let req = vectors::request_j(&case.request);
    let lean = vectors::normalise(metastrudel_ref_bridge::ask(&req));
    let mut tampered = lean.clone();
    tampered["commits"][0]["result"] =
        serde_json::json!({ "ok": { "tx": "-1", "asserted": [], "retracted": [], "noops": [] } });
    let msg = compare(&req, &lean, &tampered).unwrap_err();
    let json = msg.split_once("VECTOR: ").unwrap().1;
    let v: serde_json::Value = serde_json::from_str(json).unwrap();
    // the printed vector replays the case, and its expected outcome is the reference's
    let request = vectors::parse_request(&v["request"]).unwrap();
    let hash = vectors::hash_named(&request.hash).unwrap();
    let mut h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    assert_eq!(
        vectors::normalise(vectors::run_request(&mut h, &request)),
        v["expected"]
    );
    assert_ne!(v["expected"], tampered);
}

// @tg: verifies:: [[openspec:store#Generated differential testing]] {level: differential}
// @tg: verifies:: [[openspec:kernel#Well-formed graphs#Reachable graphs stay well-formed]] {level: differential}
// @tg: verifies:: [[openspec:kernel#Commits preserve the past#Past as-of read is stable]] {level: differential}
#[test]
fn rust_store_agrees_with_metastrudel_ref() {
    let cases: u32 = std::env::var("DIFF_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1000);
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    // Deterministic by default so CI is reproducible; DIFF_RANDOM=1 explores new seeds.
    let mut runner = if std::env::var_os("DIFF_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(
            config,
            proptest::test_runner::TestRng::deterministic_rng(
                proptest::test_runner::RngAlgorithm::ChaCha,
            ),
        )
    };
    let result = runner.run(&prop::collection::vec(any::<u32>(), 64..512), |ch| {
        check(&ch)
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    let t = TALLY.lock().unwrap().take().unwrap_or_default();
    let share = t.accepted as f64 / t.commits.max(1) as f64;
    eprintln!(
        "differential: {cases} cases, {} commits, {:.1}% accepted",
        t.commits,
        100.0 * share
    );
    for r in RuleId::ALL {
        eprintln!(
            "  {:<14} {}",
            r.name(),
            t.rules.get(r.name()).copied().unwrap_or(0)
        );
    }
    assert!(share >= 0.30, "fewer than 30% of commits accepted");
    let missing: Vec<&str> = RuleId::ALL
        .iter()
        .map(|r| r.name())
        .filter(|n| !t.rules.contains_key(*n))
        .collect();
    assert!(missing.is_empty(), "rule ids never hit: {missing:?}");
}

/// Replay a saved choice vector (`DIFF_REPLAY=<file with [u32, ...]>`) and print its commits.
#[test]
#[ignore]
fn replay_choices() {
    let text = std::fs::read_to_string(std::env::var("DIFF_REPLAY").unwrap()).unwrap();
    let ch: Vec<u32> = serde_json::from_str(&text.replace(",]", "]")).unwrap();
    let mut c = Choices { ch: &ch, i: 0 };
    let hash_name = if c.chance(30) { "weak8" } else { "blake3" };
    let mut w = World {
        g: metastrudel_core::vocab::base(),
        hash: vectors::hash_named(hash_name).unwrap(),
        next: 1_000_000,
        clock: 0,
    };
    let n_commits = 1 + c.next(10);
    for _ in 0..n_commits {
        w.clock = if c.chance(10) {
            w.clock - 5
        } else {
            w.clock + 100
        };
        let mut d = Vec::new();
        let fault = c.chance(25);
        for k in 0..1 + c.next(2) {
            d.extend(action(&mut w, &mut c, fault && k == 0));
        }
        d.truncate(20);
        let r = kernel::commit_graph(w.hash, &w.g, &d, w.clock);
        eprintln!(
            "commit at {}: {:?}\n  -> {:?}",
            w.clock,
            d,
            r.as_ref().map(|x| &x.1).map_err(|v| v
                .iter()
                .map(|v| v.rule.name().to_string())
                .collect::<Vec<_>>())
        );
        if let Ok((g, _)) = r {
            if let Err(e) = kernel::wf_check(w.hash, &g) {
                eprintln!("  WF BROKEN: {e}");
            }
            w.g = g;
        }
    }
}

/* ---------- compaction, reopen and retain steps (add-persistent-stores 9.1, 9.5) ---------- */

/// Run `cases` generated format 3 cases (deterministic unless `DIFF_RANDOM`)
/// on the in-memory store, where `reopen` is the identity.
fn maintenance_differential(cases: u32, steps: metastrudel_ref_bridge::diff::Steps) -> metastrudel_ref_bridge::diff::Tally {
    use metastrudel_ref_bridge::diff;
    let config = Config { cases, failure_persistence: None, ..Config::default() };
    let mut runner = if std::env::var_os("DIFF_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(
            config,
            proptest::test_runner::TestRng::deterministic_rng(proptest::test_runner::RngAlgorithm::ChaCha),
        )
    };
    let tally = Mutex::new(diff::Tally::default());
    let result = runner.run(&prop::collection::vec(any::<u32>(), 64..512), |ch| {
        let case = diff::generate(&ch, steps).map_err(TestCaseError::fail)?;
        let hash = vectors::hash_named(&case.request.hash).unwrap();
        let mut h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
        diff::check(&case, &mut h, &mut tally.lock().unwrap()).map_err(TestCaseError::fail)
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    let t = tally.into_inner().unwrap();
    eprintln!("differential (maintenance): {t:?}");
    t
}

// @tg: verifies:: [[openspec:persistence#Differential testing with reopen and compaction#Durable store agrees with the reference]] {level: differential}
// @tg: verifies:: [[openspec:store#Compaction preserves views at or above the horizon#Views after the horizon are unchanged]] {level: differential}
// @tg: verifies:: [[openspec:store#Commits after compaction#Accepted delta is accepted after compaction]] {level: differential}
// @tg: verifies:: [[openspec:store#Compaction keeps the graph well-formed#Retained links keep their endpoints]] {level: differential}
#[test]
fn store_with_compaction_and_reopen_agrees_with_metastrudel_ref() {
    let cases = std::env::var("DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(1000);
    let t = maintenance_differential(cases, metastrudel_ref_bridge::diff::Steps { retain: false });
    assert!(t.removing > 0, "no compaction removed a version");
    assert!(t.reopens >= t.cases, "fewer than one reopen per case: {t:?}");
}

// @tg: verifies:: [[openspec:persistence#Retention target]] {level: differential}
#[test]
fn retain_steps_agree_with_metastrudel_ref() {
    let cases = std::env::var("DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(1000);
    let t = maintenance_differential(cases, metastrudel_ref_bridge::diff::Steps { retain: true });
    assert!(t.retains > 0 && t.removing > 0, "no retain step removed a version: {t:?}");
}
