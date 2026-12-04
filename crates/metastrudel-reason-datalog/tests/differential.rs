//! The differential of the Datalog reasoner against `metastrudel-ref serve`
//! (add-reasoning task 5.2, design D11): proptest draws the choice vectors
//! that drive the generator of `metastrudel_ref_bridge::reason_diff`, which
//! builds data and a stratified rule base, encodes the rule texts with
//! `LeanCodec` and commits the `q:` Elements. The reference answers the case's
//! `solves`; the in-memory store replays the same commits, and
//! `DatalogReasoner` solves over its view the rule base `rule_base` collects
//! through the same codec. Error kinds, outcomes, answer sets and routes must
//! be equal. The run reports what the cases exercised and fails when a
//! required feature is never hit.
//!
//! The reference's naive evaluation takes from milliseconds to seconds a
//! case, so the cases run on `DIFF_JOBS` threads (default 6), each with its
//! own `metastrudel-ref serve` process, and are not shrunk: a divergence
//! prints the case as a format 1 vector (`cargo xtask save-vector`) and its
//! choice vector (`DIFF_REPLAY`).
//!
//! `cargo test -p metastrudel-reason-datalog --features differential --release --test differential -- --nocapture`
//! (`DIFF_CASES=n` for another case count, `DIFF_RANDOM=1` for new seeds).
#![cfg(feature = "differential")]

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::{
    rule_base, Budget, BudgetMeter, CancelToken, CollectFailure, Goal, Outcome, ReasonError, Reasoner, RuleBase,
    Solutions,
};
use metastrudel_core::{OpenStore, ReadView, Scope, Store};
use metastrudel_reason_datalog::DatalogReasoner;
use metastrudel_ref_bridge::reason_diff::{self, Case, GArg, SolveSpec, Tally};
use metastrudel_ref_bridge::RefProcess;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use metastrudel_types::{external_under_negation, ViewTyper};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, TestRunner};
use serde_json::Value as J;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

fn codec() -> LeanCodec {
    LeanCodec::new().expect("the Lean pool starts")
}

/// The case's commits on a fresh in-memory store (every one must be accepted).
fn replay(case: &Case) -> Result<Harness<MemStore>, String> {
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (i, (d, t)) in case.commits.iter().enumerate() {
        h.commit(d, *t).map_err(|v| format!("the store rejected generated commit {i}: {v:?}"))?;
    }
    Ok(h)
}

/// The reasoner's answer to one solve, over the store's view as of the solve.
fn solve(h: &Harness<MemStore>, codec: &LeanCodec, s: &SolveSpec) -> Result<Solutions, ReasonError> {
    let at = vectors::resolve(h.store.last_commit(), &s.as_of).expect("as-of within the commits");
    let view = h.store.view(at).expect("a view");
    let goal = Goal {
        pred: s.pred,
        args: s
            .args
            .iter()
            .map(|a| match a {
                GArg::Var(v) => Slot::Var(*v),
                GArg::Term(t) => Slot::Term(t.clone()),
            })
            .collect(),
    };
    let rules: RuleBase = match rule_base(&view, codec, goal.clause()) {
        Ok(rb) => rb,
        Err(CollectFailure::Error(e)) => return Err(e),
        Err(CollectFailure::Failed(f)) => {
            return Ok(Solutions { answers: vec![], outcome: Outcome::Failed(f), steps_used: 0, notes: vec![], routes: vec![] })
        }
    };
    let reasoner = DatalogReasoner::new(Arc::new(ViewTyper::new()))
        .with_ext_check(Arc::new(|rb: &RuleBase, v: &dyn ReadView| external_under_negation(rb, v)));
    let scope = s.scope.map_or(Scope::All, Scope::Ctx);
    let budget = BudgetMeter::new(Budget { steps: reason_diff::STEP_LIMIT, ..Budget::default() });
    reasoner.solve(&rules, &goal, scope, &view, &budget, &CancelToken::new())
}

/// Generate one case and compare every solve of it.
fn check(ch: &[u32], codec: &LeanCodec, reference: &mut RefProcess, tally: &Mutex<Tally>) -> Result<(), String> {
    let case = reason_diff::generate(ch, codec)?;
    let t0 = std::time::Instant::now();
    let (req, lean, replies) = reason_diff::ask_reference(&case, &mut |r| reference.ask(r))?;
    let t1 = std::time::Instant::now();
    let h = replay(&case)?;
    let mut compared = Vec::new();
    for (s, reply) in case.solves.iter().zip(&replies) {
        let Some(expected) = reason_diff::ref_reply(reply) else {
            compared.push(None);
            continue;
        };
        let got = reason_diff::rust_reply(&solve(&h, codec, s));
        if got != expected {
            return Err(reason_diff::divergence(&case, &req, &lean, s, &expected, &got));
        }
        if s.error_expected && expected.get("error").is_none() {
            return Err(format!("solve {} should be an error: {expected}", s.name));
        }
        compared.push(Some(expected));
    }
    let mut t = tally.lock().unwrap();
    t.cases += 1;
    for ((s, reply), cmp) in case.solves.iter().zip(&replies).zip(&compared) {
        t.solves += 1;
        match cmp {
            Some(cmp) => t.count(&case, s, reply, cmp),
            None => t.not_run += 1,
        }
    }
    if std::env::var_os("DIFF_TIMING").is_some() {
        eprintln!("timing: reference {:?}, reasoner {:?}", t1 - t0, t1.elapsed());
        if (t1 - t0).as_secs() >= 5 {
            let texts: Vec<String> = case.texts.iter().map(|(h, t)| format!("-- {h:?}\n{t}")).collect();
            let demanded: Vec<usize> = replies.iter().map(|r| r["demanded"].as_array().map_or(0, |a| a.len())).collect();
            eprintln!("slow case: {:?} demanded {demanded:?}\n{}", case.features, texts.join("\n"));
        }
    }
    Ok(())
}

/// `cases` choice vectors from proptest's runner (deterministic unless `DIFF_RANDOM`).
fn choice_vectors(cases: u32) -> Vec<Vec<u32>> {
    let config = Config { cases, failure_persistence: None, ..Config::default() };
    let mut runner = if std::env::var_os("DIFF_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(
            config,
            proptest::test_runner::TestRng::deterministic_rng(proptest::test_runner::RngAlgorithm::ChaCha),
        )
    };
    let strategy = prop::collection::vec(any::<u32>(), 256..1024);
    (0..cases).map(|_| strategy.new_tree(&mut runner).unwrap().current()).collect()
}

/// Run every choice vector on `jobs` threads; the first divergence (with its
/// choice vector) stops the run.
fn run(chs: &[Vec<u32>], jobs: usize) -> (Tally, Option<String>) {
    let codec = codec();
    let tally = Mutex::new(Tally::default());
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let failure = Mutex::new(None);
    std::thread::scope(|sc| {
        for _ in 0..jobs.max(1) {
            sc.spawn(|| {
                let mut reference = RefProcess::start();
                while !stop.load(Ordering::SeqCst) {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    let Some(ch) = chs.get(i) else { break };
                    if let Err(e) = check(ch, &codec, &mut reference, &tally) {
                        stop.store(true, Ordering::SeqCst);
                        failure.lock().unwrap().get_or_insert(format!("case {i}: {e}\nCHOICES: {ch:?}"));
                    }
                }
            });
        }
    });
    (tally.into_inner().unwrap(), failure.into_inner().unwrap())
}

fn env_num(k: &str, d: usize) -> usize {
    std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

// @tg: verifies:: [[openspec:reasoning#Datalog engine agrees with the reference#Generated programs agree]] {level: differential}
#[test]
fn datalog_reasoner_agrees_with_metastrudel_ref() {
    let cases = env_num("DIFF_CASES", 1000) as u32;
    let t0 = std::time::Instant::now();
    let (t, failure) = run(&choice_vectors(cases), env_num("DIFF_JOBS", 6));
    if let Some(f) = failure {
        panic!("{f}");
    }
    eprintln!("differential (reasoning) in {:.1?}: {}", t0.elapsed(), t.report());
    assert_eq!(t.cases, cases as usize);
    // the reference runs nearly every generated rule base: they are stratified fragment programs
    assert!(t.not_run * 20 <= t.solves, "more than 5% of solves not run by the reference: {t:?}");
    let missing = t.missing();
    assert!(missing.is_empty(), "features never hit: {missing:?}\n{}", t.report());
}

/// Replay one choice vector (`DIFF_REPLAY=<file with [u32, ...]>`, the
/// `CHOICES:` line of a failure) and print its rule texts.
#[test]
#[ignore]
fn replay_choices() {
    let text = std::fs::read_to_string(std::env::var("DIFF_REPLAY").unwrap()).unwrap();
    let ch: Vec<u32> = serde_json::from_str(text.trim().trim_start_matches("CHOICES: ")).unwrap();
    let case = reason_diff::generate(&ch, &codec()).unwrap();
    for (h, t) in &case.texts {
        eprintln!("-- in {h:?}:\n{t}");
    }
    let (t, failure) = run(&[ch], 1);
    eprintln!("{t:?}");
    if let Some(f) = failure {
        panic!("{f}");
    }
}

/// A divergence prints the case as a format 1 vector whose request replays
/// the case on the reference and whose expected reply is the reference's.
#[test]
fn divergence_is_captured() {
    let codec = codec();
    let ch: Vec<u32> = (0..512u32).map(|i| i.wrapping_mul(2_654_435_761)).collect();
    let case = reason_diff::generate(&ch, &codec).unwrap();
    let (req, lean, replies) = reason_diff::ask_reference(&case, &mut metastrudel_ref_bridge::ask).unwrap();
    let s = &case.solves[0];
    let expected = reason_diff::ref_reply(&replies[0]).unwrap_or(J::Null);
    let tampered = serde_json::json!({ "outcome": "complete", "answers": [["tampered"]], "routes": [] });
    let msg = reason_diff::divergence(&case, &req, &lean, s, &expected, &tampered);
    let json = msg.split_once("VECTOR: ").unwrap().1;
    let v: J = serde_json::from_str(json).unwrap();
    assert_eq!(v["format"], 1);
    let again = metastrudel_ref_bridge::ask(&v["request"]);
    assert_eq!(again["solves"], v["expected"]["solves"]);
    assert_ne!(reason_diff::ref_reply(&again["solves"][&s.name]), Some(tampered));
}

/// Run one hand-written case (`DIFF_PROBE=<file>`: the rule text, then a last
/// line `name arity [team42|team7|root]`) on both sides and print the replies
/// and the reference's time; the data is drawn from a fixed seed.
#[test]
#[ignore]
fn probe() {
    use metastrudel_ref_bridge::reason_diff::{TEAM42, TEAM7};
    let text = std::fs::read_to_string(std::env::var("DIFF_PROBE").unwrap()).unwrap();
    let (rules, goal) = text.trim_end().rsplit_once('\n').unwrap();
    let g: Vec<&str> = goal.split_whitespace().collect();
    let scope = g.get(2).map(|s| match *s {
        "team42" => TEAM42,
        "team7" => TEAM7,
        _ => metastrudel_core::prelude::ROOT,
    });
    let codec = codec();
    let ch: Vec<u32> = (0..512u32).map(|i| i.wrapping_mul(2_654_435_761)).collect();
    let case = reason_diff::probe(&ch, &codec, rules, g[0], g[1].parse().unwrap(), scope).unwrap();
    let mut reference = RefProcess::start();
    reference.ask(&serde_json::json!({ "format": 1, "commits": [] }));
    let t0 = std::time::Instant::now();
    let (_, _, replies) = reason_diff::ask_reference(&case, &mut |r| reference.ask(r)).unwrap();
    eprintln!("reference in {:?}: {}", t0.elapsed(), replies[0]);
    let h = replay(&case).unwrap();
    eprintln!("reasoner: {}", reason_diff::rust_reply(&solve(&h, &codec, &case.solves[0])));
}

/// The case's commits without the `q:` Elements of its rule texts (the
/// libraries stay): a store that holds the data only.
fn replay_data_only(case: &Case) -> Harness<MemStore> {
    use metastrudel_core::kernel::Op;
    use metastrudel_core::vocab::{is_shipped_id, Q_LIBRARY};
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in &case.commits {
        let kept: Vec<Op> = d
            .iter()
            .filter(|op| match op {
                Op::Assert(e) => !(is_shipped_id(e.ty) && e.ty.0 >= Q_LIBRARY.0 && e.ty != Q_LIBRARY),
                Op::Retract(_) => true,
            })
            .cloned()
            .collect();
        if !kept.is_empty() {
            h.commit(&kept, *t).expect("the data commits");
        }
    }
    h
}

// Every solve of 100 generated cases (add-reasoning task 7.8): with the rule
// base's clauses supplied over the data alone, the answers and outcome equal
// those over the store that holds the clauses.
// @tg: verifies:: [[openspec:reasoning#Solves over supplied clauses#Supplied equals stored]] {level: differential}
#[test]
fn supplied_equals_stored() {
    use metastrudel_core::reason::rule_base_with;
    use metastrudel_core::AsOf;
    let codec = codec();
    let reasoner = DatalogReasoner::new(Arc::new(ViewTyper::new()))
        .with_ext_check(Arc::new(|rb: &RuleBase, v: &dyn ReadView| external_under_negation(rb, v)));
    let (mut solves, mut with_clauses) = (0, 0);
    for ch in choice_vectors(env_num("DIFF_SUPPLIED_CASES", 100) as u32) {
        let case = reason_diff::generate(&ch, &codec).expect("a case");
        let full = replay(&case).expect("the case commits");
        let data = replay_data_only(&case);
        let fv = full.store.view(AsOf::Tx(full.store.last_commit())).unwrap();
        let dv = data.store.view(AsOf::Tx(data.store.last_commit())).unwrap();
        for s in &case.solves {
            let goal = Goal {
                pred: s.pred,
                args: s
                    .args
                    .iter()
                    .map(|a| match a {
                        GArg::Var(v) => Slot::Var(*v),
                        GArg::Term(t) => Slot::Term(t.clone()),
                    })
                    .collect(),
            };
            let Ok(stored) = rule_base(&fv, &codec, goal.clause()) else { continue };
            let supplied = rule_base_with(&dv, &codec, goal.clause(), &stored.clauses).expect("collects");
            assert_eq!(supplied.clauses, stored.clauses, "solve {}", s.name);
            let scope = s.scope.map_or(Scope::All, Scope::Ctx);
            let run = |rb: &RuleBase, v: &(dyn ReadView + Sync)| {
                let budget = BudgetMeter::new(Budget { steps: reason_diff::STEP_LIMIT, ..Budget::default() });
                reasoner.solve(rb, &goal, scope, v, &budget, &CancelToken::new()).map(|mut r| {
                    r.answers.sort();
                    (r.answers, r.outcome)
                })
            };
            let (a, b) = (run(&stored, &fv), run(&supplied, &dv));
            assert_eq!(a.as_ref().map_err(|e| e.kind()), b.as_ref().map_err(|e| e.kind()), "solve {}", s.name);
            solves += 1;
            with_clauses += usize::from(!stored.clauses.is_empty());
        }
    }
    eprintln!("supplied equals stored: {solves} solves, {with_clauses} with clauses");
    assert!(with_clauses > solves / 2, "most solves reach clauses");
}
