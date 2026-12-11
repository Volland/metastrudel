//! The agreement law and routing, by proptest (add-reasoning 7.2, 7.3).
//!
//! 7.2: generated fragment rule bases on acyclic and cyclic data, solved on Datalog and with every
//! SCC forced to lean-elpi: equal answer sets when lean-elpi completes, a subset when it is
//! exhausted (left recursion over a cycle does not stop on lean-elpi). The run reports the share of
//! cases where lean-elpi completed and fails below 50%.
//!
//! 7.3: generated mixed programs (some predicates wrapped in `pi`, which routes them to lean-elpi,
//! the rest on Datalog), solved routed and with everything forced to lean-elpi on acyclic data: the
//! same answers.
//!
//! `cargo test -p metastrudel-ref-bridge --release --test reasoning_agreement -- --nocapture`
//! (`AGREE_CASES=n`, default 1,000 for 7.2 and 500 for 7.3).

use metastrudel_codec::LeanCodec;
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::route::route;
use metastrudel_core::reason::{
    rule_base, Budget, BudgetMeter, CancelToken, Goal, Outcome, Reasoner, Route, RuleBase,
    Solutions, Typer,
};
use metastrudel_core::{Id, OpenStore, ReadView, Scope, Store, Term};
use metastrudel_engine::{datalog_part, RoutedReasoner};
use metastrudel_reason_datalog::DatalogReasoner;
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::gen::Choices;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use metastrudel_types::ViewTyper;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::BTreeSet;
use std::sync::Arc;

const PREDS: usize = 3;
fn steps() -> u64 {
    std::env::var("AGREE_STEPS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(10_000)
}

struct Case {
    h: Harness<MemStore>,
    rb: RuleBase,
    goal: Goal,
    text: String,
    cyclic: bool,
}

/// `p0..p2` over `depends_on` and `knows`: a predicate calls only predicates of its own level or
/// below, positively, and strictly below under `\+`, so every rule base is stratified. With
/// `wrap`, a predicate's clauses go under a `pi`, which routes it to lean-elpi.
fn generate(ch: &[u32], codec: &LeanCodec, wrap: bool, acyclic: bool) -> Option<Case> {
    let mut c = Choices { ch, i: 0 };
    let n = 3 + c.next(3);
    let mut links: Vec<(usize, usize)> = Vec::new();
    for _ in 0..2 + c.next(5) {
        let (a, b) = (c.next(n), c.next(n));
        let (a, b) = if acyclic {
            (a.min(b), a.max(b))
        } else {
            (a, b)
        };
        if acyclic && a == b {
            continue;
        }
        links.push((a, b));
    }
    let cyclic = !acyclic
        && links
            .iter()
            .any(|&(a, b)| a == b || links.contains(&(b, a)));
    let goal_pred = c.next(PREDS);
    let wrapped: Vec<bool> = (0..PREDS)
        .map(|i| wrap && (i == goal_pred || c.chance(35)))
        .collect();
    let mut text = String::new();
    for i in 0..PREDS {
        for k in 0..1 + c.next(2) {
            let mut body = vec!["depends_on X Y".to_string()];
            for _ in 0..c.next(3) {
                let j = c.next(i + 1);
                match c.next(4) {
                    0 if j <= i => body.push(format!("p{j} Y")),
                    1 if j < i => body.push(format!("\\+ p{j} X")),
                    2 => body.push("depends_on Y _".into()),
                    _ if i > 0 => body.push(format!("p{} X", c.next(i))),
                    _ => body.push("el X _ _".into()),
                }
            }
            // a recursive clause on the predicate itself now and then
            if k == 1 || c.chance(30) {
                body.push(format!("p{i} Y"));
            }
            let b = body.join(", ");
            if wrapped[i] {
                text.push_str(&format!("p{i} X :- pi z\\ ({b}).\n"));
            } else {
                text.push_str(&format!("p{i} X :- {b}.\n"));
            }
        }
    }
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    let schema = vec![
        rd::atom(rd::L, p::ROOT, metastrudel_core::vocab::Q_LIBRARY),
        rd::atom(rd::TEAM42, p::ROOT, p::CONTEXT),
        rd::atom(rd::DEP, p::ROOT, p::LINK_TYPE),
    ];
    let mut data: Vec<Op> = (0..n)
        .map(|i| rd::atom(rd::node(i), rd::TEAM42, p::NODE))
        .collect();
    for (k, (a, b)) in links.iter().enumerate() {
        data.push(rd::link(
            Id(90_000 + k as u128),
            rd::TEAM42,
            rd::DEP,
            rd::node(*a),
            Term::Ref(rd::node(*b)),
        ));
    }
    let ns = rd::names(n, &[]);
    let rules = rd::encode(codec, rd::L, &text, &ns).ok()?;
    for (d, t) in [(schema, 100), (data, 200), (rules, 300)] {
        h.commit(&d, t).ok()?;
    }
    let pred = rd::pred_id(codec, rd::L, &format!("p{goal_pred}"), 1).ok()?;
    let goal = Goal {
        pred,
        args: vec![Slot::Var(0)],
    };
    let view = h
        .store
        .view(vectors::resolve(
            h.store.last_commit(),
            &vectors::AsOfSpec {
                tx: None,
                valid: None,
            },
        )?)
        .ok()?;
    let rb = rule_base(&view, codec, goal.clause()).ok()?;
    drop(view);
    Some(Case {
        h,
        rb,
        goal,
        text,
        cyclic,
    })
}

fn view_of(c: &Case) -> impl ReadView + '_ {
    let at = vectors::resolve(
        c.h.store.last_commit(),
        &vectors::AsOfSpec {
            tx: None,
            valid: None,
        },
    )
    .unwrap();
    c.h.store.view(at).unwrap()
}

fn typer() -> Arc<dyn Typer> {
    Arc::new(ViewTyper::new())
}

fn budget() -> BudgetMeter {
    BudgetMeter::new(Budget {
        steps: steps(),
        ..Budget::default()
    })
}

fn set(s: &Solutions) -> BTreeSet<Vec<Term>> {
    s.answers.iter().cloned().collect()
}

fn choice_vectors(cases: u32) -> Vec<Vec<u32>> {
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner = if std::env::var_os("DIFF_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha))
    };
    let strategy = prop::collection::vec(any::<u32>(), 64..256);
    (0..cases)
        .map(|_| strategy.new_tree(&mut runner).unwrap().current())
        .collect()
}

fn cases_env(default: u32) -> u32 {
    std::env::var("AGREE_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

// @tg: verifies:: [[openspec:reasoning#Engines agree where lean-elpi terminates#Terminating program agrees]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Partial answers#Partial lean-elpi answers are sound]] {level: differential}
#[test]
fn datalog_and_lean_elpi_agree_where_lean_elpi_terminates() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let elpi = ElpiReasoner::new().unwrap().forced();
    let (mut run, mut completed, mut exhausted, mut cyclic_cases, mut nonempty) =
        (0u32, 0u32, 0u32, 0u32, 0u32);
    for (i, ch) in choice_vectors(cases_env(1000)).iter().enumerate() {
        let Some(case) = generate(ch, &codec, false, i % 2 == 0) else {
            continue;
        };
        if std::env::var_os("AGREE_LOG").is_some() {
            eprintln!("case {i} (cyclic: {}):\n{}", case.cyclic, case.text);
        }
        let view = view_of(&case);
        let part = datalog_part(&case.rb, &route(&case.rb));
        let d = DatalogReasoner::new(typer())
            .solve(
                &part,
                &case.goal,
                Scope::Ctx(rd::TEAM42),
                &view,
                &BudgetMeter::default(),
                &CancelToken::new(),
            )
            .expect("a datalog solve");
        assert_eq!(d.outcome, Outcome::Complete, "case {i}:\n{}", case.text);
        let e = elpi
            .solve(
                &case.rb,
                &case.goal,
                Scope::Ctx(rd::TEAM42),
                &view,
                &budget(),
                &CancelToken::new(),
            )
            .unwrap_or_else(|e| panic!("case {i}: {e:?}\n{}", case.text));
        run += 1;
        cyclic_cases += case.cyclic as u32;
        nonempty += !d.answers.is_empty() as u32;
        match e.outcome {
            Outcome::Complete => {
                completed += 1;
                assert_eq!(
                    set(&e),
                    set(&d),
                    "case {i}: lean-elpi completed with other answers\n{}",
                    case.text
                );
            }
            Outcome::Exhausted => {
                exhausted += 1;
                assert!(
                    set(&e).is_subset(&set(&d)),
                    "case {i}: lean-elpi's partial answers are not Datalog's\n{}",
                    case.text
                );
            }
            o => panic!("case {i}: unexpected outcome {o:?}"),
        }
    }
    eprintln!("agreement: {run} cases, {completed} completed, {exhausted} exhausted, {cyclic_cases} cyclic, {nonempty} with answers");
    assert!(
        run >= 10 || cases_env(1000) < 10,
        "too few cases generated: {run}"
    );
    assert!(
        completed * 2 >= run,
        "lean-elpi completed in fewer than half the cases: {completed} of {run}"
    );
}

// @tg: verifies:: [[openspec:reasoning#Routing preserves answers#Mixed program]] {level: differential}
#[test]
fn routed_and_all_on_lean_elpi_agree_on_mixed_programs() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let elpi = ElpiReasoner::new().unwrap();
    let routed = RoutedReasoner::new().with_lean_elpi(Arc::new(ElpiReasoner::new().unwrap()));
    let (mut run, mut mixed, mut nonempty, mut compared, mut gave_up) =
        (0u32, 0u32, 0u32, 0u32, 0u32);
    for (i, ch) in choice_vectors(cases_env(500)).iter().enumerate() {
        let Some(case) = generate(ch, &codec, true, true) else {
            continue;
        };
        let view = view_of(&case);
        let routes = route(&case.rb);
        let both = routes.iter().any(|(_, r)| *r == Route::Datalog)
            && routes.iter().any(|(_, r)| *r == Route::LeanElpi);
        let a = routed
            .solve(
                &case.rb,
                &case.goal,
                Scope::Ctx(rd::TEAM42),
                &view,
                &BudgetMeter::new(Budget {
                    steps: steps(),
                    ..Budget::default()
                }),
                &CancelToken::new(),
            )
            .unwrap_or_else(|e| panic!("case {i}: routed {e:?}\n{}", case.text));
        let b = elpi
            .clone()
            .forced()
            .solve(
                &case.rb,
                &case.goal,
                Scope::Ctx(rd::TEAM42),
                &view,
                &budget(),
                &CancelToken::new(),
            )
            .unwrap_or_else(|e| panic!("case {i}: forced {e:?}\n{}", case.text));
        run += 1;
        mixed += both as u32;
        nonempty += !a.answers.is_empty() as u32;
        match (&a.outcome, &b.outcome) {
            (Outcome::Complete, Outcome::Complete) => {
                compared += 1;
                assert_eq!(
                    set(&a),
                    set(&b),
                    "case {i}: routed and all-lean-elpi differ\n{}",
                    case.text
                );
            }
            // lean-elpi's resolution does not stop within the step limit on a program that is
            // exponential without tabling: what it found is still sound
            (Outcome::Exhausted, _) | (_, Outcome::Exhausted) => {
                gave_up += 1;
            }
            (x, y) => panic!("case {i}: outcomes {x:?} and {y:?}\n{}", case.text),
        }
    }
    eprintln!("routing: {run} cases, {mixed} mixed, {compared} compared, {gave_up} exhausted, {nonempty} with answers");
    assert!(
        compared * 2 >= run,
        "fewer than half the programs finished on both sides: {compared} of {run}"
    );
    assert!(run >= 10 || cases_env(500) < 10);
    assert!(
        mixed * 10 >= run * 2,
        "fewer than a fifth of the programs were mixed: {mixed} of {run}"
    );
}
