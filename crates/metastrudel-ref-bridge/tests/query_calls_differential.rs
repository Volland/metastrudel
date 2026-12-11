//! The query differential over Calls (add-reasoning 7.7, `specs/query`): a query whose body mixes
//! a Match with Calls, run by `metastrudel-query`'s executor with one solve per (Call, scope) joined
//! with the run, equals the answers of the same body as one rule `qq X Y :- body.` that the
//! reference (`metastrudel-ref serve`, the perfect model of `Datalog.lean`) solves. Scoped, negated
//! and positive Calls, over generated rule bases and data (acyclic, so every solve finishes).
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test query_calls_differential -- --nocapture`
//! (`QCALL_CASES=n`, default 80: the reference takes a second or so a case).
#![cfg(feature = "differential")]

use metastrudel_codec::LeanCodec;
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{Goal, Match, Query, ScopeRef, Slot};
use metastrudel_core::reason::{Reasoner, RuleBase};
use metastrudel_core::{Id, OpenStore, ReadView, Scope, Store, Term};
use metastrudel_engine::RoutedReasoner;
use metastrudel_query::{answers_with_calls, Outcome, Reasoning, RunOptions};
use metastrudel_ref_bridge::gen::Choices;
use metastrudel_ref_bridge::reason_diff::{self as rd, GArg, SolveSpec};
use metastrudel_ref_bridge::RefProcess;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, AsOfSpec};
use metastrudel_store_mem::MemStore;
use metastrudel_types::{external_under_negation, ViewTyper};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::collections::BTreeSet;
use std::sync::Arc;

const PREDS: usize = 3;

fn dep(s: Slot, o: Slot) -> Goal {
    Goal::Match(Match {
        shape: Some(metastrudel_core::Shape::Link),
        ty: Slot::Term(Term::Ref(rd::DEP)),
        subject: s,
        object: o,
        scope: ScopeRef::Slot(Slot::Term(Term::Ref(rd::TEAM42))),
        ..Match::default()
    })
}

fn v(i: u32) -> Slot {
    Slot::Var(i)
}

/// Rules over `p0..p2` (stratified, calls only downward or to itself), data in team42, and a query
/// body over X (var 0) and Y (var 1) as both the engine's goals and the rule `qq X Y :- text.`
type Commits = Vec<(Vec<Op>, i64)>;

fn generate(
    ch: &[u32],
    codec: &LeanCodec,
    pred_ids: &mut Vec<Id>,
) -> Option<(Harness<MemStore>, Commits, usize, Vec<Goal>, String)> {
    let mut c = Choices { ch, i: 0 };
    let n = 3 + c.next(3);
    let mut links = Vec::new();
    for _ in 0..2 + c.next(5) {
        let (a, b) = (c.next(n), c.next(n));
        if a != b {
            links.push((a.min(b), a.max(b)));
        }
    }
    let mut rules = String::new();
    for i in 0..PREDS {
        for _ in 0..1 + c.next(2) {
            let mut body = vec!["depends_on X Y".to_string()];
            for _ in 0..c.next(2) {
                let j = c.next(i + 1);
                match c.next(3) {
                    0 => body.push(format!("p{j} Y")),
                    1 if j < i => body.push(format!("\\+ p{j} X")),
                    _ => body.push("depends_on Y _".into()),
                }
            }
            if c.chance(30) {
                body.push(format!("p{i} Y"));
            }
            rules.push_str(&format!("p{i} X :- {}.\n", body.join(", ")));
        }
    }
    // the query: depends_on X Y, then Calls over X and Y
    let mut goals = vec![dep(v(0), v(1))];
    let mut text = vec!["depends_on X Y".to_string()];
    let pids: Vec<Id> = (0..PREDS)
        .map(|i| rd::pred_id(codec, rd::L, &format!("p{i}"), 1))
        .collect::<Result<_, _>>()
        .ok()?;
    for _ in 0..1 + c.next(3) {
        let j = c.next(PREDS);
        let var = c.next(2);
        let name = ["X", "Y"][var];
        match c.next(3) {
            0 => {
                goals.push(Goal::Call(pids[j], vec![v(var as u32)]));
                text.push(format!("p{j} {name}"));
            }
            1 => {
                goals.push(Goal::Not {
                    locals: vec![],
                    body: vec![Goal::Call(pids[j], vec![v(var as u32)])],
                });
                text.push(format!("\\+ p{j} {name}"));
            }
            _ => {
                // scoped to team42, as the rule's own scope
                goals.push(Goal::Scoped(
                    Slot::Term(Term::Ref(rd::TEAM42)),
                    vec![Goal::Call(pids[j], vec![v(var as u32)])],
                ));
                text.push(format!("team42 |- p{j} {name}"));
            }
        }
    }
    let qq = format!("qq X Y :- {}.\n", text.join(", "));
    let all_rules = format!("{rules}{qq}");
    pred_ids.clear();
    pred_ids.push(rd::pred_id(codec, rd::L, "qq", 2).ok()?);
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
            Id(95_000 + k as u128),
            rd::TEAM42,
            rd::DEP,
            rd::node(*a),
            Term::Ref(rd::node(*b)),
        ));
    }
    let rule_ops = rd::encode(codec, rd::L, &all_rules, &rd::names(n, &[])).ok()?;
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    let commits: Commits = vec![(schema, 100), (data, 200), (rule_ops, 300)];
    for (d, t) in &commits {
        h.commit(d, *t).ok()?;
    }
    Some((h, commits, n, goals, all_rules))
}

#[test]
// @tg: verifies:: [[openspec:query#Calls have a scope-indexed interpretation#A Call means different relations in two scopes]] {level: differential}
fn a_query_with_calls_equals_the_reference_answers_of_the_same_rule() {
    let cases: u32 = std::env::var("QCALL_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(80);
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = prop::collection::vec(any::<u32>(), 64..256);
    let codec = Arc::new(LeanCodec::new().expect("the Lean pool starts"));
    let mut reference = RefProcess::start();
    let (mut compared, mut nonempty, mut with_not) = (0u32, 0u32, 0u32);
    for i in 0..cases {
        let ch = strategy.new_tree(&mut runner).unwrap().current();
        let mut ids = Vec::new();
        let Some((h, commits, n_nodes, goals, text)) = generate(&ch, &codec, &mut ids) else {
            continue;
        };
        let qq = ids[0];
        // the reference: `qq X Y` over the whole commit history
        let case = rd::Case {
            commits,
            solves: vec![SolveSpec {
                name: "s0".into(),
                as_of: AsOfSpec {
                    tx: None,
                    valid: None,
                },
                scope: Some(rd::TEAM42),
                pred: qq,
                pred_name: Some("qq".into()),
                args: vec![GArg::Var(0), GArg::Var(1)],
                error_expected: false,
            }],
            texts: vec![],
            features: Default::default(),
            pred_features: Default::default(),
            calls: Default::default(),
            n_nodes,
        };
        let (_, _, replies) =
            rd::ask_reference(&case, &mut |r| reference.ask(r)).expect("the reference answers");
        let Some(want) = rd::ref_reply(&replies[0]) else {
            continue;
        };
        assert_eq!(want["outcome"], "complete", "case {i}:\n{text}");
        // the engine: the query body with Calls, one solve per (Call, scope) joined with the run
        let at = vectors::resolve(
            h.store.last_commit(),
            &AsOfSpec {
                tx: None,
                valid: None,
            },
        )
        .unwrap();
        let view = h.store.view(at).unwrap();
        let view: &(dyn ReadView + Sync) = &view;
        let reasoner: Arc<dyn Reasoner> = Arc::new(RoutedReasoner::new());
        let reasoning = Reasoning {
            reasoner,
            codec: codec.clone(),
            ext_check: Some(Arc::new(|rb: &RuleBase, v: &dyn ReadView| {
                external_under_negation(rb, v)
            })),
            supplied: Arc::new(Vec::new()),
        };
        let q = Query {
            answer: vec![0, 1],
            body: goals.clone(),
        };
        let (answers, outcome) = answers_with_calls(
            view,
            Scope::Ctx(rd::TEAM42),
            &Vec::new(),
            &q,
            RunOptions {
                reasoning: Some(reasoning),
                ..RunOptions::default()
            },
        )
        .unwrap_or_else(|e| panic!("case {i}: {e:?}\n{text}"));
        assert_eq!(outcome, Outcome::Complete, "case {i}:\n{text}");
        let got: BTreeSet<String> = answers
            .iter()
            .map(|a| {
                let row: Vec<_> = a.iter().map(|(_, t)| vectors::term_j(t)).collect();
                serde_json::Value::Array(row).to_string()
            })
            .collect();
        let expect: BTreeSet<String> = want["answers"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a.to_string())
            .collect();
        assert_eq!(
            got, expect,
            "case {i}: the executor's Call steps and the reference's rule differ\n{text}"
        );
        compared += 1;
        nonempty += !got.is_empty() as u32;
        with_not += text.contains("\\+ p") as u32;
    }
    eprintln!(
        "query calls: {compared} compared, {nonempty} with answers, {with_not} with a negated Call"
    );
    assert!(
        compared >= cases / 2 && nonempty * 4 >= compared,
        "too few informative cases"
    );
}
