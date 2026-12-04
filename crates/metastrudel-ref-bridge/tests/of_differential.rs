//! The differential of the Datalog engine's `of` rows (add-reasoning task
//! 7.6, design D13): on generated views, the rows `RoutedReasoner` derives
//! for `of` (through `ViewTyper`, M1's `typed` over the view) must equal
//! `metastrudel-ref`'s (`ofB` of `Datalog.lean`, through a format 1 `solves`
//! entry) and M1's typing judgment in the reference (format 2 `typed`
//! queries, `typedB` over the live set).
//!
//! The view is `reason_diff::generate`'s data (Employee `sub_of` Person, Age
//! `refines` Int within 0..150, the Parameter Agent bound to Person in team42
//! and to Robot in team7, Memberships, Values of every primitive) with a
//! longer `sub_of` chain (Senior `sub_of` Employee), a refinement chain
//! (Adult `refines` Age with `min_value` 18) and Elements of those types. The
//! rule `ofrow X T :- T = t, of q.here X T.` (one clause per type t) is
//! solved with X unbound, so X ranges over the active domain, in team42, in
//! team7 and in scope All (where `of` judges in Root).
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test of_differential -- --nocapture`
//! (`DIFF_CASES=n`, default 200; `DIFF_JOBS=n`, default 4).
#![cfg(feature = "differential")]

use metastrudel_codec::LeanCodec;
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::query::NameEntry;
use metastrudel_core::reason::{Budget, BudgetMeter, CancelToken, Goal, Outcome};
use metastrudel_core::{Id, OpenStore, ReadView, ScanPattern, Scope, Store, Term, Value};
use metastrudel_engine::RoutedReasoner;
use metastrudel_ref_bridge::gen::Choices;
use metastrudel_ref_bridge::reason_diff::{
    self as rd, AGE, AGENT, EMPLOYEE, L, PERSON, ROBOT, TEAM42, TEAM7,
};
use metastrudel_ref_bridge::RefProcess;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, AsOfSpec, CommitQ, Request, TypedQ};
use metastrudel_store_mem::MemStore;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, TestRunner};
use serde_json::{json, Value as J};
use smol_str::SmolStr;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

const SENIOR: Id = Id(75030);
const ADULT: Id = Id(75031);
const INT: Id = Id(0x16);
const DEC: Id = Id(0x17);
const STR: Id = Id(0x18);

/// The types `ofrow` asks about, with their names in the rule text.
fn types() -> Vec<(&'static str, Id)> {
    vec![
        ("person", PERSON),
        ("employee", EMPLOYEE),
        ("senior", SENIOR),
        ("robot", ROBOT),
        ("agent", AGENT),
        ("age", AGE),
        ("adult", ADULT),
        ("int", INT),
        ("dec", DEC),
        ("str", STR),
        ("node", p::NODE),
    ]
}

/// The scopes of the solves: team42, team7 and All (judged in Root).
const SCOPES: [(Option<Id>, Id); 3] = [
    (Some(TEAM42), TEAM42),
    (Some(TEAM7), TEAM7),
    (None, p::ROOT),
];

/// One generated case: its commits, and the pred id of `ofrow`.
struct Case {
    commits: Vec<(Vec<Op>, i64)>,
    ofrow: Id,
}

fn generate(ch: &[u32], codec: &LeanCodec) -> Result<Case, String> {
    let base = rd::generate(ch, codec)?;
    let n_nodes = base.n_nodes;
    let mut c = Choices {
        ch,
        i: ch.len() / 2,
    };
    // the chains, and a few Elements of their types and Values for the refinement
    let homes = [p::ROOT, TEAM42, TEAM7];
    let mut extra = vec![
        rd::atom(SENIOR, p::ROOT, p::TYPE),
        rd::link(Id(75032), p::ROOT, p::SUB_OF, SENIOR, Term::Ref(EMPLOYEE)),
        rd::atom(ADULT, p::ROOT, p::TYPE),
        rd::link(Id(75033), p::ROOT, p::REFINES, ADULT, Term::Ref(AGE)),
        rd::link(
            Id(75034),
            p::ROOT,
            p::MIN_VALUE,
            ADULT,
            Term::Val(Value::Int(18)),
        ),
    ];
    for i in 0..1 + c.next(3) {
        extra.push(rd::atom(
            Id(75040 + i as u128),
            c.pick(&homes).unwrap(),
            SENIOR,
        ));
    }
    let pool = rd::value_pool();
    for i in 0..c.next(4) {
        let v = pool[c.next(pool.len())].0.clone();
        let s = rd::node(c.next(n_nodes));
        extra.push(rd::link(
            Id(75050 + i as u128),
            c.pick(&homes).unwrap(),
            rd::VAL,
            s,
            Term::Val(v),
        ));
    }
    if c.chance(50) {
        // a Membership of a Senior in a Context
        let m = c.pick(&[TEAM42, TEAM7]).unwrap();
        extra.push(rd::link(
            Id(75060),
            m,
            p::MEMBERSHIP,
            m,
            Term::Ref(Id(75040)),
        ));
    }
    let mut ns: Vec<NameEntry> = rd::names(n_nodes, &[]);
    for (n, id) in [
        ("senior", SENIOR),
        ("adult", ADULT),
        ("int", INT),
        ("dec", DEC),
        ("str", STR),
        ("node", p::NODE),
    ] {
        ns.push(NameEntry {
            symbol: SmolStr::new(n),
            target: id,
            declared_type: p::TYPE,
        });
    }
    let text: Vec<String> = types()
        .iter()
        .map(|(n, _)| format!("ofrow X T :- T = {n}, of q.here X T."))
        .collect();
    let rules = rd::encode(codec, L, &text.join("\n"), &ns)?;
    let ofrow = rd::pred_id(codec, L, "ofrow", 2)?;
    let commits = vec![
        base.commits[0].clone(),
        base.commits[1].clone(),
        (extra, 250),
        (rules, 300),
    ];
    Ok(Case { commits, ofrow })
}

fn row_j(x: &Term, t: Id) -> String {
    J::Array(vec![vectors::term_j(x), vectors::term_j(&Term::Ref(t))]).to_string()
}

/// The active domain of the view (the terms of its visible Elements; the
/// rule's constants are types, Elements already).
fn adom(view: &dyn ReadView) -> Vec<Term> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for e in view.scan_all(&ScanPattern::default()).unwrap() {
        let mut ts = vec![Term::Ref(e.id), Term::Ref(e.home), Term::Ref(e.ty)];
        if let Some((s, o)) = &e.link {
            ts.push(Term::Ref(*s));
            ts.push(o.clone());
        }
        for t in ts {
            if seen.insert(vectors::term_j(&t).to_string()) {
                out.push(t);
            }
        }
    }
    out
}

/// What the run exercised: solves, rows, and `scope:type:element|value` of the rows.
#[derive(Default)]
struct Tally {
    solves: usize,
    rows: usize,
    seen: BTreeSet<String>,
}

/// Rows every run must hold: Bindings per Context, the `sub_of` and
/// refinement chains, primitives, and typing in All.
const REQUIRED: [&str; 10] = [
    "team42:agent:element",
    "team7:agent:element",
    "team42:person:element",
    "team42:senior:element",
    "all:employee:element",
    "all:person:element",
    "team42:age:value",
    "all:adult:value",
    "team7:int:value",
    "all:str:value",
];

/// Compare the three sides on one case.
fn check(
    ch: &[u32],
    codec: &Arc<LeanCodec>,
    reference: &mut RefProcess,
    tally: &Mutex<Tally>,
) -> Result<(), String> {
    let case = generate(ch, codec)?;
    // the store, and the Datalog engine's rows
    let h = Harness::new(&|clock| {
        <MemStore as OpenStore>::open(clock, vectors::hash_named("blake3").unwrap())
    });
    for (i, (d, t)) in case.commits.iter().enumerate() {
        h.commit(d, *t)
            .map_err(|v| format!("the store rejected commit {i}: {v:?}"))?;
    }
    let view = h
        .store
        .view(metastrudel_core::AsOf::Tx(h.store.last_commit()))
        .unwrap();
    let routed = RoutedReasoner::new().with_codec(codec.clone());
    let goal = Goal {
        pred: case.ofrow,
        args: vec![Slot::Var(0), Slot::Var(1)],
    };
    let mut rust = Vec::new();
    for (scope, _) in SCOPES {
        let budget = BudgetMeter::new(Budget {
            steps: rd::STEP_LIMIT,
            ..Budget::default()
        });
        let s = routed
            .solve_goal(
                &goal,
                scope.map_or(Scope::All, Scope::Ctx),
                &view,
                &budget,
                &CancelToken::new(),
            )
            .map_err(|e| format!("RoutedReasoner: {e}"))?;
        if s.outcome != Outcome::Complete {
            return Err(format!("RoutedReasoner: {:?}", s.outcome));
        }
        let rows: BTreeSet<String> = s
            .answers
            .iter()
            .map(|a| J::Array(a.iter().map(vectors::term_j).collect()).to_string())
            .collect();
        rust.push(rows);
    }

    // the reference's ofB
    let mut req = vectors::request_j(&Request {
        format: 1,
        commits: case.commits.clone(),
        ..Request::default()
    });
    req["solves"] = SCOPES
        .iter()
        .enumerate()
        .map(|(i, (scope, _))| {
            let mut m = json!({ "name": format!("s{i}"), "asOf": vectors::as_of_j(&AsOfSpec { tx: None, valid: None }),
                "goal": { "pred": vectors::id_j(case.ofrow), "args": [{ "var": 0 }, { "var": 1 }] },
                "stepLimit": rd::STEP_LIMIT.to_string() });
            if let Some(sc) = scope {
                m["scope"] = vectors::id_j(*sc);
            }
            m
        })
        .collect();
    let lean = reference.ask(&req);
    // M1's typing judgment in the reference, for every (x in adom, type) per scope
    let terms = adom(&view);
    let mut typed = Vec::new();
    for (i, (_, ctx)) in SCOPES.iter().enumerate() {
        for (j, x) in terms.iter().enumerate() {
            for (_, t) in types() {
                typed.push(TypedQ {
                    name: format!("{i}/{j}/{}", t.0),
                    context: *ctx,
                    term: x.clone(),
                    ty: t,
                });
            }
        }
    }
    let last = case.commits.len() - 1;
    let mut queries = vec![CommitQ::default(); case.commits.len()];
    queries[last].typed = typed.clone();
    let typed_reply = reference.ask(&vectors::request_j(&Request {
        format: 2,
        commits: case.commits.clone(),
        queries,
        ..Request::default()
    }));

    for (i, (scope, ctx)) in SCOPES.iter().enumerate() {
        let r = &lean["solves"][format!("s{i}")];
        if r["outcome"] != "complete" {
            return Err(format!("the reference's solve in {scope:?}: {r}"));
        }
        let of_b: BTreeSet<String> = r["answers"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a.to_string())
            .collect();
        let mut m1 = BTreeSet::new();
        for q in typed
            .iter()
            .filter(|q| q.context == *ctx && q.name.starts_with(&format!("{i}/")))
        {
            match typed_reply["commits"][last]["typed"][&q.name].as_bool() {
                Some(true) => {
                    m1.insert(row_j(&q.term, q.ty));
                }
                Some(false) => {}
                None => {
                    return Err(format!(
                        "no typed answer for {}: {}",
                        q.name, typed_reply["commits"][last]
                    ))
                }
            }
        }
        if rust[i] != of_b || of_b != m1 {
            let only = |a: &BTreeSet<String>, b: &BTreeSet<String>| {
                a.difference(b).cloned().collect::<Vec<_>>()
            };
            return Err(format!(
                "`of` rows differ in {scope:?}:\n Datalog only vs ofB: {:?}\n ofB only vs Datalog: {:?}\n ofB only vs M1: {:?}\n M1 only vs ofB: {:?}",
                only(&rust[i], &of_b),
                only(&of_b, &rust[i]),
                only(&of_b, &m1),
                only(&m1, &of_b)
            ));
        }
        let mut t = tally.lock().unwrap();
        t.solves += 1;
        t.rows += of_b.len();
        for row in &of_b {
            let r: J = serde_json::from_str(row).unwrap();
            let ty = vectors::parse_id(&r[1]["ref"]).unwrap();
            let name = types()
                .iter()
                .find(|(_, x)| *x == ty)
                .map_or("?", |(n, _)| *n);
            let kind = if r[0].get("val").is_some() {
                "value"
            } else {
                "element"
            };
            t.seen
                .insert(format!("{}:{name}:{kind}", ["team42", "team7", "all"][i]));
        }
    }
    Ok(())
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
        TestRunner::new_with_rng(
            config,
            proptest::test_runner::TestRng::deterministic_rng(
                proptest::test_runner::RngAlgorithm::ChaCha,
            ),
        )
    };
    let strategy = prop::collection::vec(any::<u32>(), 256..1024);
    (0..cases)
        .map(|_| strategy.new_tree(&mut runner).unwrap().current())
        .collect()
}

fn env_num(k: &str, d: usize) -> usize {
    std::env::var(k)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(d)
}

// @tg: verifies:: [[openspec:reasoning#Derived typing predicate#Parameter typed through the scope's Binding]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Derived typing predicate#Subtype counts]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Derived typing predicate#Value typed by a refinement]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Typing predicate scope and domain#Non-member is typed by its declared type]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Typing predicate scope and domain#Unbound element ranges over the active domain]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Typing in scope All is typing in Root#Typing in All is typing in Root]] {level: differential}
#[test]
fn datalog_of_rows_agree_with_of_b_and_m1_typing() {
    let cases = env_num("DIFF_CASES", 200);
    let chs = choice_vectors(cases as u32);
    let codec = Arc::new(LeanCodec::new().expect("the Lean pool starts"));
    let tally = Mutex::new(Tally::default());
    let next = AtomicUsize::new(0);
    let stop = AtomicBool::new(false);
    let failure = Mutex::new(None);
    let t0 = std::time::Instant::now();
    std::thread::scope(|sc| {
        for _ in 0..env_num("DIFF_JOBS", 4).max(1) {
            sc.spawn(|| {
                let mut reference = RefProcess::start();
                while !stop.load(Ordering::SeqCst) {
                    let i = next.fetch_add(1, Ordering::SeqCst);
                    let Some(ch) = chs.get(i) else { break };
                    if let Err(e) = check(ch, &codec, &mut reference, &tally) {
                        stop.store(true, Ordering::SeqCst);
                        failure
                            .lock()
                            .unwrap()
                            .get_or_insert(format!("case {i}: {e}\nCHOICES: {ch:?}"));
                    }
                }
            });
        }
    });
    if let Some(f) = failure.into_inner().unwrap() {
        panic!("{f}");
    }
    let t = tally.into_inner().unwrap();
    eprintln!(
        "of differential in {:.1?}: {cases} cases, {} solves, {} rows; seen {:?}",
        t0.elapsed(),
        t.solves,
        t.rows,
        t.seen
    );
    assert_eq!(t.solves, 3 * cases);
    let missing: Vec<&str> = REQUIRED
        .iter()
        .copied()
        .filter(|r| !t.seen.contains(*r))
        .collect();
    assert!(missing.is_empty(), "rows never seen: {missing:?}");
}
