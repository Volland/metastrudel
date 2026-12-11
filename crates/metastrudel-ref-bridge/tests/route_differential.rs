//! The differential of the router's static analysis against `metastrudel-ref
//! serve` (add-reasoning task 4.2, design D4): on generated rule bases that
//! stray outside the Datalog fragment, `rule_base`, `route`, `stratify` and
//! `notes` of `metastrudel_core::reason` must equal what the reference
//! reports in a `solves` reply: the rule base's size, each SCC with its route,
//! the strata of the `datalog` SCCs (or none, for a negative cycle) and the
//! router's notes.
//!
//! A case is `reason_diff::probe`'s data and schema with one generated program
//! of the predicates `p0..p3` (arity 1), each with one to three clauses drawn
//! from templates: data and Calls, negation (bound and unbound), comparisons,
//! `or`, scoped goals, and what leaves the fragment (a hypothetical, a
//! higher-order `pi`, a cut, a function symbol, an unbound head variable). The
//! Calls are arbitrary, so SCCs, mutual recursion and negative cycles arise.
//! Nothing is evaluated: the reference's `not-run` or evaluated outcome is
//! ignored, only its analysis is read.
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test route_differential -- --nocapture`
//! (`DIFF_CASES=n`, default 1000).
//!
//! `extUnderNeg` has no differential: an External refinement has no stored form
//! until M6 (id 34 is reserved, so the kernel rejects its link type), and a
//! view the reference can hold never has one. It is covered by the unit test
//! `external_under_negation_is_refused` and the reasoning vectors.
#![cfg(feature = "differential")]

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::route::{notes, route, Note};
use metastrudel_core::reason::stratify::stratify;
use metastrudel_core::reason::{rule_base, CollectFailure, Goal, RuleBase};
use metastrudel_core::{Id, OpenStore, Store};
use metastrudel_ref_bridge::gen::Choices;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_ref_bridge::RefProcess;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, TestRunner};
use serde_json::{json, Value as J};
use std::collections::BTreeMap;

const PREDS: usize = 4;

/// One literal over the head variable `X` (bound by the first literal).
fn literal(c: &mut Choices, tally: &mut BTreeMap<&'static str, usize>) -> String {
    let q = c.next(PREDS);
    let r = c.next(14);
    let (name, text): (&'static str, String) = match r {
        0 | 1 => ("call", format!("p{q} X")),
        2 => ("neg-call", format!("\\+ p{q} X")),
        3 => ("neg-unbound", format!("\\+ p{q} Y")),
        4 => ("cmp-unbound", "X < Y".to_string()),
        5 => ("cmp", "X != n0".to_string()),
        6 => ("or", format!("(p{q} X ; depends_on X _)")),
        7 => ("scoped", format!("team42 |- p{q} X")),
        8 => (
            "hypothetical",
            format!("(p{q} X :- depends_on X X) => p{} X", c.next(PREDS)),
        ),
        9 => ("higher-order", format!("pi y\\ p{q} y")),
        10 => ("cut", "!".to_string()),
        11 => ("function-symbol", format!("p{q} (f X)")),
        12 => ("data", "depends_on X _".to_string()),
        _ => ("scoped-unbound", "Z |- p0 X".to_string()),
    };
    *tally.entry(name).or_default() += 1;
    text
}

/// The text of one generated program, and the head predicate every case solves.
fn program(ch: &[u32], tally: &mut BTreeMap<&'static str, usize>) -> String {
    let mut c = Choices { ch, i: 0 };
    let mut out = Vec::new();
    for p in 0..PREDS {
        for _ in 0..1 + c.next(3) {
            let mut body = vec!["el X _ _".to_string()];
            for _ in 0..c.next(3) {
                body.push(literal(&mut c, tally));
            }
            // an unsafe head variable now and then
            let head = if c.chance(8) {
                format!("p{p} Z")
            } else {
                format!("p{p} X")
            };
            out.push(format!("{head} :- {}.", body.join(", ")));
        }
    }
    out.join("\n")
}

fn note_j(n: &Note) -> J {
    let h = |i: Id| vectors::id_j(i);
    match n {
        Note::Fragment { home, pred, reason } => {
            json!({ "note": reason.name(), "home": h(*home), "pred": h(*pred) })
        }
        Note::FlounderingRisk { home, pred, vars } => {
            json!({ "note": "floundering-risk", "home": h(*home), "pred": h(*pred), "vars": vars })
        }
        Note::NotStratified(cycle) => {
            json!({ "note": "not-stratified", "cycle": cycle.iter().map(|i| h(*i)).collect::<Vec<_>>() })
        }
        Note::ForeignClause { home, pred, clause } => {
            json!({ "note": "foreign-clause", "home": h(*home), "pred": h(*pred), "clause": h(*clause) })
        }
        Note::TypingClauseIgnored { home, clause } => {
            json!({ "note": "typing-clause-ignored", "home": h(*home), "clause": h(*clause) })
        }
    }
}

/// The reference's notes without the `vars` of an `unsafe-head` note (the
/// Rust note does not carry them), sorted.
fn ref_notes(r: &J) -> Vec<J> {
    let mut v: Vec<J> = r["notes"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|n| {
            let mut n = n.clone();
            if n["note"] == "unsafe-head" {
                n.as_object_mut().unwrap().remove("vars");
            }
            n
        })
        .collect();
    v.sort_by_key(|x| x.to_string());
    v
}

fn ids_j(l: &[Id]) -> J {
    J::Array(l.iter().map(|i| vectors::id_j(*i)).collect())
}

/// What both sides report: the rule base's size, the routes (each SCC sorted),
/// the strata and the notes.
fn analysis_rust(rb: &RuleBase) -> J {
    let rs = route(rb);
    let mut routes: Vec<J> = rs
        .iter()
        .map(|(scc, r)| {
            let mut s = scc.clone();
            s.sort();
            json!({ "scc": ids_j(&s), "route": r.name() })
        })
        .collect();
    routes.sort_by_key(|x| x.to_string());
    let dl: Vec<Id> = rs
        .iter()
        .filter(|(_, r)| r.name() == "datalog")
        .flat_map(|(c, _)| c.iter().copied())
        .collect();
    let program: Vec<_> = rb
        .program()
        .into_iter()
        .filter(|c| dl.contains(&c.head))
        .collect();
    let strata = match stratify(&program) {
        Ok(s) => J::Array(
            s.iter()
                .map(|st| J::Array(st.iter().map(|scc| ids_j(scc)).collect()))
                .collect(),
        ),
        Err(_) => J::Null,
    };
    let mut ns: Vec<J> = notes(rb).iter().map(note_j).collect();
    ns.sort_by_key(|x| x.to_string());
    json!({ "clauses": rb.clauses.len(), "routes": routes, "strata": strata, "notes": ns })
}

fn analysis_ref(r: &J) -> J {
    let mut routes: Vec<J> = r["routes"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|x| {
            let mut scc: Vec<String> = x["scc"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|i| i.as_str().unwrap_or("").to_string())
                .collect();
            scc.sort();
            json!({ "scc": scc, "route": x["route"] })
        })
        .collect();
    routes.sort_by_key(|x| x.to_string());
    let clauses = r["ruleBase"].as_array().map_or(0, |a| a.len());
    json!({ "clauses": clauses, "routes": routes, "strata": r["strata"], "notes": ref_notes(r) })
}

/// What the analysis of a case exercised: its notes, routes and strata.
fn seen(a: &J, hits: &mut BTreeMap<String, usize>) {
    for n in a["notes"].as_array().into_iter().flatten() {
        *hits
            .entry(format!("note:{}", n["note"].as_str().unwrap_or("?")))
            .or_default() += 1;
    }
    for r in a["routes"].as_array().into_iter().flatten() {
        *hits
            .entry(format!("route:{}", r["route"].as_str().unwrap_or("?")))
            .or_default() += 1;
        if r["scc"].as_array().map_or(0, |s| s.len()) > 1 {
            *hits.entry("scc:recursive-group".into()).or_default() += 1;
        }
    }
    if a["strata"].is_null() {
        *hits.entry("strata:none".into()).or_default() += 1;
    } else if a["strata"].as_array().map_or(0, |s| s.len()) > 1 {
        *hits.entry("strata:several".into()).or_default() += 1;
    }
}

fn check(
    ch: &[u32],
    codec: &LeanCodec,
    reference: &mut RefProcess,
    tally: &mut BTreeMap<&'static str, usize>,
    hits: &mut BTreeMap<String, usize>,
) -> Result<(), String> {
    let text = program(&ch[256..], tally);
    // solve p0 with the argument unbound, so the rule base is what p0 reaches
    let case = rd::probe(ch, codec, &text, "p0", 1, None).map_err(|e| format!("{e}\n{text}"))?;
    // only the analysis is compared: a step limit of 0 asks the reference for the analysis alone: it runs nothing
    let mut req = case.request();
    for solve in req["solves"].as_array_mut().into_iter().flatten() {
        solve["stepLimit"] = json!("0");
    }
    let lean = reference.ask(&req);
    for (i, c) in lean["commits"].as_array().into_iter().flatten().enumerate() {
        if c.pointer("/result/ok").is_none() {
            return Err(format!("the reference rejected generated commit {i}: {c}"));
        }
    }
    let replies = [lean.pointer("/solves/s0").cloned().unwrap_or(J::Null)];
    let reply = &replies[0];
    // an `engine` error that carries no analysis is a rule base that did not decode; one with the
    // routes is an evaluation error of a program lean-elpi cannot run (the analysis is what is compared)
    if reply.get("routes").is_none()
        && reply
            .get("error")
            .is_some_and(|e| e.get("engine").is_some())
    {
        return Err(format!(
            "the reference could not collect the rule base: {reply}\n{text}"
        ));
    }
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in &case.commits {
        h.commit(d, *t)
            .map_err(|v| format!("the store rejected a generated commit: {v:?}"))?;
    }
    let s = &case.solves[0];
    let at = vectors::resolve(h.store.last_commit(), &s.as_of).expect("as-of within the commits");
    let view = h.store.view(at).expect("a view");
    let goal = Goal {
        pred: s.pred,
        args: vec![Slot::Var(0)],
    };
    let rb = match rule_base(&view, codec, goal.clause()) {
        Ok(rb) => rb,
        Err(CollectFailure::Error(e)) => return Err(format!("rule_base failed: {e:?}\n{text}")),
        Err(CollectFailure::Failed(f)) => return Err(format!("rule_base faulted: {f:?}")),
    };
    let (got, want) = (analysis_rust(&rb), analysis_ref(reply));
    if got != want {
        return Err(format!("the router and metastrudel-ref diverge\nreference: {want}\nrouter:    {got}\nrules:\n{text}"));
    }
    seen(&want, hits);
    Ok(())
}

// @tg: verifies:: [[openspec:reasoning#Datalog fragment]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Stratification]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Static routing per SCC]] {level: differential}
// @tg: verifies:: [[openspec:reasoning#Router notes]] {level: differential}
#[test]
fn router_agrees_with_the_reference() {
    let cases: u32 = std::env::var("DIFF_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1000);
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
    let strategy = prop::collection::vec(any::<u32>(), 512..1024);
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let mut reference = RefProcess::start();
    let mut tally: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut hits: BTreeMap<String, usize> = BTreeMap::new();
    let mut skipped = 0usize;
    for i in 0..cases {
        let ch = strategy.new_tree(&mut runner).unwrap().current();
        match check(&ch, &codec, &mut reference, &mut tally, &mut hits) {
            Ok(()) => {}
            // a generated text the parser or codec rejects is skipped, and counted
            Err(e)
                if e.starts_with("the generated text does not parse")
                    || e.starts_with("the generated program does not encode") =>
            {
                skipped += 1;
            }
            Err(e) => panic!("case {i}: {e}"),
        }
    }
    eprintln!("cases {cases}, skipped {skipped}, literals {tally:?}\nanalysis {hits:?}");
    if cases >= 200 {
        // the run must reach every kind of finding, or it proves nothing
        for k in [
            "route:datalog",
            "route:lean-elpi",
            "scc:recursive-group",
            "strata:several",
            "note:higher-order",
            "note:hypothetical",
            "note:cut",
            "note:function-symbol",
            "note:unsafe-variable",
            "note:unsafe-head",
            "note:floundering-risk",
            "note:not-stratified",
        ] {
            assert!(
                hits.get(k).copied().unwrap_or(0) > 0,
                "no generated case reached {k}: {hits:?}"
            );
        }
    }
    assert!(
        skipped * 10 <= cases as usize,
        "more than a tenth of the generated programs were rejected: {skipped}"
    );
}
