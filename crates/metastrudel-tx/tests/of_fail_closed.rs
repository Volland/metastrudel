//! The differential of [[tg.md/adr/0071-of-is-fail-closed-after-m6]] (add-certified-checking 8.5): on
//! the corpus graphs, with their stored External predicates and a Ledger of Verdicts written by the
//! offline checker, the Rust `ViewTyper` under `HoldsNone` and the reference's `typedB` answer every
//! `of` question alike, and a type that needs an External predicate is not given to any Value or
//! Element, whatever the Verdicts say.

use metastrudel_codec::LeanCodec;
use metastrudel_core::kernel::{self, Op, Present};
use metastrudel_core::reason::{ExtJudgment, Typer};
use metastrudel_core::store::{Store, WriteTx};
use metastrudel_core::{prelude as p, AsOf, Element, Id, NewElement, ReadView, ScanPattern, Term};
use metastrudel_reason_elpi::checker::ElpiChecker;
use metastrudel_store_conformance::suite::ScriptedClock;
use metastrudel_store_conformance::vectors::{parse_request, request_j, CommitQ, Request, TypedQ};
use metastrudel_store_mem::MemStore;
use metastrudel_tx::ledger::live_verdicts;
use metastrudel_tx::obligations::live_obligations;
use metastrudel_tx::OfflineChecker;
use metastrudel_types::ViewTyper;
use serde_json::Value as J;
use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Arc;

fn corpus() -> Vec<(String, J)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/certified-checking");
    let mut out = Vec::new();
    let mut stack = vec![dir];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(d).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "json") {
                out.push((
                    p.display().to_string(),
                    serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap(),
                ));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

fn live(store: &MemStore) -> Vec<Element> {
    store
        .view(AsOf::Now)
        .unwrap()
        .scan_all(&ScanPattern::default())
        .unwrap()
}

fn new_element(e: &Element) -> NewElement {
    NewElement {
        id: e.id,
        home: e.home,
        ty: e.ty,
        link: e.link.clone(),
        valid: Some(e.valid),
    }
}

// @tg: verifies:: [[openspec:certified-checking#Typing in queries ignores Verdicts#A holding Verdict does not type a query answer]] {level: differential}
#[test]
fn of_judges_every_external_predicate_as_not_holding_in_rust_and_lean() {
    let full = std::env::var_os("CHK_FULL").is_some();
    let limit = if full { usize::MAX } else { 3 };
    let codec = LeanCodec::new().unwrap();
    let (mut graphs, mut compared, mut ext_types, mut verdicts, mut trues) =
        (0, 0usize, 0, 0, 0usize);
    for (name, j) in corpus() {
        if graphs >= limit {
            break;
        }
        let serve = &j["request"];
        let base = match serve["kind"].as_str() {
            Some("commit-tx") | Some("history") => &serve["request"],
            _ => continue,
        };
        let Ok(req) = parse_request(base) else {
            continue;
        };
        let clock = ScriptedClock::new(0);
        let store = Arc::new(MemStore::new(clock.clone()));
        let mut at = 0;
        for (d, t) in &req.commits {
            clock.set(*t);
            let mut tx = store.write().unwrap();
            for o in d {
                match o {
                    Op::Assert(n) => tx.put(n.clone()),
                    Op::Retract(i) => tx.retract(*i),
                }
            }
            if kernel::commit(tx, &metastrudel_core::store::NoopChecker).is_ok() {
                at = *t;
            }
        }
        let obs = live_obligations(&Present::new(live(&store)));
        if obs.is_empty() {
            continue;
        }
        graphs += 1;
        let before: BTreeSet<Id> = live(&store).iter().map(|e| e.id).collect();
        clock.set(at + 10_000);
        let oc = OfflineChecker::new(
            store.clone(),
            Arc::new(codec),
            ElpiChecker::new(Box::new(codec)).unwrap(),
        );
        oc.pass().unwrap();
        let after = live(&store);
        verdicts += live_verdicts(&Present::new(after.clone())).len();
        // the Ledger the pass wrote goes to the reference as one kernel commit
        let added: Vec<Op> = after
            .iter()
            .filter(|e| !before.contains(&e.id))
            .map(|e| Op::Assert(new_element(e)))
            .collect();
        let mut commits = req.commits.clone();
        if !added.is_empty() {
            commits.push((added, at + 20_000));
        }
        let terms: Vec<Id> = after.iter().map(|e| e.id).collect();
        let mut types: BTreeSet<Id> = after
            .iter()
            .filter(|e| e.ty == p::TYPE)
            .map(|e| e.id)
            .collect();
        for o in &obs {
            types.insert(o.refined);
            ext_types += 1;
        }
        let mut ctxs: BTreeSet<Id> = after
            .iter()
            .filter(|e| e.ty == p::CONTEXT)
            .map(|e| e.id)
            .collect();
        ctxs.insert(p::ROOT);
        let mut qs = Vec::new();
        for c in &ctxs {
            for t in &terms {
                for ty in &types {
                    qs.push(TypedQ {
                        name: format!("{}/{}/{}", c.0, t.0, ty.0),
                        context: *c,
                        term: Term::Ref(*t),
                        ty: *ty,
                    });
                }
            }
        }
        let mut queries = vec![CommitQ::default(); commits.len()];
        let last = commits.len() - 1;
        queries[last].typed = qs.clone();
        let mut req = request_j(&Request {
            format: 2,
            commits,
            queries,
            ..Request::default()
        });
        // `of` judges External predicates as not holding, the reference's `holdsNone`
        for q in req["commits"].as_array_mut().into_iter().flatten() {
            for t in q["typed"].as_array_mut().into_iter().flatten() {
                t["ext"] = J::String("none".into());
            }
        }
        let reply = metastrudel_ref_bridge::ask(&req);
        let rep = &reply["commits"][last];
        assert!(
            rep.get("typed").is_some(),
            "{name}: the reference did not answer: {rep}"
        );
        let view = store.view(AsOf::Now).unwrap();
        let typer = ViewTyper::new();
        for q in &qs {
            let want = rep["typed"][&q.name]
                .as_bool()
                .unwrap_or_else(|| panic!("{name}: no answer for {}: {rep}", q.name));
            let got = typer
                .typed(&view, q.context, &q.term, q.ty, ExtJudgment::HoldsNone)
                .unwrap();
            assert_eq!(
                got, want,
                "{name}: of {:?} {:?} in {:?}",
                q.term, q.ty, q.context
            );
            trues += got as usize;
            compared += 1;
        }
    }
    assert!(
        graphs >= limit.min(5),
        "only {graphs} corpus graphs with obligations"
    );
    assert!(compared > 10_000, "only {compared} questions");
    eprintln!("graphs {graphs}, questions {compared} ({trues} true), obligations {ext_types}, verdicts {verdicts}");
}
