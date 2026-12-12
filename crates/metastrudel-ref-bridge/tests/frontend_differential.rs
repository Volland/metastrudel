//! Differential tests of the query front-ends (add-query-frontends 8.1, 8.2): on
//! generated views, the rows the Datalog engine returns for a translated query
//! equal the rows `metastrudel-ref` computes with the reference evaluator
//! (`Sparql.Ref.eval` over the RDF projection, `Cypher.Ref.eval` over the
//! property-graph projection), and the reference's own translated run agrees.
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test frontend_differential -- --nocapture`
//! (`DIFF_CASES=n`, default 50: each case costs the reference about 4 seconds).
#![cfg(feature = "differential")]

mod frontend_gen;

use frontend_gen as g;
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::store::{NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Id, Scope};
use metastrudel_engine::frontend::{run_frontend, FrontendOutput, FrontendRunError, FrontendRunOptions};
use metastrudel_frontends::Lang;
use metastrudel_id::SystemClock;
use metastrudel_ref_bridge::gen::Choices;
use metastrudel_store_conformance::vectors::{id_j, op_j, term_j};
use metastrudel_store_mem::{commit, MemStore};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use serde_json::{json, Value as J};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Arc;

static ELPI_AGREED: AtomicUsize = AtomicUsize::new(0);
static ELPI_EXHAUSTED: AtomicUsize = AtomicUsize::new(0);
static RUN: AtomicUsize = AtomicUsize::new(0);
static SKIPPED: AtomicUsize = AtomicUsize::new(0);
static NONEMPTY: AtomicUsize = AtomicUsize::new(0);
static NULLS: AtomicUsize = AtomicUsize::new(0);
static ORDERED: AtomicUsize = AtomicUsize::new(0);

/// Step limit of the lean-elpi arm: the cost of an exhausted case grows with its square.
const ELPI_STEPS: u64 = 10_000;

fn cases() -> u32 {
    std::env::var("DIFF_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(50)
}

fn lang_str(l: Lang) -> &'static str {
    match l {
        Lang::Sparql => "sparql",
        Lang::Cypher => "cypher",
    }
}

/// The reference's request for `query` over `view`.
fn request(lang: Lang, view: &g::View, query: &str) -> J {
    let scope = match view.scope {
        Scope::All => json!("all"),
        Scope::Ctx(c) => id_j(c),
    };
    json!({
        "kind": "frontend-eval",
        "lang": lang_str(lang),
        "home": id_j(g::LIB),
        "scope": scope,
        "query": query,
        "commits": [{ "tx": 1000, "delta": view.ops.iter().map(op_j).collect::<Vec<_>>() }],
    })
}

fn rows_set(rows: &J) -> BTreeSet<String> {
    rows.as_array().expect("rows").iter().map(|r| r.to_string()).collect()
}

/// Run one generated case, returning a description of the first disagreement.
fn run_case(lang: Lang, ch: &[u32]) -> Result<(), String> {
    let mut c = Choices { ch, i: 0 };
    let view = g::view(&mut c);
    let query = match lang {
        Lang::Sparql => g::sparql(&mut c, view.n),
        Lang::Cypher => g::cypher(&mut c, view.n),
    };
    let reply = metastrudel_ref_bridge::ask(&request(lang, &view, &query));
    let ctx = || format!("{lang:?} query: {query}\nscope: {:?}", view.scope);
    if let Some(e) = reply.get("error") {
        return Err(format!("reference rejected the query: {e}\n{}", ctx()));
    }
    if reply["commits"][0]["ok"] != json!(true) {
        // The generated view broke a kernel rule: not a front-end case.
        SKIPPED.fetch_add(1, Relaxed);
        return Ok(());
    }
    if reply["agree"] != json!(true) {
        return Err(format!("reference evaluator and translated run disagree\n{}\n{reply}", ctx()));
    }

    let store = MemStore::open(Arc::new(SystemClock), metastrudel_core::identity::blake3);
    let mut tx = store.write().unwrap();
    for op in &view.ops {
        match op {
            Op::Assert(e) => tx.put(e.clone()),
            Op::Retract(i) => tx.retract(*i),
        }
    }
    if commit(tx, &NoopChecker).is_err() {
        return Err(format!("the reference accepted a commit the store refused\n{}", ctx()));
    }
    let v = store.view(AsOf::Now).unwrap();
    let out = run_frontend(lang, &query, g::LIB, view.scope, &v, FrontendRunOptions::default())
        .map_err(|e| format!("the engine failed: {e:?}\n{}", ctx()))?;
    let rows = match out {
        FrontendOutput::Rows { rows, .. } => rows,
        FrontendOutput::Ask { .. } => return Err("unexpected ASK".into()),
    };
    let got_seq: Vec<String> = rows
        .iter()
        .map(|r| {
            J::Array(r.iter().map(|c| c.as_ref().map(term_j).unwrap_or(J::Null)).collect()).to_string()
        })
        .collect();
    // The same query on lean-elpi, every component forced there: rows must equal the Datalog
    // engine's (as a sequence when ORDER BY fixes the order), unless the run exhausts its steps
    // (a program that does not terminate on lean-elpi is not a disagreement, task 8.2).
    let elpi = run_frontend(
        lang,
        &query,
        g::LIB,
        view.scope,
        &v,
        FrontendRunOptions { lean_elpi: true, step_limit: Some(ELPI_STEPS), ..Default::default() },
    );
    match elpi {
        Ok(FrontendOutput::Rows { rows, .. }) => {
            let seq: Vec<String> = rows
                .iter()
                .map(|r| {
                    J::Array(r.iter().map(|c| c.as_ref().map(term_j).unwrap_or(J::Null)).collect())
                        .to_string()
                })
                .collect();
            let same = if reply["ordered"] == json!(true) {
                seq == got_seq
            } else {
                seq.iter().collect::<BTreeSet<_>>() == got_seq.iter().collect::<BTreeSet<_>>()
            };
            if !same {
                return Err(format!(
                    "lean-elpi rows differ from the Datalog engine's\nlean-elpi: {seq:?}\ndatalog:   {got_seq:?}\n{}",
                    ctx()
                ));
            }
            ELPI_AGREED.fetch_add(1, Relaxed);
        }
        Err(FrontendRunError::Run(r)) if r.outcome.as_deref() == Some("exhausted") => {
            ELPI_EXHAUSTED.fetch_add(1, Relaxed);
        }
        Ok(FrontendOutput::Ask { .. }) => return Err("unexpected ASK on lean-elpi".into()),
        Err(e) => return Err(format!("lean-elpi failed: {e:?}\n{}", ctx())),
    }
    if reply["ordered"] == json!(true) {
        // With ORDER BY the sequence is the answer: order, offset and limit all count.
        ORDERED.fetch_add(1, Relaxed);
        let want_seq: Vec<String> =
            reply["refSeq"].as_array().unwrap().iter().map(|r| r.to_string()).collect();
        if got_seq != want_seq {
            return Err(format!("ordered rows differ from the reference\nengine: {got_seq:?}\nref:    {want_seq:?}\n{}", ctx()));
        }
        return Ok(());
    }
    let got: BTreeSet<String> = got_seq.into_iter().collect();
    let want = rows_set(&reply["refSet"]);
    RUN.fetch_add(1, Relaxed);
    if !want.is_empty() {
        NONEMPTY.fetch_add(1, Relaxed);
    }
    if want.iter().any(|r| r.contains("null")) {
        NULLS.fetch_add(1, Relaxed);
    }
    if got != want {
        return Err(format!(
            "engine rows differ from the reference\nengine - ref: {:?}\nref - engine: {:?}\n{}",
            got.difference(&want).collect::<Vec<_>>(),
            want.difference(&got).collect::<Vec<_>>(),
            ctx()
        ));
    }
    Ok(())
}

fn check(lang: Lang) {
    let config = ProptestConfig { cases: cases(), ..ProptestConfig::default() };
    let mut runner = proptest::test_runner::TestRunner::new(config);
    let strategy = prop::collection::vec(any::<u32>(), 120..=240);
    let r = runner.run(&strategy, |ch| run_case(lang, &ch).map_err(TestCaseError::fail));
    eprintln!(
        "{lang:?} finished; counts so far over both languages (the tests share them): {} compared as sets, {} as ordered sequences, {} with rows, {} with unbound cells, {} skipped (kernel-invalid view); lean-elpi: {} agreed, {} exhausted",
        RUN.swap(0, Relaxed), ORDERED.swap(0, Relaxed), NONEMPTY.swap(0, Relaxed), NULLS.swap(0, Relaxed), SKIPPED.swap(0, Relaxed), ELPI_AGREED.swap(0, Relaxed), ELPI_EXHAUSTED.swap(0, Relaxed)
    );
    if let Err(e) = r {
        panic!("{e}");
    }
}

// @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation]] {level: differential}
// @tg: verifies:: [[openspec:frontends#SPARQL semantic preservation#Generated SPARQL queries agree with the reference]] {level: differential}
#[test]
fn sparql_engine_matches_the_reference() {
    check(Lang::Sparql);
}

// @tg: verifies:: [[openspec:frontends#Cypher semantic preservation]] {level: differential}
// @tg: verifies:: [[openspec:frontends#Cypher semantic preservation#Generated Cypher queries agree with the reference]] {level: differential}
#[test]
fn cypher_engine_matches_the_reference() {
    check(Lang::Cypher);
}

// Task 8.1: every generated query compiles (through the Rust front-end alone, which
// is fast; the reference is not asked).
#[test]
fn generated_queries_all_compile() {
    use metastrudel_frontends::{CypherFrontend, SparqlFrontend};
    let sparql = SparqlFrontend::new().unwrap();
    let cypher = CypherFrontend::new().unwrap();
    let strategy = prop::collection::vec(any::<u32>(), 120..=240);
    for lang in [Lang::Sparql, Lang::Cypher] {
        let mut runner = proptest::test_runner::TestRunner::deterministic();
        for _ in 0..1000 {
            let ch = strategy.new_tree(&mut runner).unwrap().current();
            let mut c = Choices { ch: &ch, i: 0 };
            let view = g::view(&mut c);
            let query = match lang {
                Lang::Sparql => g::sparql(&mut c, view.n),
                Lang::Cypher => g::cypher(&mut c, view.n),
            };
            let store = MemStore::open(Arc::new(SystemClock), metastrudel_core::identity::blake3);
            let mut tx = store.write().unwrap();
            for op in &view.ops {
                if let Op::Assert(e) = op {
                    tx.put(e.clone());
                }
            }
            if commit(tx, &NoopChecker).is_err() {
                continue;
            }
            let v = store.view(AsOf::Now).unwrap();
            let r = match lang {
                Lang::Sparql => sparql.compile_request(&query, g::LIB, &v).map(|_| ()),
                Lang::Cypher => cypher.compile_request(&query, g::LIB, &v).map(|_| ()),
            };
            assert!(r.is_ok(), "{lang:?} {query}: {:?}", r.err());
        }
    }
    let _ = (p::ROOT, Id(0));
}

/* ---------- 8.4 property tests (Rust only) ---------- */

fn mem_view(view: &g::View) -> MemStore {
    let store = MemStore::open(Arc::new(SystemClock), metastrudel_core::identity::blake3);
    let mut tx = store.write().unwrap();
    for op in &view.ops {
        if let Op::Assert(e) = op {
            tx.put(e.clone());
        }
    }
    commit(tx, &NoopChecker).expect("generated view commits");
    store
}

fn run_rows(store: &MemStore, lang: Lang, q: &str, scope: Scope) -> Vec<Vec<Option<metastrudel_core::Term>>> {
    let v = store.view(AsOf::Now).unwrap();
    match run_frontend(lang, q, g::LIB, scope, &v, FrontendRunOptions::default()).unwrap() {
        FrontendOutput::Rows { rows, .. } => rows,
        FrontendOutput::Ask { .. } => unreachable!(),
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1000))]

    // @tg: verifies:: [[openspec:frontends#Ordering and slicing are request modifiers]] {level: differential}
    // Without ORDER BY, OFFSET o and LIMIT k over n Answers return min(k, max(0, n - o)) rows.
    #[test]
    fn slicing_returns_min_k_n_minus_o(
        ch in prop::collection::vec(any::<u32>(), 60..120),
        o in 0usize..12,
        k in 0usize..12,
        cypher in any::<bool>(),
    ) {
        let mut c = Choices { ch: &ch, i: 0 };
        let view = g::view(&mut c);
        let store = mem_view(&view);
        let (lang, base, sliced) = if cypher {
            (Lang::Cypher, "MATCH (x)-[:knows]->(y) RETURN x, y".to_string(),
             format!("MATCH (x)-[:knows]->(y) RETURN x, y SKIP {o} LIMIT {k}"))
        } else {
            (Lang::Sparql, "SELECT ?x ?y WHERE { ?x ms:knows ?y }".to_string(),
             format!("SELECT ?x ?y WHERE {{ ?x ms:knows ?y }} LIMIT {k} OFFSET {o}"))
        };
        let n = run_rows(&store, lang, &base, view.scope).len();
        let got = run_rows(&store, lang, &sliced, view.scope).len();
        prop_assert_eq!(got, k.min(n.saturating_sub(o)));
    }

    // @tg: verifies:: [[openspec:frontends#Auxiliary predicates are private to their query]] {level: differential}
    // @tg: verifies:: [[openspec:frontends#Auxiliary predicates are private to their query#A second query leaves the first unchanged]] {level: differential}
    // Compiling and storing Q2 into the library leaves Q1's rows unchanged.
    #[test]
    fn storing_a_second_query_leaves_the_first_unchanged(
        ch in prop::collection::vec(any::<u32>(), 240..360),
        cypher in any::<bool>(),
    ) {
        use metastrudel_frontends::{CypherFrontend, SparqlFrontend};
        let mut c = Choices { ch: &ch, i: 0 };
        let view = g::view(&mut c);
        let lang = if cypher { Lang::Cypher } else { Lang::Sparql };
        let gen = |c: &mut Choices| match lang {
            Lang::Sparql => g::sparql(c, view.n),
            Lang::Cypher => g::cypher(c, view.n),
        };
        let (q1, q2) = (gen(&mut c), gen(&mut c));
        let store = mem_view(&view);
        let before = run_rows(&store, lang, &q1, view.scope);
        let v = store.view(AsOf::Now).unwrap();
        let els = match lang {
            Lang::Sparql => {
                let f = SparqlFrontend::new().unwrap();
                let compiled = f.compile_request(&q2, g::LIB, &v).unwrap();
                f.store_compiled(&compiled, g::LIB).unwrap().1
            }
            Lang::Cypher => {
                let f = CypherFrontend::new().unwrap();
                let compiled = f.compile_request(&q2, g::LIB, &v).unwrap();
                f.store_compiled(&compiled, g::LIB).unwrap().1
            }
        };
        drop(v);
        let mut tx = store.write().unwrap();
        for e in els {
            tx.put(e);
        }
        commit(tx, &NoopChecker).expect("storing Q2 commits");
        let after = run_rows(&store, lang, &q1, view.scope);
        prop_assert_eq!(before, after);
    }
}
