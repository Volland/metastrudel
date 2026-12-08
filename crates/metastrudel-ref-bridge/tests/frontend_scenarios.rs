//! The differential scenarios of the front-end spec (add-query-frontends 8.3): for
//! each requirement that states differential verification, queries on a fixed view
//! whose rows are written down (golden rows), run through the Lean reference and
//! the Datalog engine, which must both return exactly those rows.
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test frontend_scenarios`
#![cfg(feature = "differential")]

mod frontend_gen;

use frontend_gen as g;
use metastrudel_core::store::{NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Id, Scope};
use metastrudel_core::kernel::Op;
use metastrudel_engine::frontend::{run_frontend, FrontendOutput, FrontendRunOptions};
use metastrudel_frontends::Lang;
use metastrudel_id::SystemClock;
use metastrudel_store_conformance::vectors::{id_j, op_j, term_j};
use metastrudel_store_mem::{commit, MemStore};
use serde_json::{json, Value as J};
use std::collections::BTreeSet;
use std::sync::Arc;

/// A golden cell.
enum C {
    R(Id),
    I(i64),
    S(&'static str),
    Null,
}

use C::*;

fn cell_j(c: &C) -> J {
    match c {
        R(i) => json!({ "ref": id_j(*i) }),
        I(n) => json!({ "val": { "int": n.to_string() } }),
        S(s) => {
            term_j(&metastrudel_core::Term::Val(metastrudel_core::Value::Str((*s).into())))
        }
        Null => J::Null,
    }
}

fn golden(rows: &[&[C]]) -> BTreeSet<String> {
    rows.iter().map(|r| J::Array(r.iter().map(cell_j).collect()).to_string()).collect()
}

fn run(lang: Lang, scope: Scope, query: &str, want: &[&[C]]) {
    let view = g::fixture();
    let scope_j = match scope {
        Scope::All => json!("all"),
        Scope::Ctx(c) => id_j(c),
    };
    let reply = metastrudel_ref_bridge::ask(&json!({
        "kind": "frontend-eval",
        "lang": match lang { Lang::Sparql => "sparql", Lang::Cypher => "cypher" },
        "home": id_j(g::LIB),
        "scope": scope_j,
        "query": query,
        "commits": [{ "tx": 1000, "delta": view.ops.iter().map(op_j).collect::<Vec<_>>() }],
    }));
    assert!(reply.get("error").is_none(), "{query}: {}", reply["error"]);
    assert_eq!(reply["commits"][0]["ok"], json!(true), "{query}: the fixture commits");
    let want = golden(want);
    let reference: BTreeSet<String> =
        reply["refSet"].as_array().unwrap().iter().map(|r| r.to_string()).collect();
    assert_eq!(reference, want, "reference rows of {query}");
    assert_eq!(reply["agree"], json!(true), "reference translated run of {query}");

    let store = MemStore::open(Arc::new(SystemClock), metastrudel_core::identity::blake3);
    let mut tx = store.write().unwrap();
    for op in &view.ops {
        if let Op::Assert(e) = op {
            tx.put(e.clone());
        }
    }
    commit(tx, &NoopChecker).unwrap();
    let v = store.view(AsOf::Now).unwrap();
    let out = run_frontend(lang, query, g::LIB, scope, &v, FrontendRunOptions::default()).unwrap();
    let FrontendOutput::Rows { rows, .. } = out else { panic!("{query}: expected rows") };
    let got: Vec<String> = rows
        .iter()
        .map(|r| J::Array(r.iter().map(|c| c.as_ref().map(term_j).unwrap_or(J::Null)).collect()).to_string())
        .collect();
    assert_eq!(got.len(), got.iter().collect::<BTreeSet<_>>().len(), "{query}: answers are sets");
    assert_eq!(got.into_iter().collect::<BTreeSet<_>>(), want, "engine rows of {query}");
}

const SP: Lang = Lang::Sparql;
const CY: Lang = Lang::Cypher;
const ALL: Scope = Scope::All;
use g::{ALICE, BOB, CAROL, DAN, EVE};

// @tg: verifies:: [[openspec:frontends#Patterns map to Links]] {level: differential}
#[test]
fn patterns_map_to_links() {
    let knows: &[&[C]] = &[&[R(ALICE), R(BOB)], &[R(ALICE), R(CAROL)], &[R(BOB), R(CAROL)], &[R(CAROL), R(ALICE)]];
    run(SP, ALL, "SELECT ?x ?y WHERE { ?x ms:knows ?y }", knows);
    run(CY, ALL, "MATCH (x)-[:knows]->(y) RETURN x, y", knows);
    run(CY, ALL, "MATCH (y)<-[:knows]-(x) RETURN x, y", knows);
}

// @tg: verifies:: [[openspec:frontends#Cypher relationship patterns]] {level: differential}
#[test]
fn cypher_relationship_patterns() {
    // Relationship uniqueness: a and c cannot be reached over the same relationship.
    run(CY, ALL, "MATCH (a)-[:knows]->(b)<-[:knows]-(c) RETURN a, c", &[&[R(ALICE), R(BOB)], &[R(BOB), R(ALICE)]]);
    run(CY, ALL, "MATCH (a {name: \"Bob\"})-[:knows]-(b) RETURN b", &[&[R(ALICE)], &[R(CAROL)]]);
}

// @tg: verifies:: [[openspec:frontends#Property paths expand into patterns]] {level: differential}
#[test]
fn property_paths_expand_into_patterns() {
    run(
        SP, ALL, "SELECT ?x ?z WHERE { ?x ms:knows/ms:knows ?z }",
        &[&[R(ALICE), R(CAROL)], &[R(ALICE), R(ALICE)], &[R(BOB), R(ALICE)], &[R(CAROL), R(BOB)], &[R(CAROL), R(CAROL)]],
    );
    run(SP, ALL, "SELECT ?x WHERE { ms:carol ^ms:knows ?x }", &[&[R(ALICE)], &[R(BOB)]]);
    run(SP, ALL, "SELECT ?y WHERE { ms:alice (ms:knows|ms:parent) ?y }", &[&[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
}

// @tg: verifies:: [[openspec:frontends#Class and label patterns are derived typing]] {level: differential}
#[test]
fn class_and_label_patterns() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (x:Person) RETURN x", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (x:Robot) RETURN x", &[&[R(DAN)]]);
}

// @tg: verifies:: [[openspec:frontends#Cypher properties are Attribute links#Property map filters]] {level: differential}
#[test]
fn cypher_properties_are_attribute_links() {
    run(CY, ALL, "MATCH (p:Person {name: \"Alice\"}) RETURN p", &[&[R(ALICE)]]);
    run(CY, ALL, "MATCH (p:Person) RETURN p.age", &[&[I(30)], &[I(15)], &[Null], &[I(40)]]);
}

// @tg: verifies:: [[openspec:frontends#Cypher properties are Attribute links]] {level: differential}
#[test]
fn multi_valued_property_note_appears_exactly_when_single_valued_fails() {
    use metastrudel_frontends::rows::{multi_valued_properties, FrontendNote};
    let view = g::fixture();
    let store = MemStore::open(Arc::new(SystemClock), metastrudel_core::identity::blake3);
    let mut tx = store.write().unwrap();
    for op in &view.ops {
        if let Op::Assert(e) = op {
            tx.put(e.clone());
        }
    }
    commit(tx, &NoopChecker).unwrap();
    let v = store.view(AsOf::Now).unwrap();
    let notes = multi_valued_properties(&v, ALL, &[g::NICK]).unwrap();
    assert_eq!(notes, vec![FrontendNote::MultiValuedProperty { subject: ALICE, attr: g::NICK, count: 2 }]);
    for single in [g::AGE, g::NAME] {
        assert!(multi_valued_properties(&v, ALL, &[single]).unwrap().is_empty());
    }
}

// @tg: verifies:: [[openspec:frontends#GRAPH is a scope#Default graph is the request scope]] {level: differential}
// @tg: verifies:: [[openspec:frontends#GRAPH is a scope#Named graph is a Context]] {level: differential}
// @tg: verifies:: [[openspec:frontends#GRAPH is a scope#GRAPH outside the request scope reads nothing]] {level: differential}
#[test]
fn graph_is_a_scope() {
    run(SP, Scope::Ctx(g::TEAM7), "SELECT ?n WHERE { ?x ms:name ?n }", &[&[S("Bob")]]);
    run(SP, ALL, "SELECT ?n WHERE { GRAPH ms:team42 { ?x ms:name ?n } }", &[&[S("Eve")]]);
    run(SP, Scope::Ctx(g::TEAM7), "SELECT ?n WHERE { GRAPH ms:team42 { ?x ms:name ?n } }", &[]);
}

// @tg: verifies:: [[openspec:frontends#Optional patterns compile to presence masks]] {level: differential}
#[test]
fn optional_patterns_compile_to_presence_masks() {
    run(
        SP, ALL, "SELECT ?x ?a WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } }",
        &[&[R(ALICE), I(30)], &[R(BOB), I(15)], &[R(CAROL), Null], &[R(EVE), I(40)]],
    );
    run(
        CY, ALL, "MATCH (x:Person) OPTIONAL MATCH (x)-[:knows]->(y) RETURN x, y",
        &[&[R(ALICE), R(BOB)], &[R(ALICE), R(CAROL)], &[R(BOB), R(CAROL)], &[R(CAROL), R(ALICE)], &[R(EVE), Null]],
    );
}

// @tg: verifies:: [[openspec:frontends#Optional patterns are well-designed]] {level: differential}
#[test]
fn well_designed_cases() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person OPTIONAL { ?x ms:age ?a } FILTER(!BOUND(?a)) }", &[&[R(CAROL)]]);
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person FILTER NOT EXISTS { ?x ms:knows ?y } }", &[&[R(EVE)]]);
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person MINUS { ?x ms:age ?a } }", &[&[R(CAROL)]]);
    // A filter inside OPTIONAL uses the outer variable.
    run(
        SP, ALL, "SELECT ?x ?y WHERE { ?x a ms:Person OPTIONAL { ?x ms:knows ?y FILTER(?x != ms:alice) } }",
        &[&[R(ALICE), Null], &[R(BOB), R(CAROL)], &[R(CAROL), R(ALICE)], &[R(EVE), Null]],
    );
}

// @tg: verifies:: [[openspec:frontends#Absence patterns#MINUS with no shared variable]] {level: differential}
#[test]
fn absence_patterns() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person MINUS { ?y a ms:Robot } }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (x:Person) WHERE NOT (x)-[:knows]->() RETURN x", &[&[R(EVE)]]);
}

// @tg: verifies:: [[openspec:frontends#Existence patterns]] {level: differential}
#[test]
fn existence_patterns() {
    run(SP, ALL, "SELECT ?x WHERE { ?x a ms:Person FILTER EXISTS { ?x ms:knows ?y } }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
    run(CY, ALL, "MATCH (x:Person) WHERE (x)-[:knows]->(:Person) RETURN x", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
}

// @tg: verifies:: [[openspec:frontends#Comparisons follow closed primitives]] {level: differential}
#[test]
fn comparisons_follow_closed_primitives() {
    run(SP, ALL, "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a >= 18 && ?a < 40) }", &[&[R(ALICE)]]);
    run(SP, ALL, "SELECT ?x WHERE { ?x ms:age ?a FILTER(?a < 18 || ?a > 35) }", &[&[R(BOB)], &[R(EVE)]]);
    run(CY, ALL, "MATCH (p:Person) WHERE p.age > 20 RETURN p", &[&[R(ALICE)], &[R(EVE)]]);
    // Three-valued: carol's age is null, so NOT null is not true.
    run(CY, ALL, "MATCH (p:Person) WHERE NOT p.age > 20 RETURN p", &[&[R(BOB)]]);
    run(CY, ALL, "MATCH (p:Person) WHERE p.age IS NULL RETURN p", &[&[R(CAROL)]]);
}

// @tg: verifies:: [[openspec:frontends#Answers are sets]] {level: differential}
#[test]
fn answers_are_sets() {
    // alice knows two people, but she is one answer.
    run(SP, ALL, "SELECT ?x WHERE { ?x ms:knows ?y }", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
    run(CY, ALL, "MATCH (x)-[:knows]->(y) RETURN x", &[&[R(ALICE)], &[R(BOB)], &[R(CAROL)]]);
}
