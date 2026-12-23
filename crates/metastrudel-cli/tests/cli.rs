//! `metastrudel query` through the real binary (add-query-frontends task 7.4).

use metastrudel_codec::q;
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::prelude;
use metastrudel_core::store::{NoopChecker, OpenDurable, Store, WriteTx};
use metastrudel_core::types::{Id, NewElement, Term, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_id::SystemClock;
use metastrudel_store_redb::RedbStore;
use std::path::Path;
use std::process::{Command, Output};
use std::sync::Arc;

const LIB: u128 = 80_100;
const PERSON: u128 = 80_200;
const ALICE: u128 = 81_001;
const BOB: u128 = 81_002;
const KNOWS: u128 = 80_201;
const EDGE: u128 = 82_001;

fn atom(id: u128, home: Id, ty: Id) -> NewElement {
    NewElement { id: Id(id), home, ty, link: None, valid: None }
}

fn qname(home: Id, symbol: &str, target: Id) -> Vec<NewElement> {
    let es = [
        KeyEntry { ty: q::SYMBOL, object: Term::Val(Value::Str(symbol.into())), subs: vec![] },
        KeyEntry { ty: q::TARGET, object: Term::Ref(target), subs: vec![] },
    ];
    let n = content_id(blake3, home, Q_NAME, &es);
    let mut out = vec![NewElement { id: n, home, ty: Q_NAME, link: None, valid: None }];
    for e in es {
        out.push(NewElement {
            id: key_link_id(blake3, n, &e),
            home,
            ty: e.ty,
            link: Some((n, e.object.clone())),
            valid: None,
        });
    }
    out
}

/// A store where alice knows bob at `t1`, and that link retracted at a later commit. Returns `t1`.
fn build(path: &Path) -> i64 {
    let (store, _) = RedbStore::open(path, Arc::new(SystemClock), blake3).unwrap();
    let mut tx = store.write().unwrap();
    for e in [
        atom(LIB, prelude::ROOT, Q_LIBRARY),
        atom(PERSON, prelude::ROOT, prelude::TYPE),
        atom(ALICE, prelude::ROOT, Id(PERSON)),
        atom(BOB, prelude::ROOT, Id(PERSON)),
        atom(KNOWS, prelude::ROOT, prelude::LINK_TYPE),
        NewElement { id: Id(EDGE), home: prelude::ROOT, ty: Id(KNOWS), link: Some((Id(ALICE), Term::Ref(Id(BOB)))), valid: None },
    ] {
        tx.put(e);
    }
    for (sym, t) in [("Person", PERSON), ("alice", ALICE), ("bob", BOB), ("knows", KNOWS)] {
        for n in qname(Id(LIB), sym, Id(t)) {
            tx.put(n);
        }
    }
    metastrudel_core::kernel::commit(tx, &NoopChecker).unwrap();
    let t1 = store.last_commit();
    let mut tx = store.write().unwrap();
    tx.retract(Id(EDGE));
    metastrudel_core::kernel::commit(tx, &NoopChecker).unwrap();
    t1
}

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_metastrudel")).args(args).output().unwrap()
}

fn rows(out: &Output) -> usize {
    assert!(out.status.success(), "{}: {}", out.status, String::from_utf8_lossy(&out.stderr));
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    v["rows"].as_array().unwrap().len()
}

// @tg: verifies:: [[openspec:frontends#Requests carry scope and time#Time travel]] {level: integration}
#[test]
fn time_travel_through_the_cli() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db.redb");
    let t1 = build(&path);
    let (store, home) = (path.to_str().unwrap(), LIB.to_string());
    let q = "MATCH (a:Person)-[:knows]->(b:Person) RETURN a";
    let t = t1.to_string();
    let past = cli(&["query", "--lang", "cypher", "--store", store, "--home", &home, "--as-of-tx", &t, q]);
    let now = cli(&["query", "--lang", "cypher", "--store", store, "--home", &home, q]);
    assert_eq!(rows(&past), 1, "the link before its retraction");
    assert_eq!(rows(&now), 0, "no link after it");
}

#[test]
fn sparql_language_comes_from_the_config() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db.redb");
    build(&path);
    let cfg = dir.path().join("metastrudel.toml");
    std::fs::write(&cfg, "[frontend]\nimpl = \"sparql\"\n").unwrap();
    let out = cli(&[
        "query", "--config", cfg.to_str().unwrap(), "--store", path.to_str().unwrap(),
        "--home", &LIB.to_string(), "SELECT ?x WHERE { ?x a ms:Person }",
    ]);
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(v["results"]["bindings"].as_array().unwrap().len(), 2);
}

#[test]
fn explain_prints_a_plan_and_runs_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db.redb");
    build(&path);
    let out = cli(&[
        "query", "--lang", "cypher", "--explain", "--store", path.to_str().unwrap(),
        "--home", &LIB.to_string(), "MATCH (p:Person) RETURN p",
    ]);
    assert!(out.status.success(), "{}: {}", out.status, String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains("route: Datalog"), "{text}");
}

#[test]
fn bad_requests_fail_with_a_message() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("db.redb");
    build(&path);
    let (store, home) = (path.to_str().unwrap(), LIB.to_string());
    // no language anywhere
    let o = cli(&["query", "--store", store, "--home", &home, "MATCH (p) RETURN p"]);
    assert_eq!(o.status.code(), Some(2));
    // unknown front-end
    let o = cli(&["query", "--lang", "gremlin", "--store", store, "--home", &home, "x"]);
    assert_eq!(o.status.code(), Some(2));
    // a syntax error is a failure, not a result
    let o = cli(&["query", "--lang", "cypher", "--store", store, "--home", &home, "MATCH ("]);
    assert_eq!(o.status.code(), Some(1));
    assert!(o.stdout.is_empty());
    // a missing store is not created
    let missing = dir.path().join("none.redb");
    let o = cli(&["query", "--lang", "cypher", "--store", missing.to_str().unwrap(), "--home", &home, "MATCH (p) RETURN p"]);
    assert_eq!(o.status.code(), Some(1));
    assert!(!missing.exists());
}
