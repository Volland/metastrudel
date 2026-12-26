//! openCypher TCK conformance (add-query-frontends 9.2, 9.3): the scenarios of
//! `testvectors/frontends/cypher/tck/corpus.json`, run through the Cypher front-end and the
//! Datalog engine on a store built by the test-only setup loader of design D10.
//!
//! The loader never goes through the front-end: it asserts one Atom per node (typed by its
//! label, or by a synthetic type that is `sub_of` each label of a multi-label node), one Link
//! per relationship, and one Attribute link per property, each named by its label, type or key.
//!
//! `cargo test -p metastrudel-engine --release --test cypher_conformance -- --nocapture`
//! `CONF_MODE=static` rewrites `static.tsv`; `CONF_MODE=probe` prints without enforcing.

use metastrudel_codec::q;
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::prelude as p;
use metastrudel_core::store::{NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Id, NewElement, Scope, Term, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_engine::frontend::{run_frontend, FrontendOutput, FrontendRunError, FrontendRunOptions};
use metastrudel_frontends::{CompileError, Lang};
use metastrudel_id::SystemClock;
use metastrudel_store_mem::{commit, MemStore};
use serde_json::Value as J;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::Arc;

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/frontends/cypher")
}

/// The canonical text of a property map: `k=i:1,name=s:x`, keys sorted.
fn canon_props(props: &BTreeMap<String, String>) -> String {
    props.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(",")
}

/// The canonical text of a scalar in the corpus's `{"int":1}` form, or `None` if unsupported.
fn canon_scalar(j: &J) -> Option<String> {
    if let Some(i) = j.get("int") {
        return Some(format!("i:{i}"));
    }
    if let Some(s) = j.get("str") {
        return Some(format!("s:{}", s.as_str()?));
    }
    if let Some(b) = j.get("bool") {
        return Some(format!("b:{b}"));
    }
    if j.get("null").is_some() {
        return Some("null".into());
    }
    None
}

fn canon_props_json(j: &J) -> Option<String> {
    let mut m = BTreeMap::new();
    for (k, v) in j.as_object()? {
        m.insert(k.clone(), canon_scalar(v)?);
    }
    Some(canon_props(&m))
}

/// The canonical text of one expected cell, or `None` for a float, list, map or path.
fn canon_expected(c: &J) -> Option<String> {
    if let Some(n) = c.get("node") {
        let labels: Vec<&str> = n["labels"].as_array()?.iter().filter_map(|l| l.as_str()).collect();
        return Some(format!("N({}){{{}}}", labels.join(","), canon_props_json(&n["props"])?));
    }
    if let Some(r) = c.get("rel") {
        return Some(format!("R({}){{{}}}", r["type"].as_str()?, canon_props_json(&r["props"])?));
    }
    canon_scalar(c)
}

#[derive(Debug)]
enum Verdict {
    Pass,
    Fail(String),
    Skipped(String),
    Rejected(String),
}

fn kind_of(v: &Verdict) -> &'static str {
    match v {
        Verdict::Pass => "pass",
        Verdict::Fail(_) => "fail",
        Verdict::Skipped(_) => "skipped",
        Verdict::Rejected(_) => "rejected",
    }
}

fn detail_of(v: &Verdict) -> String {
    match v {
        Verdict::Pass => String::new(),
        Verdict::Fail(d) | Verdict::Skipped(d) | Verdict::Rejected(d) => d.replace('\n', " | "),
    }
}

struct Loaded {
    store: MemStore,
    lib: Id,
    data: Id,
    /// Element id -> canonical text of the node or relationship it is.
    canon: BTreeMap<Id, String>,
}

fn val(j: &J) -> Value {
    if let Some(i) = j.get("int") {
        Value::Int(i.as_i64().expect("int in range"))
    } else if let Some(s) = j.get("str") {
        Value::Str(s.as_str().unwrap().into())
    } else {
        Value::Bool(j["bool"].as_bool().unwrap())
    }
}

fn props_canon(j: &J) -> String {
    canon_props_json(j).unwrap()
}

/// Load a TCK graph. `Err` is the exclusion reason, `setup-not-loadable` or `unsupported-literal`.
fn load(g: &J) -> Result<Loaded, String> {
    let mut ops: Vec<NewElement> = vec![];
    let mut next = 1_000_000u128;
    let mut fresh = || {
        next += 1;
        Id(next)
    };
    let lib = fresh();
    ops.push(NewElement { id: lib, home: p::ROOT, ty: Q_LIBRARY, link: None, valid: None });
    // The graph is the request scope: nodes, relationships and properties are homed in `data`;
    // types, link types, Attributes and names are schema, homed in Root, so `MATCH (n)` sees nodes only.
    let data = fresh();
    ops.push(NewElement { id: data, home: p::ROOT, ty: p::CONTEXT, link: None, valid: None });
    let mut names: BTreeMap<String, &'static str> = BTreeMap::new();
    let mut named: Vec<(String, Id)> = vec![];
    let mut claim = |s: &str, role: &'static str| -> Result<(), String> {
        match names.insert(s.to_string(), role) {
            Some(r) if r != role => Err(format!("setup-not-loadable: {s} is both a {r} and a {role}")),
            _ => Ok(()),
        }
    };
    let (nodes, rels) = (g["nodes"].as_array().unwrap(), g["rels"].as_array().unwrap());
    let mut label_ty: BTreeMap<String, Id> = BTreeMap::new();
    let mut attr_ty: BTreeMap<String, Id> = BTreeMap::new();
    let mut rel_ty: BTreeMap<String, Id> = BTreeMap::new();
    let atom = |ops: &mut Vec<NewElement>, ty: Id, id: Id| {
        ops.push(NewElement { id, home: p::ROOT, ty, link: None, valid: None });
    };
    for x in nodes.iter().chain(rels.iter()) {
        for k in x["props"].as_object().unwrap().keys() {
            claim(k, "property key")?;
            attr_ty.entry(k.clone()).or_insert_with(|| {
                let id = fresh();
                atom(&mut ops, p::ATTRIBUTE, id);
                named.push((k.clone(), id));
                id
            });
        }
    }
    for n in nodes {
        for l in n["labels"].as_array().unwrap() {
            let l = l.as_str().unwrap();
            claim(l, "label")?;
            label_ty.entry(l.to_string()).or_insert_with(|| {
                let id = fresh();
                atom(&mut ops, p::TYPE, id);
                named.push((l.to_string(), id));
                id
            });
        }
    }
    for r in rels {
        let t = r["type"].as_str().unwrap();
        claim(t, "relationship type")?;
        rel_ty.entry(t.to_string()).or_insert_with(|| {
            let id = fresh();
            atom(&mut ops, p::LINK_TYPE, id);
            named.push((t.to_string(), id));
            id
        });
    }
    let plain = fresh();
    atom(&mut ops, p::TYPE, plain);
    let mut synth: BTreeMap<Vec<String>, Id> = BTreeMap::new();
    let mut node_id: Vec<Id> = vec![];
    let mut canon: BTreeMap<Id, String> = BTreeMap::new();
    for n in nodes {
        let mut ls: Vec<String> = n["labels"].as_array().unwrap().iter().map(|l| l.as_str().unwrap().to_string()).collect();
        ls.sort();
        ls.dedup();
        let ty = match ls.len() {
            0 => plain,
            1 => label_ty[&ls[0]],
            _ => *synth.entry(ls.clone()).or_insert_with(|| {
                let t = fresh();
                atom(&mut ops, p::TYPE, t);
                for l in &ls {
                    let id = fresh();
                    ops.push(NewElement { id, home: p::ROOT, ty: p::SUB_OF, link: Some((t, Term::Ref(label_ty[l]))), valid: None });
                }
                t
            }),
        };
        let id = fresh();
        ops.push(NewElement { id, home: data, ty, link: None, valid: None });
        canon.insert(id, format!("N({}){{{}}}", ls.join(","), props_canon(&n["props"])));
        node_id.push(id);
        for (k, v) in n["props"].as_object().unwrap() {
            let l = fresh();
            ops.push(NewElement { id: l, home: data, ty: attr_ty[k], link: Some((id, Term::Val(val(v)))), valid: None });
        }
    }
    for r in rels {
        let id = fresh();
        let (a, b) = (node_id[r["from"].as_u64().unwrap() as usize], node_id[r["to"].as_u64().unwrap() as usize]);
        let t = r["type"].as_str().unwrap();
        ops.push(NewElement { id, home: data, ty: rel_ty[t], link: Some((a, Term::Ref(b))), valid: None });
        canon.insert(id, format!("R({t}){{{}}}", props_canon(&r["props"])));
        for (k, v) in r["props"].as_object().unwrap() {
            let l = fresh();
            ops.push(NewElement { id: l, home: data, ty: attr_ty[k], link: Some((id, Term::Val(val(v)))), valid: None });
        }
    }
    for (sym, target) in named {
        let es = [
            KeyEntry { ty: q::SYMBOL, object: Term::Val(Value::Str(sym.as_str().into())), subs: vec![] },
            KeyEntry { ty: q::TARGET, object: Term::Ref(target), subs: vec![] },
        ];
        let n = content_id(blake3, lib, Q_NAME, &es);
        ops.push(NewElement { id: n, home: lib, ty: Q_NAME, link: None, valid: None });
        for e in es {
            ops.push(NewElement {
                id: key_link_id(blake3, n, &e),
                home: lib,
                ty: e.ty,
                link: Some((n, e.object.clone())),
                valid: None,
            });
        }
    }
    let store = MemStore::open(Arc::new(SystemClock), blake3);
    let mut tx = store.write().unwrap();
    for e in ops {
        tx.put(e);
    }
    commit(tx, &NoopChecker).map_err(|e| format!("setup-not-loadable: the kernel refused the graph: {e:?}"))?;
    Ok(Loaded { store, lib, data, canon })
}

type Rows = Vec<Vec<String>>;

/// The suite's comparison: multisets, or sequences for `in order`.
fn rows_agree(got: &Rows, want: &Rows, ordered: bool) -> bool {
    let (mut g, mut w) = (got.clone(), want.clone());
    if !ordered {
        g.sort();
        w.sort();
    }
    g == w
}

// @tg: implements:: [[openspec:frontends#Cypher conformance corpus]]
fn run_test(t: &J) -> Verdict {
    let exp = &t["expected"];
    if exp["kind"] == "error" && exp["detail"] != "UndefinedVariable" {
        return Verdict::Skipped(format!("TCK error {} has no counterpart error kind", exp["detail"]));
    }
    if t["writes"] == true {
        return Verdict::Skipped("update: the scenario checks side effects".into());
    }
    let graph = match t["setup"].get("graph") {
        Some(g) => g,
        None => {
            let e = &t["setup"]["error"];
            return Verdict::Skipped(if e["kind"] == "literal" {
                format!("unsupported-literal: {}", e["detail"])
            } else {
                format!("setup-not-loadable: {}", e["detail"])
            });
        }
    };
    let l = match load(graph) {
        Ok(l) => l,
        Err(e) => return Verdict::Skipped(e),
    };
    let query = t["query"].as_str().unwrap_or("");
    let v = l.store.view(AsOf::Now).unwrap();
    let out = run_frontend(Lang::Cypher, query, l.lib, Scope::Ctx(l.data), &v, FrontendRunOptions::default());
    if exp["kind"] == "error" {
        return match out {
            Err(FrontendRunError::Compile(CompileError::Frontend(e))) if e.kind.name() == "undefined-variable" => Verdict::Pass,
            Err(e) => Verdict::Fail(format!("expected undefined-variable, got {e:?}")),
            Ok(_) => Verdict::Fail("the query compiled".into()),
        };
    }
    let out = match out {
        Ok(o) => o,
        Err(FrontendRunError::Compile(CompileError::Frontend(e))) => {
            return Verdict::Rejected(format!(
                "{} {}{}: {}",
                e.kind.name(),
                e.construct.map(|c| format!("{c:?} ")).unwrap_or_default(),
                e.subject.clone().unwrap_or_default(),
                e.message
            ));
        }
        Err(e) => return Verdict::Fail(format!("run failed: {e:?}")),
    };
    let FrontendOutput::Rows { rows, compiled, .. } = out else {
        return Verdict::Fail("unexpected ASK".into());
    };
    let mut want: Rows = vec![];
    for r in exp["rows"].as_array().unwrap() {
        let mut row = vec![];
        for c in r.as_array().unwrap() {
            match canon_expected(c) {
                Some(s) => row.push(s),
                None => return Verdict::Skipped(format!("unsupported-literal: {}", c)),
            }
        }
        want.push(row);
    }
    let got: Rows = rows
        .iter()
        .map(|r| {
            r.iter()
                .map(|c| match c {
                    None => "null".to_string(),
                    Some(Term::Ref(id)) => l.canon.get(id).cloned().unwrap_or_else(|| "?".into()),
                    Some(Term::Val(Value::Int(i))) => format!("i:{i}"),
                    Some(Term::Val(Value::Str(s))) => format!("s:{s}"),
                    Some(Term::Val(Value::Bool(b))) => format!("b:{b}"),
                    Some(Term::Val(v)) => format!("{v:?}"),
                })
                .collect()
        })
        .collect();
    let width = compiled.shape.columns.len();
    if exp["columns"].as_array().unwrap().len() != width {
        return Verdict::Fail(format!("{width} columns, expected {}", exp["columns"].as_array().unwrap().len()));
    }
    if rows_agree(&got, &want, exp["ordered"] == true) {
        Verdict::Pass
    } else {
        Verdict::Fail(format!("rows differ\n   got:  {got:?}\n   want: {want:?}"))
    }
}

const DEVIATIONS: [&str; 10] = [
    "promotion", "ne-two-valued", "mixed-type-order", "bag", "typing-predicate",
    "subtype-predicate", "not-well-designed", "multi-valued-property", "nested-graph", "unknown-name",
];
const EXCLUSIONS: [&str; 6] = [
    "unsupported-construct", "unsupported-literal", "dataset-clause", "update", "result-format", "setup-not-loadable",
];

fn run_all(only: &Option<String>) -> BTreeMap<String, Verdict> {
    let j: J = serde_json::from_str(&std::fs::read_to_string(dir().join("tck/corpus.json")).unwrap()).unwrap();
    let mut out = BTreeMap::new();
    for t in j["tests"].as_array().unwrap() {
        let id = t["id"].as_str().unwrap().to_string();
        if only.as_deref().map_or(false, |o| !id.contains(o)) {
            continue;
        }
        out.insert(id, run_test(t));
    }
    out
}

// @tg: verifies:: [[openspec:frontends#Cypher conformance corpus#TCK manifest is enforced]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Conformance manifests follow fixed rules#A changed count fails the job]] {level: integration}
#[test]
fn tck_manifest_is_enforced() {
    let only = std::env::var("CONF_ONLY").ok();
    let results = run_all(&only);
    if let Ok(out) = std::env::var("CONF_OUT") {
        let lines: Vec<String> = results.iter().map(|(id, v)| format!("{}\t{id}\t{}", kind_of(v), detail_of(v))).collect();
        std::fs::write(out, lines.join("\n")).unwrap();
    }
    match std::env::var("CONF_MODE").as_deref() {
        Ok("static") => {
            let kept: Vec<String> = results
                .iter()
                .filter(|(_, v)| matches!(v, Verdict::Skipped(_) | Verdict::Rejected(_)))
                .map(|(id, v)| format!("{}\t{id}\t{}", kind_of(v), detail_of(v)))
                .collect();
            std::fs::write(dir().join("tck/static.tsv"), kept.join("\n")).unwrap();
            return;
        }
        Ok("probe") => return,
        _ => {}
    }
    let m: J = serde_json::from_str(&std::fs::read_to_string(dir().join("tck/manifest.json")).unwrap()).unwrap();
    let mut problems: Vec<String> = vec![];
    let mut classified: BTreeMap<&str, &J> = BTreeMap::new();
    for e in m["tests"].as_array().unwrap() {
        let id = e["test"].as_str().unwrap();
        if classified.insert(id, e).is_some() {
            problems.push(format!("{id}: classified twice"));
        }
        let (status, reason) = (e["status"].as_str().unwrap(), e["reason"].as_str());
        match (status, reason) {
            ("pass", None) => {}
            ("deviation", Some(r)) if DEVIATIONS.contains(&r) && e.get("adr").is_some() => {}
            ("excluded", Some(r)) if EXCLUSIONS.contains(&r) => {}
            _ => problems.push(format!("{id}: status {status} with reason {reason:?} is not in the closed lists")),
        }
    }
    let mut counts: BTreeMap<String, BTreeMap<&str, usize>> = BTreeMap::new();
    for (id, v) in &results {
        let Some(e) = classified.get(id.as_str()) else {
            problems.push(format!("{id}: in the suite but not in the manifest"));
            continue;
        };
        let status = e["status"].as_str().unwrap();
        let c = counts.entry(e["group"].as_str().unwrap().to_string()).or_default();
        *c.entry("tests").or_default() += 1;
        *c.entry(match status { "pass" => "pass", "deviation" => "deviation", _ => "excluded" }).or_default() += 1;
        match (status, v) {
            ("pass", Verdict::Pass) => {}
            ("pass", v) => problems.push(format!("{id}: classified pass but {}: {}", kind_of(v), detail_of(v))),
            (s, Verdict::Pass) => problems.push(format!("{id}: classified {s} but it passes")),
            ("deviation", Verdict::Skipped(d)) => problems.push(format!("{id}: a deviation must load and run, but it was skipped: {d}")),
            _ => {}
        }
    }
    if only.is_none() {
        for id in classified.keys() {
            if !results.contains_key(*id) {
                problems.push(format!("{id}: in the manifest but not in the suite"));
            }
        }
        for (group, pin) in m["pins"].as_object().unwrap() {
            let have = counts.get(group).cloned().unwrap_or_default();
            for key in ["tests", "pass", "deviation", "excluded"] {
                let want = pin.get(key).and_then(|x| x.as_u64()).unwrap_or(0) as usize;
                if have.get(key).copied().unwrap_or(0) != want {
                    problems.push(format!("{group}: pinned {key} = {want}, found {}", have.get(key).copied().unwrap_or(0)));
                }
            }
        }
    }
    let total = |k: &str| counts.values().map(|c| c.get(k).copied().unwrap_or(0)).sum::<usize>();
    eprintln!("Cypher: {} scenarios, {} pass, {} deviation, {} excluded", total("tests"), total("pass"), total("deviation"), total("excluded"));
    assert!(problems.is_empty(), "{} contradictions:\n{}", problems.len(), problems.join("\n"));
}

// @tg: verifies:: [[openspec:frontends#Cypher conformance corpus#TCK manifest is enforced]] {level: integration}
#[test]
fn in_order_scenarios_compare_as_sequences() {
    let (a, b) = (vec![vec!["i:1".to_string()], vec!["i:2".to_string()]], vec![vec!["i:2".to_string()], vec!["i:1".to_string()]]);
    assert!(!rows_agree(&a, &b, true));
    assert!(rows_agree(&a, &b, false));
    let _ = BTreeSet::<u8>::new();
}
