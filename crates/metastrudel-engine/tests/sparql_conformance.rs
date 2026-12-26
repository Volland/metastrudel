//! W3C SPARQL 1.1 conformance (add-query-frontends 9.1, 9.3): the query evaluation tests
//! of `testvectors/frontends/sparql/w3c/corpus.json`, run through the SPARQL front-end and
//! the Datalog engine on a store built by the test-only RDF loader of design D10.
//!
//! The loader asserts, for the default graph and each named graph of a test:
//! one Atom per IRI resource named by its IRI (a `q:Name` atom in the home library), one
//! link type or Attribute per predicate named by its IRI, one Link per triple homed in the
//! graph (a Context that is a member of the request scope), and for each resource with
//! `rdf:type` objects a synthetic type that is `sub_of` every class of the resource.
//! The default graph is the request scope.
//!
//! `cargo test -p metastrudel-engine --release --test sparql_conformance -- --nocapture`
//! `CONF_MODE=probe` prints one line per test and does not enforce the manifest.

use metastrudel_codec::q;
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::prelude as p;
use metastrudel_core::store::{NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Dec, Id, NewElement, Scope, Term, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_engine::frontend::{run_frontend, FrontendOutput, FrontendRunError, FrontendRunOptions};
use metastrudel_frontends::{CompileError, ErrorKind, Lang};
use metastrudel_id::SystemClock;
use metastrudel_store_mem::{commit, MemStore};
use serde_json::Value as J;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::Arc;

const XSD: &str = "http://www.w3.org/2001/XMLSchema#";
const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";

fn dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/frontends/sparql")
}

/// An RDF term as the corpus stores it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Tm {
    Iri(String),
    Bnode(String),
    Lit(String, Option<String>, Option<String>), // lexical, datatype, language
}

fn tm(j: &J) -> Tm {
    let v = j["v"].as_str().unwrap().to_string();
    match j["t"].as_str().unwrap() {
        "iri" => Tm::Iri(v),
        "bnode" => Tm::Bnode(v),
        _ => Tm::Lit(
            v,
            j.get("dt").and_then(|x| x.as_str()).map(String::from),
            j.get("lang").and_then(|x| x.as_str()).map(String::from),
        ),
    }
}

/// Why a test cannot be loaded or compared: an exclusion reason of design D10.
#[derive(Debug)]
pub enum Skip {
    UnsupportedLiteral(String),
    SetupNotLoadable(String),
}

fn parse_dec(s: &str) -> Option<Dec> {
    let (neg, s) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let (ip, fp) = s.split_once('.').unwrap_or((s, ""));
    if ip.is_empty() && fp.is_empty() || !ip.chars().chain(fp.chars()).all(|c| c.is_ascii_digit()) {
        return None;
    }
    let digits = format!("{ip}{fp}");
    let m: i128 = digits.parse().ok()?;
    let d = Dec::new(if neg { -m } else { m }, u8::try_from(fp.len()).ok()?);
    d.in_bounds().then_some(d)
}

/// The Value a literal denotes, or why it has none.
fn value_of(lex: &str, dt: &Option<String>, lang: &Option<String>) -> Result<Value, Skip> {
    if lang.is_some() {
        return Err(Skip::UnsupportedLiteral(format!("language tag on {lex:?}")));
    }
    let bad = |what: &str| Skip::UnsupportedLiteral(format!("{what} {lex:?}"));
    match dt.as_deref() {
        None => Ok(Value::Str(lex.into())),
        Some(d) => match d.strip_prefix(XSD) {
            Some("string") => Ok(Value::Str(lex.into())),
            Some("integer") => lex.trim_start_matches('+').parse().map(Value::Int).map_err(|_| bad("integer")),
            Some("decimal") => parse_dec(lex).map(Value::Dec).ok_or_else(|| bad("decimal")),
            Some("boolean") => match lex {
                "true" | "1" => Ok(Value::Bool(true)),
                "false" | "0" => Ok(Value::Bool(false)),
                _ => Err(bad("boolean")),
            },
            Some("anyURI") => Ok(Value::Iri(lex.into())),
            _ => Err(Skip::UnsupportedLiteral(format!("datatype {d}"))),
        },
    }
}

type Triple = [Tm; 3];

fn triples(j: &J) -> Vec<Triple> {
    j.as_array().unwrap().iter().map(|t| [tm(&t[0]), tm(&t[1]), tm(&t[2])]).collect()
}

struct Loader {
    ops: Vec<NewElement>,
    next: u128,
    lib: Id,
    dg: Id,
    names: BTreeMap<String, Id>,
    /// Resource id -> IRI, to turn answers back into RDF terms.
    iris: BTreeMap<Id, String>,
}

impl Loader {
    fn new() -> Self {
        let mut l = Loader {
            ops: vec![],
            next: 1_000_000,
            lib: Id(0),
            dg: Id(0),
            names: BTreeMap::new(),
            iris: BTreeMap::new(),
        };
        l.lib = l.atom(p::ROOT, Q_LIBRARY);
        l.dg = l.atom(p::ROOT, p::CONTEXT);
        l
    }

    fn fresh(&mut self) -> Id {
        self.next += 1;
        Id(self.next)
    }

    fn atom(&mut self, home: Id, ty: Id) -> Id {
        let id = self.fresh();
        self.ops.push(NewElement { id, home, ty, link: None, valid: None });
        id
    }

    fn link(&mut self, home: Id, ty: Id, s: Id, o: Term) {
        let id = self.fresh();
        self.ops.push(NewElement { id, home, ty, link: Some((s, o)), valid: None });
    }

    fn name(&mut self, symbol: &str, target: Id) {
        self.names.insert(symbol.to_string(), target);
        let es = [
            KeyEntry { ty: q::SYMBOL, object: Term::Val(Value::Str(symbol.into())), subs: vec![] },
            KeyEntry { ty: q::TARGET, object: Term::Ref(target), subs: vec![] },
        ];
        let n = content_id(blake3, self.lib, Q_NAME, &es);
        self.ops.push(NewElement { id: n, home: self.lib, ty: Q_NAME, link: None, valid: None });
        for e in es {
            self.ops.push(NewElement {
                id: key_link_id(blake3, n, &e),
                home: self.lib,
                ty: e.ty,
                link: Some((n, e.object.clone())),
                valid: None,
            });
        }
    }

    /// Load the graphs of one test.
    fn load(&mut self, default: &[Triple], named: &BTreeMap<String, Vec<Triple>>) -> Result<(), Skip> {
        // Graphs: (home, triples).
        let mut graphs: Vec<(Id, Vec<Triple>)> = vec![(self.dg, default.to_vec())];
        for (g, ts) in named {
            let c = self.atom(self.dg, p::CONTEXT);
            self.name(g, c);
            self.iris.insert(c, g.clone());
            graphs.push((c, ts.clone()));
        }
        // Predicates: Link types when every object is a resource, Attributes when every
        // object is a literal; a predicate used both ways cannot be loaded.
        let mut pred_kind: BTreeMap<String, bool> = BTreeMap::new(); // true = link
        let mut classes: BTreeSet<String> = BTreeSet::new();
        let mut res_classes: BTreeMap<Tm, BTreeSet<String>> = BTreeMap::new();
        let mut resources: BTreeSet<Tm> = BTreeSet::new();
        for (_, ts) in &graphs {
            for [s, pr, o] in ts {
                let Tm::Iri(pi) = pr else {
                    return Err(Skip::SetupNotLoadable("non-IRI predicate".into()));
                };
                if matches!(s, Tm::Lit(..)) {
                    return Err(Skip::SetupNotLoadable("literal subject".into()));
                }
                resources.insert(s.clone());
                if pi == RDF_TYPE {
                    match o {
                        Tm::Iri(c) => {
                            classes.insert(c.clone());
                            res_classes.entry(s.clone()).or_default().insert(c.clone());
                        }
                        _ => return Err(Skip::SetupNotLoadable("rdf:type with a non-IRI object".into())),
                    }
                    continue;
                }
                let is_link = !matches!(o, Tm::Lit(..));
                if let Some(prev) = pred_kind.insert(pi.clone(), is_link) {
                    if prev != is_link {
                        return Err(Skip::SetupNotLoadable(format!("{pi} has resource and literal objects")));
                    }
                }
                if is_link {
                    resources.insert(o.clone());
                }
            }
        }
        // One IRI names one Element: it cannot be a resource, a class, a predicate and a
        // graph at once.
        let mut roles: BTreeMap<&str, &str> = BTreeMap::new();
        let all: Vec<(&str, &str)> = classes
            .iter()
            .map(|c| (c.as_str(), "class"))
            .chain(pred_kind.keys().map(|k| (k.as_str(), "predicate")))
            .chain(named.keys().map(|g| (g.as_str(), "graph")))
            .chain(resources.iter().filter_map(|r| match r {
                Tm::Iri(i) => Some((i.as_str(), "resource")),
                _ => None,
            }))
            .collect();
        for (iri, role) in all {
            if let Some(prev) = roles.insert(iri, role) {
                return Err(Skip::SetupNotLoadable(format!("{iri} is both a {prev} and a {role}")));
            }
        }
        // Check all literals first, so a skip leaves nothing half-built.
        for (_, ts) in &graphs {
            for [_, _, o] in ts {
                if let Tm::Lit(l, d, g) = o {
                    value_of(l, d, g)?;
                }
            }
        }
        for c in &classes {
            let id = self.atom(self.dg, p::TYPE);
            self.name(c, id);
            self.iris.insert(id, c.clone());
        }
        let plain = self.atom(self.dg, p::TYPE);
        let mut synth: BTreeMap<BTreeSet<String>, Id> = BTreeMap::new();
        let mut ids: BTreeMap<Tm, Id> = BTreeMap::new();
        for r in &resources {
            let ty = match res_classes.get(r) {
                None => plain,
                Some(cs) => {
                    if let Some(t) = synth.get(cs) {
                        *t
                    } else {
                        let t = self.atom(self.dg, p::TYPE);
                        for c in cs {
                            let cid = self.names[c];
                            self.link(self.dg, p::SUB_OF, t, Term::Ref(cid));
                        }
                        synth.insert(cs.clone(), t);
                        t
                    }
                }
            };
            let id = self.atom(self.dg, ty);
            if let Tm::Iri(i) = r {
                self.name(i, id);
                self.iris.insert(id, i.clone());
            }
            ids.insert(r.clone(), id);
        }
        let mut pred_ids: BTreeMap<String, Id> = BTreeMap::new();
        for (pi, is_link) in &pred_kind {
            let id = self.atom(self.dg, if *is_link { p::LINK_TYPE } else { p::ATTRIBUTE });
            self.name(pi, id);
            self.iris.insert(id, pi.clone());
            pred_ids.insert(pi.clone(), id);
        }
        for (home, ts) in &graphs {
            let mut seen = BTreeSet::new();
            for t in ts {
                if !seen.insert(t.clone()) {
                    continue;
                }
                let [s, pr, o] = t;
                let Tm::Iri(pi) = pr else { unreachable!() };
                if pi == RDF_TYPE {
                    continue;
                }
                let obj = match o {
                    Tm::Lit(l, d, g) => Term::Val(value_of(l, d, g)?),
                    _ => Term::Ref(ids[o]),
                };
                self.link(*home, pred_ids[pi], ids[s], obj);
            }
        }
        Ok(())
    }
}

/// How one test ended.
#[derive(Debug)]
enum Verdict {
    Pass,
    Fail(String),
    Skipped(String),
    /// Compilation failed with this kind (and construct) before any run.
    Rejected(String),
}

type Rows = Vec<Vec<(String, String)>>;

/// The suite's comparison: as multisets, and as sequences when the query has `ORDER BY`.
fn rows_agree(got: &Rows, want: &Rows, ordered: bool) -> bool {
    let (mut g, mut w) = (got.clone(), want.clone());
    if !ordered {
        g.sort();
        w.sort();
    }
    g == w
}

/// The canonical text of one cell: IRI, a Value in its closed Primitive, or a blank node.
fn canon_expected(t: &Tm) -> Result<String, Skip> {
    Ok(match t {
        Tm::Iri(i) => format!("<{i}>"),
        Tm::Bnode(_) => "_:".to_string(),
        Tm::Lit(l, d, g) => format!("{:?}", value_of(l, d, g)?),
    })
}

fn canon_cell(c: &Option<metastrudel_core::types::Term>, iris: &BTreeMap<Id, String>) -> Option<String> {
    c.as_ref().map(|t| match t {
        Term::Ref(id) => match iris.get(id) {
            Some(i) => format!("<{i}>"),
            None => "_:".to_string(),
        },
        Term::Val(v) => format!("{v:?}"),
    })
}

// @tg: implements:: [[openspec:frontends#SPARQL conformance corpus]]
fn run_test(t: &J) -> Verdict {
    if matches!(t["group"].as_str(), Some("csv-tsv-res" | "json-res")) {
        // These tests are about the serialisation of results, which the rows comparison does not cover.
        return Verdict::Skipped("result-format".into());
    }
    let default = triples(&t["default"]);
    let named: BTreeMap<String, Vec<Triple>> =
        t["named"].as_object().unwrap().iter().map(|(k, v)| (k.clone(), triples(v))).collect();
    let mut l = Loader::new();
    if let Err(s) = l.load(&default, &named) {
        return Verdict::Skipped(format!("{s:?}"));
    }
    let query = t["query"].as_str().unwrap();
    let exp = &t["expected"];
    let store = MemStore::open(Arc::new(SystemClock), blake3);
    let mut run = |l: &Loader| -> Result<FrontendOutput, FrontendRunError> {
        let mut tx = store.write().unwrap();
        for e in &l.ops {
            tx.put(e.clone());
        }
        commit(tx, &NoopChecker).expect("the loader's elements commit");
        let v = store.view(AsOf::Now).unwrap();
        run_frontend(Lang::Sparql, query, l.lib, Scope::Ctx(l.dg), &v, FrontendRunOptions::default())
    };
    let out = match run(&l) {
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
    match (exp["kind"].as_str().unwrap(), out) {
        ("boolean", FrontendOutput::Ask { answer, .. }) => {
            if Some(answer) == exp["value"].as_bool() {
                Verdict::Pass
            } else {
                Verdict::Fail(format!("ASK gave {answer}"))
            }
        }
        ("bindings", FrontendOutput::Rows { compiled, rows, .. }) => {
            let vars: Vec<String> = compiled.shape.columns.iter().map(|(n, _)| n.trim_start_matches(['?', '$']).to_string()).collect();
            let mut want: Rows = vec![];
            for r in exp["rows"].as_array().unwrap() {
                let mut row = vec![];
                for v in &vars {
                    if let Some(c) = r.get(v) {
                        match canon_expected(&tm(c)) {
                            Ok(s) => row.push((v.clone(), s)),
                            Err(s) => return Verdict::Skipped(format!("{s:?}")),
                        }
                    }
                }
                want.push(row);
            }
            let got: Rows = rows
                .iter()
                .map(|r| {
                    vars.iter()
                        .zip(r)
                        .filter_map(|(v, c)| canon_cell(c, &l.iris).map(|s| (v.clone(), s)))
                        .collect()
                })
                .collect();
            if rows_agree(&got, &want, t["ordered"].as_bool().unwrap()) {
                Verdict::Pass
            } else {
                Verdict::Fail(format!("rows differ\n   got:  {got:?}\n   want: {want:?}"))
            }
        }
        (k, _) => Verdict::Fail(format!("expected {k} but the query produced another result form")),
    }
}

fn run_all(only: &Option<String>) -> BTreeMap<String, (Verdict, bool)> {
    let j: J = serde_json::from_str(&std::fs::read_to_string(dir().join("w3c/corpus.json")).unwrap()).unwrap();
    let mut out = BTreeMap::new();
    for t in j["tests"].as_array().unwrap() {
        let id = t["id"].as_str().unwrap().to_string();
        if only.as_deref().map_or(false, |o| !id.contains(o)) {
            continue;
        }
        out.insert(id, (run_test(t), t["ordered"].as_bool().unwrap()));
    }
    out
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

const DEVIATIONS: [&str; 10] = [
    "promotion", "ne-two-valued", "mixed-type-order", "bag", "typing-predicate",
    "subtype-predicate", "not-well-designed", "multi-valued-property", "nested-graph", "unknown-name",
];
const EXCLUSIONS: [&str; 6] = [
    "unsupported-construct", "unsupported-literal", "dataset-clause", "update", "result-format", "setup-not-loadable",
];

// @tg: verifies:: [[openspec:frontends#SPARQL conformance corpus#SPARQL manifest is enforced]] {level: integration}
// @tg: verifies:: [[openspec:frontends#Conformance manifests follow fixed rules#A changed count fails the job]] {level: integration}
#[test]
fn w3c_sparql_manifest_is_enforced() {
    let only = std::env::var("CONF_ONLY").ok();
    let results = run_all(&only);
    if let Ok(out) = std::env::var("CONF_OUT") {
        let lines: Vec<String> = results.iter().map(|(id, (v, _))| format!("{}\t{id}\t{}", kind_of(v), detail_of(v))).collect();
        std::fs::write(out, lines.join("\n")).unwrap();
    }
    match std::env::var("CONF_MODE").as_deref() {
        Ok("static") => {
            // What the front-end decides without evaluating: the input of the classifier.
            let kept: Vec<String> = results
                .iter()
                .filter(|(_, (v, _))| matches!(v, Verdict::Skipped(_) | Verdict::Rejected(_)))
                .map(|(id, (v, _))| format!("{}\t{id}\t{}", kind_of(v), detail_of(v)))
                .collect();
            std::fs::write(dir().join("w3c/static.tsv"), kept.join("\n")).unwrap();
            return;
        }
        Ok("probe") => return,
        _ => {}
    }
    let m: J = serde_json::from_str(&std::fs::read_to_string(dir().join("w3c/manifest.json")).unwrap()).unwrap();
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
    for (id, (v, _)) in &results {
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
    eprintln!("SPARQL: {} tests, {} pass, {} deviation, {} excluded", total("tests"), total("pass"), total("deviation"), total("excluded"));
    assert!(problems.is_empty(), "{} contradictions:\n{}", problems.len(), problems.join("\n"));
}

// @tg: verifies:: [[openspec:frontends#SPARQL conformance corpus#Ordered results compare as a sequence]] {level: integration}
#[test]
fn ordered_results_compare_as_a_sequence() {
    let row = |v: &str| vec![("x".to_string(), v.to_string())];
    let (a, b) = (vec![row("1"), row("2")], vec![row("2"), row("1")]);
    assert!(!rows_agree(&a, &b, true), "the same rows in another order fail an ordered test");
    assert!(rows_agree(&a, &b, false), "and pass an unordered one");
    assert!(rows_agree(&a, &a, true));
}
