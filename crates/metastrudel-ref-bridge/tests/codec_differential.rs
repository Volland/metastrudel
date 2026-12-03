//! Differential commits of stored queries (add-query-codec task 9.3, design
//! D11): generated canonical programs are encoded through the ABI and committed
//! on the in-memory store and on `metastrudel-ref serve`, and both must give
//! identical outcomes, with scans for `q:target`, `q:type`, `q:isa` and the
//! members of a clause after every commit.
//!
//! Besides the programs, a case may hold faults and retractions:
//! - a program whose constants point at an element that is not live
//!   (`dangling-ref` on both sides);
//! - a hand-built malformed node, a key Link whose object was changed after
//!   encoding (`key-hash` on both sides);
//! - the retraction of an element a stored program refers to (`key-stable`);
//! - the retraction of a program with `retractProgram`, after which every other
//!   program still decodes to what was stored.
//!
//! `cargo test -p metastrudel-ref-bridge --features differential --release --test codec_differential -- --nocapture`;
//! `DIFF_CASES=<n>` changes the number of cases (default 1,000).
#![cfg(feature = "differential")]

#[path = "../../metastrudel-codec/tests/gen/mod.rs"]
mod gen;

use gen::{locals, locals_of, refs, Locals, B};
use metastrudel_codec::{clause_ids, load, load_home, q, root_of, Codec, LeanCodec};
use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{Delta, Op};
use metastrudel_core::prelude as p;
use metastrudel_core::query::{Local, Program};
use metastrudel_core::store::{NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Id, NewElement, ScanPattern, Term, TyFilter, Value};
use metastrudel_core::vocab::Q_LIBRARY;
use metastrudel_id::SystemClock;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, AsOfSpec, Request, ScanSpec};
use metastrudel_store_mem::{commit, MemStore};
use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError, TestRunner};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// The library that homes the generated programs.
const LIB: Id = Id(0x111d4);
/// An id that is never live: the target of a dangling constant.
const DEAD: Id = Id(9_999_999);
/// `q:type` and `q:isa`: the type slot of a Match, exact and subtype-closed.
const Q_TYPE: Id = Id(32806);
const Q_ISA: Id = Id(32807);

/// The targets every case starts with: two types, a link type and three nodes.
fn targets() -> Vec<(Id, Id)> {
    let tys = [p::TYPE, p::TYPE, p::LINK_TYPE, p::NODE, p::NODE, p::NODE];
    tys.iter().enumerate().map(|(i, t)| (Id(1_000_001 + i as u128), *t)).collect()
}

fn atom(id: Id, home: Id, ty: Id) -> NewElement {
    NewElement { id, home, ty, link: None, valid: None }
}

/// What a commit of the case was meant to show.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Setup,
    Program,
    Dangling,
    Malformed,
    RetractTarget,
    RetractProgram,
}

struct Case {
    request: Request,
    kinds: Vec<Kind>,
    /// Programs checked to decode unchanged after another program was retracted.
    decodes_checked: usize,
}

/// The Rust-side state of a case while it is generated: commits go to a store
/// so that `load`, `load_home` and `retractProgram` see the live graph.
struct Gen<'a> {
    codec: &'a LeanCodec,
    store: MemStore,
    commits: Vec<(Delta, i64)>,
    kinds: Vec<Kind>,
    clock: i64,
}

impl Gen<'_> {
    /// Commits `d` on the Rust store and records it; whether it was accepted.
    fn commit(&mut self, d: Delta, kind: Kind) -> bool {
        self.clock += 100;
        let mut tx = self.store.write().unwrap();
        for op in &d {
            match op {
                Op::Assert(n) => tx.put(n.clone()),
                Op::Retract(x) => tx.retract(*x),
            }
        }
        let ok = commit(tx, &NoopChecker).is_ok();
        self.commits.push((d, self.clock));
        self.kinds.push(kind);
        ok
    }
    fn view(&self) -> impl metastrudel_core::store::ReadView + '_ {
        self.store.view(AsOf::Now).unwrap()
    }
}

fn asserts(els: Vec<NewElement>) -> Delta {
    els.into_iter().map(Op::Assert).collect()
}

fn generate(codec: &LeanCodec, live: &Locals, dead: &Locals, ch: &[u32]) -> Result<Case, String> {
    let mut g = Gen {
        codec,
        store: MemStore::open(Arc::new(SystemClock), blake3),
        commits: vec![],
        kinds: vec![],
        clock: 0,
    };
    let mut setup = vec![Op::Assert(atom(LIB, p::ROOT, Q_LIBRARY))];
    setup.extend(targets().into_iter().map(|(x, t)| Op::Assert(atom(x, p::ROOT, t))));
    if !g.commit(setup, Kind::Setup) {
        return Err("the setup was rejected".into());
    }

    let mut b = B { ch, i: 0, next_var: 0, l: live };
    // The stored programs: root, program, locals.
    let mut stored: Vec<(Id, Program, Vec<Local>)> = Vec::new();
    let mut first_clause = None;
    for _ in 0..1 + b.pick(3) {
        let fault = b.pick(100);
        let (q, l) = if fault < 12 {
            let mut d = B { ch, i: b.i, next_var: 0, l: dead };
            let q = d.program();
            b.i = d.i;
            (q, dead)
        } else {
            (b.program(), live)
        };
        let ls = locals_of(l, &q);
        let els = g.codec.encode(LIB, &q, &ls).map_err(|e| format!("encode {q:?}: {e:?}"))?;
        let root = root_of(&els).ok_or("no root")?;
        let dangling = refs(&q).contains(&DEAD);
        if (12..22).contains(&fault) {
            // A hand-built malformed node: one key Link's Int object changed.
            let mut els = els;
            let k = els.iter().position(|n| matches!(n.link, Some((_, Term::Val(Value::Int(_)))))).ok_or("no Int key Link")?;
            if let Some((_, Term::Val(Value::Int(i)))) = &mut els[k].link {
                *i += 1000;
            }
            g.commit(asserts(els), Kind::Malformed);
            continue;
        }
        if first_clause.is_none() {
            first_clause = clause_ids(root, &els).first().copied();
        }
        let kind = if dangling { Kind::Dangling } else { Kind::Program };
        let ok = g.commit(asserts(els), kind);
        if kind == Kind::Program && !ok {
            return Err(format!("an encoded program did not commit: {q:?}"));
        }
        if ok {
            stored.push((root, q, ls));
        }
    }

    let mut decodes_checked = 0;
    for _ in 0..b.pick(3) {
        if stored.is_empty() {
            break;
        }
        if b.pick(2) == 0 {
            // Retract an element a stored program refers to.
            let (_, q, _) = &stored[b.pick(stored.len() as u32) as usize];
            let ts: Vec<Id> = refs(q).into_iter().filter(|x| targets().iter().any(|(t, _)| t == x)).collect();
            if let Some(&t) = ts.get(b.pick(ts.len().max(1) as u32) as usize) {
                if g.commit(vec![Op::Retract(t)], Kind::RetractTarget) {
                    return Err(format!("retracting the referenced {t:?} was accepted"));
                }
            }
        } else {
            // Retract a program; the others still decode as stored.
            let k = b.pick(stored.len() as u32) as usize;
            let (root, _, _) = stored[k].clone();
            let d = {
                let view = g.view();
                g.codec.retract_program(LIB, root, &load_home(&view, LIB).map_err(|e| format!("load: {e}"))?).map_err(|e| format!("retract: {e:?}"))?
            };
            if !g.commit(d, Kind::RetractProgram) {
                return Err(format!("the retraction of program {root:?} was rejected"));
            }
            stored.retain(|(r, _, _)| *r != root);
            let view = g.view();
            if load(&view, root).map_err(|e| format!("load: {e}"))?.is_some() {
                return Err(format!("program {root:?} is still live"));
            }
            for (r, q, ls) in &stored {
                let qg = load(&view, *r).map_err(|e| format!("load: {e}"))?.ok_or(format!("program {r:?} was lost"))?;
                let back = g.codec.decode(&qg).map_err(|e| format!("decode {r:?}: {e:?}"))?;
                if back != (q.clone(), ls.clone()) {
                    return Err(format!("program {r:?} decodes differently after a retraction"));
                }
                decodes_checked += 1;
            }
        }
    }

    let scan = |name: &str, pattern: ScanPattern| ScanSpec {
        name: name.into(),
        as_of: AsOfSpec { tx: None, valid: None },
        pattern,
    };
    let mut scans = vec![
        scan("q:target", ScanPattern { ty: Some(TyFilter::Exact(q::TARGET)), home: Some(LIB), ..Default::default() }),
        scan("q:type", ScanPattern { ty: Some(TyFilter::Exact(Q_TYPE)), ..Default::default() }),
        scan("q:isa", ScanPattern { ty: Some(TyFilter::Exact(Q_ISA)), ..Default::default() }),
    ];
    if let Some(c) = first_clause {
        scans.push(scan("clause members", ScanPattern { member_of: Some(c), ..Default::default() }));
    }
    Ok(Case {
        request: Request { hash: "blake3".into(), commits: g.commits, scans, ..Request::default() },
        kinds: g.kinds,
        decodes_checked,
    })
}

/* ---------- the property ---------- */

#[derive(Default)]
struct Tally {
    cases: usize,
    by_kind: BTreeMap<String, (usize, usize)>,
    rules: BTreeMap<String, usize>,
    decodes_checked: usize,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

/// The rule names of the violations of commit `i` in a reply.
fn rules_at(reply: &serde_json::Value, i: usize) -> Vec<String> {
    reply["commits"][i]["result"]["err"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|v| v["rule"].as_str().map(String::from))
        .collect()
}

fn check(codec: &LeanCodec, live: &Locals, dead: &Locals, ch: &[u32]) -> Result<(), TestCaseError> {
    let case = generate(codec, live, dead, ch).map_err(TestCaseError::fail)?;
    let req = vectors::request_j(&case.request);
    let lean = vectors::normalise(metastrudel_ref_bridge::ask(&req));
    let mut h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, blake3));
    let rust = vectors::normalise(vectors::run_request(&mut h, &case.request));
    if lean != rust {
        let vector = serde_json::json!({ "format": 1, "capability": "regressions", "requirement": "generated",
            "scenario": "codec divergence", "request": req, "expected": lean });
        return Err(TestCaseError::fail(format!("Rust and metastrudel-ref diverge.\nVECTOR: {vector}")));
    }
    let mut t = TALLY.lock().unwrap();
    let t = t.get_or_insert_with(Tally::default);
    t.cases += 1;
    t.decodes_checked += case.decodes_checked;
    for (i, k) in case.kinds.iter().enumerate() {
        let rules = rules_at(&lean, i);
        let want = match k {
            Kind::Dangling => Some("dangling-ref"),
            Kind::Malformed => Some("key-hash"),
            Kind::RetractTarget => Some("key-stable"),
            _ => None,
        };
        if let Some(w) = want {
            prop_assert!(rules.iter().any(|r| r == w), "commit {i} ({k:?}) gave {rules:?}, not {w}");
        } else {
            prop_assert!(rules.is_empty(), "commit {i} ({k:?}) was rejected: {rules:?}");
        }
        let e = t.by_kind.entry(format!("{k:?}")).or_default();
        e.0 += 1;
        e.1 += rules.is_empty() as usize;
        for r in rules {
            *t.rules.entry(r).or_default() += 1;
        }
    }
    Ok(())
}

// @tg: verifies:: [[openspec:query-codec#Encoded programs commit]] {level: differential}
// @tg: verifies:: [[openspec:query-codec#Stored-query homes]] {level: differential}
// @tg: verifies:: [[openspec:query-codec#Stored queries are queryable]] {level: differential}
// @tg: verifies:: [[openspec:query-codec#Stored-query validity]] {level: differential}
// @tg: verifies:: [[openspec:query-codec#Query references pin their targets]] {level: differential}
// @tg: verifies:: [[openspec:query-codec#Retracting a stored query]] {level: differential}
#[test]
fn stored_queries_commit_alike_on_rust_and_metastrudel_ref() {
    let cases: u32 = std::env::var("DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(1000);
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let ts: Vec<Id> = targets().into_iter().map(|(x, _)| x).collect();
    let live = locals(&codec, LIB, ts);
    let dead = locals(&codec, LIB, vec![DEAD]);
    let config = Config { cases, failure_persistence: None, ..Config::default() };
    let mut runner = TestRunner::new_with_rng(
        config,
        proptest::test_runner::TestRng::deterministic_rng(proptest::test_runner::RngAlgorithm::ChaCha),
    );
    let result = runner.run(&prop::collection::vec(any::<u32>(), 32..400), |ch| check(&codec, &live, &dead, &ch));
    if let Err(e) = result {
        panic!("{e}");
    }
    let t = TALLY.lock().unwrap().take().unwrap_or_default();
    eprintln!("codec differential: {} cases, {} decodes checked after a retraction", t.cases, t.decodes_checked);
    for (k, (n, ok)) in &t.by_kind {
        eprintln!("  {k:<15} {n:>6} commits, {ok:>6} accepted");
    }
    for (r, n) in &t.rules {
        eprintln!("  rule {r:<14} {n}");
    }
    assert_eq!(t.cases, cases as usize);
    for k in ["Program", "Dangling", "Malformed", "RetractTarget", "RetractProgram"] {
        assert!(t.by_kind.get(k).is_some_and(|(n, _)| *n > 0), "no {k} commit was generated");
    }
    assert!(t.decodes_checked > 0, "no program was decoded after a retraction");
}
