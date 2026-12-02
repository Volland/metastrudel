//! Generated differential testing (`openspec:store#Generated differential testing`):
//! proptest generates sequences of commits from the prelude, runs them on the
//! in-memory store and on `metastrudel-ref serve`, and requires identical
//! outcomes, all 64 scan-pattern combinations included. Every kernel check
//! runs on the Rust state after every accepted commit.
//!
//! `cargo test -p metastrudel-store-mem --features differential --release -- --nocapture`
#![cfg(feature = "differential")]

use metastrudel_core::identity::{content_id, key_link_id, HashFn};
use metastrudel_core::kernel::{self, live_set, Graph, Present};
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, AsOfSpec, Request, ScanSpec};
use metastrudel_store_mem::MemStore;
use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError, TestRunner};
use std::collections::BTreeMap;
use std::sync::Mutex;

/* ---------- the generator: an interpreter over random choices ---------- */

struct Choices<'a> {
    ch: &'a [u32],
    i: usize,
}

impl Choices<'_> {
    fn next(&mut self, n: usize) -> usize {
        let v = self.ch.get(self.i).copied().unwrap_or(0) as usize;
        self.i += 1;
        if n == 0 {
            0
        } else {
            v % n
        }
    }
    fn chance(&mut self, pct: usize) -> bool {
        self.next(100) < pct
    }
    fn pick<T: Clone>(&mut self, xs: &[T]) -> Option<T> {
        if xs.is_empty() {
            None
        } else {
            Some(xs[self.next(xs.len())].clone())
        }
    }
}

struct World {
    g: Graph,
    hash: HashFn,
    next: u128,
    clock: Timestamp,
}

fn atom(id: Id, home: Id, ty: Id, valid: Option<Interval>) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid,
    })
}
fn link(id: Id, home: Id, ty: Id, s: Id, o: Term, valid: Option<Interval>) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: Some((s, o)),
        valid,
    })
}

impl World {
    fn fresh(&mut self) -> Id {
        self.next += 1;
        Id(self.next)
    }
    fn live(&self) -> Present {
        Present::new(live_set(&self.g))
    }
    fn client(&self) -> Vec<Element> {
        live_set(&self.g)
            .into_iter()
            // the generator's pool leaves out the prelude and the shipped vocabulary
            .filter(|e| !e.id.is_reserved())
            .collect()
    }
    fn retracted(&self) -> Vec<Element> {
        let s = self.live();
        self.g
            .iter()
            .filter(|e| !e.live() && !s.has(e.id))
            .cloned()
            .collect()
    }
}

fn value(c: &mut Choices) -> Value {
    match c.next(9) {
        0 => Value::Bool(c.chance(50)),
        1 => Value::Int(c.next(2000) as i64 - 1000),
        2 => Value::dec(c.next(100_000) as i128 - 50_000, c.next(5) as u8),
        3 => Value::str(["a", "Alice", "bob", "", "ünïcode"][c.next(5)]),
        4 => Value::Bytes(vec![c.next(256) as u8; c.next(4)]),
        5 => Value::Time(c.next(1_000_000) as i64),
        6 => Value::Duration(c.next(1_000_000) as i64 - 500_000),
        7 => Value::Iri(["urn:x", "http://e/1"][c.next(2)].into()),
        _ => Value::Int(1),
    }
}

/// Content-addressed instance of `ty` (marked with exactly the links in `marks`) in `home`.
fn content(w: &World, home: Id, ty: Id, marks: &[Id], amt: i128) -> (Id, Delta) {
    let es: Vec<KeyEntry> = marks
        .iter()
        .enumerate()
        .map(|(i, l)| KeyEntry {
            ty: *l,
            object: Term::Val(Value::dec(amt + i as i128, 0)),
            subs: vec![],
        })
        .collect();
    let id = content_id(w.hash, home, ty, &es);
    let mut d = vec![atom(id, home, ty, None)];
    for e in &es {
        d.push(link(
            key_link_id(w.hash, id, e),
            home,
            e.ty,
            id,
            e.object.clone(),
            None,
        ));
    }
    (id, d)
}

/// One action: good (likely accepted) or a fault aimed at one rule.
fn action(w: &mut World, c: &mut Choices, fault: bool) -> Delta {
    let s = w.live();
    let client = w.client();
    let atom_types: Vec<Id> = client
        .iter()
        .filter(|e| e.is_atom() && e.ty == p::TYPE && s.marks(e.id).is_empty())
        .map(|e| e.id)
        .collect();
    let content_types: Vec<Id> = client
        .iter()
        .filter(|e| e.is_atom() && e.ty == p::TYPE && !s.marks(e.id).is_empty())
        .map(|e| e.id)
        .collect();
    let attrs: Vec<Id> = client
        .iter()
        .filter(|e| e.ty == p::ATTRIBUTE)
        .map(|e| e.id)
        .collect();
    let mut contexts: Vec<Id> = client
        .iter()
        .filter(|e| s.is_context(e.id))
        .map(|e| e.id)
        .collect();
    contexts.push(p::ROOT);
    let data: Vec<Element> = client
        .iter()
        .filter(|e| e.is_atom() && atom_types.contains(&e.ty))
        .cloned()
        .collect();
    let contents: Vec<Element> = client
        .iter()
        .filter(|e| e.is_atom() && content_types.contains(&e.ty))
        .cloned()
        .collect();
    let links: Vec<Element> = client.iter().filter(|e| e.is_link()).cloned().collect();
    let sub_ofs: Vec<Element> = links
        .iter()
        .filter(|e| e.ty == p::SUB_OF)
        .cloned()
        .collect();
    let key_links: Vec<Element> = links.iter().filter(|e| s.is_key_link(e)).cloned().collect();
    let t = w.clock;
    if !fault {
        match c.next(14) {
            0 => vec![atom(w.fresh(), p::ROOT, p::TYPE, None)],
            1 => vec![atom(w.fresh(), p::ROOT, p::ATTRIBUTE, None)],
            2 => {
                let home = c.pick(&contexts).unwrap();
                vec![atom(w.fresh(), home, p::CONTEXT, None)]
            }
            3 | 4 => match c.pick(&atom_types) {
                Some(ty) => {
                    let home = c.pick(&contexts).unwrap();
                    let valid = if c.chance(20) {
                        Some(Interval::from(t + 1_000_000))
                    } else {
                        None
                    };
                    vec![atom(w.fresh(), home, ty, valid)]
                }
                None => vec![atom(w.fresh(), p::ROOT, p::TYPE, None)],
            },
            5 | 6 => match (c.pick(&data), c.pick(&attrs)) {
                (Some(x), Some(a)) => {
                    vec![link(w.fresh(), x.home, a, x.id, Term::Val(value(c)), None)]
                }
                _ => vec![atom(w.fresh(), p::ROOT, p::ATTRIBUTE, None)],
            },
            7 => match (c.pick(&contexts), c.pick(&data)) {
                (Some(m), Some(x)) => vec![link(
                    w.fresh(),
                    p::ROOT,
                    p::MEMBERSHIP,
                    m,
                    Term::Ref(x.id),
                    None,
                )],
                _ => vec![],
            },
            8 => {
                if atom_types.len() >= 2 {
                    let a = c.pick(&atom_types).unwrap();
                    let b = c.pick(&atom_types).unwrap();
                    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                    if lo != hi && !sub_ofs.iter().any(|l| l.link == Some((hi, Term::Ref(lo)))) {
                        return vec![link(w.fresh(), p::ROOT, p::SUB_OF, hi, Term::Ref(lo), None)];
                    }
                }
                vec![atom(w.fresh(), p::ROOT, p::TYPE, None)]
            }
            9 => match c.pick(&client) {
                Some(x) => vec![Op::Retract(x.id)],
                None => vec![],
            },
            10 | 11 => match c.pick(&content_types) {
                Some(ty) => {
                    let marks = s.marks(ty).to_vec();
                    let home = c.pick(&contexts).unwrap();
                    content(w, home, ty, &marks, c.next(20) as i128).1
                }
                None => {
                    let (m, a) = (w.fresh(), w.fresh());
                    vec![
                        atom(m, p::ROOT, p::TYPE, None),
                        atom(a, p::ROOT, p::ATTRIBUTE, None),
                        link(w.fresh(), p::ROOT, p::KEY, m, Term::Ref(a), None),
                    ]
                }
            },
            12 => match c.pick(&w.retracted()) {
                Some(old) if !content_types.contains(&old.ty) || old.is_atom() => {
                    vec![Op::Assert(NewElement {
                        id: old.id,
                        home: old.home,
                        ty: old.ty,
                        link: old.link.clone(),
                        valid: if old.id.is_hashed() {
                            None
                        } else {
                            Some(Interval::from(t))
                        },
                    })]
                }
                _ => vec![],
            },
            _ => match c.pick(&data) {
                // valid-time correction
                Some(x) => vec![
                    Op::Retract(x.id),
                    atom(x.id, x.home, x.ty, Some(Interval::from(x.valid.start - 10))),
                ],
                None => vec![],
            },
        }
    } else {
        // rare rules get extra weight: 20–27 map to id-collision, member-type, context-type, sub-cycle
        let k = match c.next(32) {
            20..=22 => 17,
            23 | 24 => 10,
            25 => 11,
            26 | 27 => 7,
            28 | 29 => 19,
            30 | 31 => 18,
            k => k,
        };
        match k {
            0 => vec![Op::Retract(w.fresh())],
            1 => match c.pick(&data) {
                Some(x) => vec![link(
                    w.fresh(),
                    x.home,
                    attrs.first().copied().unwrap_or(p::SUB_OF),
                    x.id,
                    Term::Val(Value::Dec(Dec {
                        mantissa: 1,
                        scale: 29,
                    })),
                    None,
                )],
                None => vec![atom(
                    w.fresh(),
                    p::ROOT,
                    p::TYPE,
                    Some(Interval::new(5, Some(5))),
                )],
            },
            2 => vec![link(
                w.fresh(),
                p::ROOT,
                attrs.first().copied().unwrap_or(p::SUB_OF),
                w.fresh(),
                Term::Val(Value::Int(1)),
                None,
            )],
            3 => match c.pick(&atom_types) {
                Some(ty) => vec![atom(Id(w.fresh().0 | Id::KIND_BIT), p::ROOT, ty, None)],
                None => vec![atom(Id(w.fresh().0 | Id::KIND_BIT), p::ROOT, p::TYPE, None)],
            },
            4 => match (c.pick(&atom_types), c.pick(&attrs)) {
                (Some(ty), Some(a)) => vec![link(
                    w.fresh(),
                    p::ROOT,
                    a,
                    ty,
                    Term::Val(Value::str("x")),
                    None,
                )],
                _ => vec![],
            },
            5 => vec![if c.chance(50) {
                Op::Retract(p::CONTEXT)
            } else {
                atom(Id(500), p::ROOT, p::TYPE, None)
            }],
            6 => match c.pick(&atom_types) {
                Some(ty) => vec![link(
                    w.fresh(),
                    p::ROOT,
                    p::KEY,
                    ty,
                    Term::Val(Value::str("amount")),
                    None,
                )],
                None => vec![link(
                    w.fresh(),
                    p::ROOT,
                    p::SUB_OF,
                    p::NODE,
                    Term::Ref(p::EDGE),
                    None,
                )],
            },
            7 => match c.pick(&sub_ofs) {
                Some(l) => {
                    let (a, b) = (l.subject().unwrap(), l.object_ref().unwrap());
                    vec![link(w.fresh(), p::ROOT, p::SUB_OF, b, Term::Ref(a), None)]
                }
                None => vec![],
            },
            8 => match (c.pick(&data), c.pick(&atom_types)) {
                (Some(x), Some(ty)) => vec![atom(w.fresh(), x.id, ty, None)],
                _ => vec![],
            },
            9 => {
                let homes: Vec<Id> = contexts
                    .iter()
                    .copied()
                    .filter(|m| *m != p::ROOT && client.iter().any(|e| e.home == *m && e.id != *m))
                    .collect();
                match c.pick(&homes) {
                    Some(m) => vec![Op::Retract(m)],
                    None => vec![],
                }
            }
            10 => {
                let used: Vec<Id> = attrs
                    .iter()
                    .copied()
                    .filter(|a| links.iter().any(|l| l.ty == *a))
                    .collect();
                match c.pick(&used) {
                    Some(a) => vec![link(
                        w.fresh(),
                        p::ROOT,
                        p::SUB_OF,
                        a,
                        Term::Ref(p::MEMBERSHIP),
                        None,
                    )],
                    None => vec![],
                }
            }
            11 => {
                // a context type in use: create it, or retract its sub_of link
                let ct_links: Vec<Element> = sub_ofs
                    .iter()
                    .filter(|l| l.object_ref() == Some(p::CONTEXT))
                    .cloned()
                    .collect();
                match c.pick(&ct_links) {
                    Some(l) => vec![Op::Retract(l.id)],
                    None => {
                        let (ct, x, y) = (w.fresh(), w.fresh(), w.fresh());
                        let ty = atom_types.first().copied().unwrap_or(p::TYPE);
                        vec![
                            atom(ct, p::ROOT, p::TYPE, None),
                            link(
                                w.fresh(),
                                p::ROOT,
                                p::SUB_OF,
                                ct,
                                Term::Ref(p::CONTEXT),
                                None,
                            ),
                            atom(x, p::ROOT, ct, None),
                            atom(y, x, if ty == p::TYPE { ct } else { ty }, None),
                        ]
                    }
                }
            }
            12 => match (c.pick(&data), c.pick(&attrs)) {
                (Some(x), Some(a)) => vec![link(
                    w.fresh(),
                    x.home,
                    a,
                    x.id,
                    Term::Val(Value::Int(2)),
                    Some(Interval::from(x.valid.start.saturating_sub(1_000))),
                )],
                _ => vec![],
            },
            13 => {
                let used: Vec<Id> = atom_types
                    .iter()
                    .copied()
                    .filter(|ty| client.iter().any(|e| e.ty == *ty))
                    .collect();
                match c.pick(&used) {
                    Some(ty) => vec![Op::Retract(ty)],
                    None => vec![],
                }
            }
            14 => match (c.pick(&content_types), c.pick(&attrs)) {
                (Some(ty), Some(a)) if !s.marks(ty).contains(&a) => {
                    vec![link(w.fresh(), p::ROOT, p::KEY, ty, Term::Ref(a), None)]
                }
                _ => vec![],
            },
            15 => match c.pick(&content_types) {
                Some(ty) => {
                    let marks = s.marks(ty).to_vec();
                    let (_, mut d) = content(w, p::ROOT, ty, &marks, 1000 + c.next(50) as i128);
                    if c.chance(50) {
                        d.truncate(1); // a missing key link
                    } else if let Op::Assert(n) = &mut d[0] {
                        n.id = Id(w.next | Id::KIND_BIT); // a wrong id
                    }
                    d
                }
                None => vec![],
            },
            16 => match c.pick(&key_links) {
                Some(k) => vec![Op::Retract(k.id)],
                None => vec![],
            },
            17 => {
                // id-collision under the weak hash: other content with the id of a live content atom
                let mut out = vec![];
                if let Some(x) = c.pick(&contents) {
                    let marks = s.marks(x.ty).to_vec();
                    let theirs: Vec<Id> = client
                        .iter()
                        .filter(|l| l.subject() == Some(x.id))
                        .map(|l| l.id)
                        .collect();
                    for amt in 0..3000 {
                        let (id, d) = content(w, x.home, x.ty, &marks, amt);
                        let new_kl = d
                            .iter()
                            .skip(1)
                            .any(|o| matches!(o, Op::Assert(n) if !theirs.contains(&n.id)));
                        if id == x.id && new_kl {
                            out = d;
                            break;
                        }
                    }
                }
                out
            }
            18 => match c.pick(&data) {
                Some(x) => vec![atom(x.id, x.home, x.ty, None)],
                None => vec![],
            },
            _ => {
                let rs: Vec<Element> = w
                    .retracted()
                    .into_iter()
                    .filter(|e| e.is_atom() && !e.id.is_hashed())
                    .collect();
                match (c.pick(&rs), c.pick(&atom_types)) {
                    (Some(old), Some(ty)) if ty != old.ty => vec![atom(old.id, old.home, ty, None)],
                    _ => vec![],
                }
            }
        }
    }
}

struct Case {
    request: Request,
    accepted: usize,
    commits: usize,
}

fn generate(ch: &[u32]) -> Result<Case, String> {
    let mut c = Choices { ch, i: 0 };
    let hash_name = if c.chance(30) { "weak8" } else { "blake3" };
    let mut w = World {
        g: metastrudel_core::vocab::base(),
        hash: vectors::hash_named(hash_name).unwrap(),
        next: 1_000_000,
        clock: 0,
    };
    let n_commits = 1 + c.next(10);
    let mut commits = Vec::new();
    let mut accepted = 0;
    for _ in 0..n_commits {
        w.clock = if c.chance(10) {
            w.clock - 5
        } else {
            w.clock + 100
        };
        let mut d = Vec::new();
        let fault = c.chance(25);
        for k in 0..1 + c.next(2) {
            d.extend(action(&mut w, &mut c, fault && k == 0));
        }
        d.truncate(20);
        if live_set(&w.g).len() > 230 {
            d.clear();
        }
        if let Ok((g, _)) = kernel::commit_graph(w.hash, &w.g, &d, w.clock) {
            kernel::wf_check(w.hash, &g)
                .map_err(|e| format!("Rust state not well-formed after {d:?}: {e}"))?;
            w.g = g;
            accepted += 1;
        }
        commits.push((d, w.clock));
    }
    // all 64 combinations of the six scan constraints, as of the last commit
    let s = w.live();
    let client = w.client();
    let ty = client
        .iter()
        .find(|e| e.ty == p::TYPE)
        .map(|e| e.id)
        .unwrap_or(p::TYPE);
    let x = client
        .iter()
        .find(|e| e.is_atom() && e.ty != p::TYPE)
        .map(|e| e.id)
        .unwrap_or(p::ROOT);
    let m = client
        .iter()
        .find(|e| s.is_context(e.id))
        .map(|e| e.id)
        .unwrap_or(p::ROOT);
    let scans = (0u32..64)
        .map(|mask| ScanSpec {
            name: format!("p{mask}"),
            as_of: AsOfSpec {
                tx: None,
                valid: None,
            },
            pattern: ScanPattern {
                shape: (mask & 1 != 0).then_some(Shape::Atom),
                home: (mask & 2 != 0).then_some(p::ROOT),
                ty: (mask & 4 != 0).then_some(TyFilter::WithSubtypes(ty)),
                subject: (mask & 8 != 0).then_some(x),
                object: (mask & 16 != 0).then_some(Term::Ref(x)),
                member_of: (mask & 32 != 0).then_some(m),
            },
        })
        .collect();
    Ok(Case {
        request: Request {
            hash: hash_name.into(),
            commits,
            scans,
            lookups: vec![],
            decodes: vec![],
            ..Request::default()
        },
        accepted,
        commits: n_commits,
    })
}

/* ---------- the property ---------- */

#[derive(Default)]
struct Tally {
    commits: usize,
    accepted: usize,
    rules: BTreeMap<String, usize>,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

fn check(ch: &[u32]) -> Result<(), TestCaseError> {
    let case = generate(ch).map_err(TestCaseError::fail)?;
    let req = vectors::request_j(&case.request);
    let lean = vectors::normalise(metastrudel_ref_bridge::ask(&req));
    let hash = vectors::hash_named(&case.request.hash).unwrap();
    let mut h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    let rust = vectors::normalise(vectors::run_request(&mut h, &case.request));
    compare(&req, &lean, &rust).map_err(TestCaseError::fail)?;
    let mut t = TALLY.lock().unwrap();
    let t = t.get_or_insert_with(Tally::default);
    t.commits += case.commits;
    t.accepted += case.accepted;
    for c in lean["commits"].as_array().unwrap() {
        for v in c["result"]["err"].as_array().into_iter().flatten() {
            *t.rules
                .entry(v["rule"].as_str().unwrap().to_string())
                .or_default() += 1;
        }
    }
    Ok(())
}

/// Compare the two replies; on a divergence, the message carries the case in vector format.
fn compare(
    req: &serde_json::Value,
    lean: &serde_json::Value,
    rust: &serde_json::Value,
) -> Result<(), String> {
    if lean == rust {
        return Ok(());
    }
    let vector = serde_json::json!({ "format": 1, "capability": "regressions", "requirement": "generated",
        "scenario": "divergence", "request": req, "expected": lean });
    Err(format!(
        "Rust and metastrudel-ref diverge.\nVECTOR: {}",
        vector
    ))
}

// @tg: verifies:: [[openspec:store#Generated differential testing#Divergence is captured]] {level: differential}
#[test]
fn divergence_is_captured() {
    let ch: Vec<u32> = (0..256u32).map(|i| i.wrapping_mul(2_654_435_761)).collect();
    let case = generate(&ch).unwrap();
    let req = vectors::request_j(&case.request);
    let lean = vectors::normalise(metastrudel_ref_bridge::ask(&req));
    let mut tampered = lean.clone();
    tampered["commits"][0]["result"] =
        serde_json::json!({ "ok": { "tx": "-1", "asserted": [], "retracted": [], "noops": [] } });
    let msg = compare(&req, &lean, &tampered).unwrap_err();
    let json = msg.split_once("VECTOR: ").unwrap().1;
    let v: serde_json::Value = serde_json::from_str(json).unwrap();
    // the printed vector replays the case, and its expected outcome is the reference's
    let request = vectors::parse_request(&v["request"]).unwrap();
    let hash = vectors::hash_named(&request.hash).unwrap();
    let mut h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    assert_eq!(
        vectors::normalise(vectors::run_request(&mut h, &request)),
        v["expected"]
    );
    assert_ne!(v["expected"], tampered);
}

// @tg: verifies:: [[openspec:store#Generated differential testing]] {level: differential}
// @tg: verifies:: [[openspec:kernel#Well-formed graphs#Reachable graphs stay well-formed]] {level: differential}
// @tg: verifies:: [[openspec:kernel#Commits preserve the past#Past as-of read is stable]] {level: differential}
#[test]
fn rust_store_agrees_with_metastrudel_ref() {
    let cases: u32 = std::env::var("DIFF_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1000);
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    // Deterministic by default so CI is reproducible; DIFF_RANDOM=1 explores new seeds.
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
    let result = runner.run(&prop::collection::vec(any::<u32>(), 64..512), |ch| {
        check(&ch)
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    let t = TALLY.lock().unwrap().take().unwrap_or_default();
    let share = t.accepted as f64 / t.commits.max(1) as f64;
    eprintln!(
        "differential: {cases} cases, {} commits, {:.1}% accepted",
        t.commits,
        100.0 * share
    );
    for r in RuleId::ALL {
        eprintln!(
            "  {:<14} {}",
            r.name(),
            t.rules.get(r.name()).copied().unwrap_or(0)
        );
    }
    assert!(share >= 0.30, "fewer than 30% of commits accepted");
    let missing: Vec<&str> = RuleId::ALL
        .iter()
        .map(|r| r.name())
        .filter(|n| !t.rules.contains_key(*n))
        .collect();
    assert!(missing.is_empty(), "rule ids never hit: {missing:?}");
}

/// Replay a saved choice vector (`DIFF_REPLAY=<file with [u32, ...]>`) and print its commits.
#[test]
#[ignore]
fn replay_choices() {
    let text = std::fs::read_to_string(std::env::var("DIFF_REPLAY").unwrap()).unwrap();
    let ch: Vec<u32> = serde_json::from_str(&text.replace(",]", "]")).unwrap();
    let mut c = Choices { ch: &ch, i: 0 };
    let hash_name = if c.chance(30) { "weak8" } else { "blake3" };
    let mut w = World {
        g: metastrudel_core::vocab::base(),
        hash: vectors::hash_named(hash_name).unwrap(),
        next: 1_000_000,
        clock: 0,
    };
    let n_commits = 1 + c.next(10);
    for _ in 0..n_commits {
        w.clock = if c.chance(10) {
            w.clock - 5
        } else {
            w.clock + 100
        };
        let mut d = Vec::new();
        let fault = c.chance(25);
        for k in 0..1 + c.next(2) {
            d.extend(action(&mut w, &mut c, fault && k == 0));
        }
        d.truncate(20);
        let r = kernel::commit_graph(w.hash, &w.g, &d, w.clock);
        eprintln!(
            "commit at {}: {:?}\n  -> {:?}",
            w.clock,
            d,
            r.as_ref().map(|x| &x.1).map_err(|v| v
                .iter()
                .map(|v| v.rule.name().to_string())
                .collect::<Vec<_>>())
        );
        if let Ok((g, _)) = r {
            if let Err(e) = kernel::wf_check(w.hash, &g) {
                eprintln!("  WF BROKEN: {e}");
            }
            w.g = g;
        }
    }
}
