//! The generated differential of certified checking against `metastrudel-ref` (add-certified-checking
//! 8.1, 8.1a; design D9). A case seeds a store from the graph of a vector of the corpus, then runs a
//! generated sequence of steps: client commits (member changes, mode edits, new `external` Links,
//! clause and Schema edits, Links aimed at Verdicts, Ledger-homed asserts), Ledger commits, drains,
//! compactions, and listings of the obligations, the pending set, the Verdicts, the judgments with
//! their steps used, and the Frames. The Rust checkers and the Lean reference answer every step;
//! every reply must be equal, with the slice size 1, 64 and a large prime, and with 1 and 4 workers.
//! On a divergence the whole sequence is printed in vector format.
//!
//! The default run is light: 100 cases on one configuration (a few minutes). `CHK_FULL=1` runs the 1,000
//! cases on all three configurations and asserts that every checking rule id is hit (about half an
//! hour: each case also runs the reference, and a looping predicate spends its whole step budget on
//! every judgment). `CHK_CASES=n` and `CHK_CONFIGS=1` or `3` override either part; `CHK_RANDOM=1`
//! explores new seeds.

mod common;
use common::{normalised, Config, Runner};
use metastrudel_codec::LeanCodec;
use metastrudel_core::check::Obligation;
use metastrudel_core::kernel::{Op, Present};
use metastrudel_core::vocab::{CHK_LEDGER, CHK_MODE, CHK_NOTE, CHK_VERDICT};
use metastrudel_core::{prelude as p, Id, NewElement, Term, Value};
use metastrudel_ref_bridge::gen::Choices;
use metastrudel_store_conformance::vectors::{id_j, parse_element, parse_id, request_j, Request};
use metastrudel_tx::obligations::live_obligations;
use proptest::prelude::*;
use proptest::test_runner::{Config as PConfig, RngAlgorithm, TestRng, TestRunner};
use serde_json::{json, Value as J};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

/// The seeds: the base `request` of every vector that has one, with the commit of a `commit-tx`
/// vector (its `then`) when it has one. The base is committed through the kernel only; the `then`
/// commit is a step, so a looping or failing predicate meets the checkers as a client would.
fn seeds() -> &'static Vec<(J, Option<J>)> {
    static S: OnceLock<Vec<(J, Option<J>)>> = OnceLock::new();
    S.get_or_init(|| {
        let dir =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/certified-checking");
        let mut out: Vec<(J, Option<J>)> = Vec::new();
        let mut stack = vec![dir];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(d).unwrap().flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x == "json") {
                    let j: J = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
                    let kind = j["request"]["kind"].as_str().unwrap_or("");
                    if matches!(kind, "history" | "commit-tx" | "obligations" | "judge")
                        && j["request"]["request"].is_object()
                    {
                        let b = j["request"]["request"].clone();
                        let then = (kind == "commit-tx").then(|| j["request"]["then"].clone());
                        if !out.contains(&(b.clone(), then.clone())) {
                            out.push((b, then));
                        }
                    }
                }
            }
        }
        out.sort_by_key(|(b, t)| (b.to_string(), t.as_ref().map(|t| t.to_string())));
        out
    })
}

fn commit_request(delta: Vec<Op>, clock: i64) -> J {
    request_j(&Request {
        format: 1,
        commits: vec![(delta, clock)],
        ..Request::default()
    })
}

fn assert_el(id: u128, home: Id, ty: Id, link: Option<(Id, Term)>) -> Op {
    Op::Assert(NewElement {
        id: Id(id),
        home,
        ty,
        link,
        valid: None,
    })
}

const MODES: [&str; 10] = [
    "commit 100",
    "commit 1000",
    "commit 1000000",
    "commit 10000000",
    "offline 1000",
    "offline 100000",
    "offline 1000000",
    "commit 0",
    "bogus",
    "commit 10000001",
];

struct Gen<'a> {
    c: Choices<'a>,
    next: u128,
}

impl Gen<'_> {
    fn fresh(&mut self) -> u128 {
        self.next += 1;
        self.next
    }

    fn pick<T: Clone>(&mut self, xs: &[T]) -> Option<T> {
        self.c.pick(xs)
    }

    fn commit_step(&mut self, delta: Vec<Op>, last: i64) -> J {
        let reasoner = !self.c.chance(12);
        json!({ "commit": commit_request(delta, last + 10), "reasoner": reasoner })
    }

    /// Membership Links of a Context whose Member is a live, non-Ledger Element.
    fn member_links(live: &Present) -> Vec<metastrudel_core::Element> {
        live.elems
            .iter()
            .filter(|e| e.ty == p::MEMBERSHIP && matches!(&e.link, Some((_, Term::Ref(x))) if live.find(*x).is_some_and(|t| t.home != CHK_LEDGER)))
            .cloned()
            .collect()
    }

    fn externals(live: &Present) -> Vec<metastrudel_core::Element> {
        live.elems
            .iter()
            .filter(|e| e.ty == p::EXTERNAL && e.is_link())
            .cloned()
            .collect()
    }

    /// One generated step, or `None` when the move does not apply to the graph.
    fn step(&mut self, live: &Present, last: i64) -> Option<J> {
        match self.c.next(22) {
            0..=5 => {
                // a new Member shaped like an existing one
                let m = self.pick(&Self::member_links(live))?;
                let Some((ctx, Term::Ref(x))) = m.link.clone() else {
                    return None;
                };
                let t = live.find(x)?.clone();
                let (a, l) = (self.fresh(), self.fresh());
                Some(self.commit_step(
                    vec![
                        assert_el(a, t.home, t.ty, None),
                        assert_el(l, m.home, m.ty, Some((ctx, Term::Ref(Id(a))))),
                    ],
                    last,
                ))
            }
            6 => {
                let m = self.pick(&Self::member_links(live))?;
                let mut d = vec![Op::Retract(m.id)];
                if self.c.chance(50) {
                    if let Some(x) = m.object_ref() {
                        d.push(Op::Retract(x));
                    }
                }
                Some(self.commit_step(d, last))
            }
            7..=9 => {
                // edit the mode of an `external` Link: replace it, drop it, or add a second one
                let l = self.pick(&Self::externals(live))?;
                let mut d = Vec::new();
                let existing: Vec<Id> = live
                    .elems
                    .iter()
                    .filter(|e| e.ty == CHK_MODE && e.subject() == Some(l.id))
                    .map(|e| e.id)
                    .collect();
                if !self.c.chance(25) {
                    d.extend(existing.iter().map(|i| Op::Retract(*i)));
                }
                if !self.c.chance(15) {
                    let text = MODES[self.c.next(MODES.len())];
                    let id = self.fresh();
                    d.push(assert_el(
                        id,
                        l.home,
                        CHK_MODE,
                        Some((l.id, Term::Val(Value::str(text)))),
                    ));
                }
                Some(self.commit_step(d, last))
            }
            10 => {
                // a new `external` Link from a refined type to a predicate (or to a non-predicate)
                let ex = Self::externals(live);
                let l = self.pick(&ex)?;
                let mut preds: Vec<Id> = ex.iter().filter_map(|e| e.object_ref()).collect();
                let atoms: Vec<Id> = live
                    .elems
                    .iter()
                    .filter(|e| e.is_atom() && e.id.0 >= 65_536 && e.home != CHK_LEDGER)
                    .map(|e| e.id)
                    .collect();
                if self.c.chance(30) {
                    preds.extend(self.pick(&atoms));
                }
                let pred = self.pick(&preds)?;
                let (e, m) = (self.fresh(), self.fresh());
                let text = MODES[self.c.next(MODES.len())];
                Some(self.commit_step(
                    vec![
                        assert_el(
                            e,
                            l.home,
                            p::EXTERNAL,
                            Some((l.subject()?, Term::Ref(pred))),
                        ),
                        assert_el(
                            m,
                            l.home,
                            CHK_MODE,
                            Some((Id(e), Term::Val(Value::str(text)))),
                        ),
                    ],
                    last,
                ))
            }
            11 | 12 => {
                // a clause change: retract an Element homed with a checking predicate, among the `q:` ones
                let ex = Self::externals(live);
                let pred = self.pick(&ex)?.object_ref()?;
                let home = live.find(pred)?.home;
                let cands: Vec<Id> = live
                    .elems
                    .iter()
                    .filter(|e| {
                        e.home == home
                            && e.is_atom()
                            && e.id != pred
                            && e.ty.0 >= 32768
                            && e.ty.0 < 32800
                    })
                    .map(|e| e.id)
                    .collect();
                let x = self.pick(&cands)?;
                Some(self.commit_step(vec![Op::Retract(x)], last))
            }
            13 => {
                // a Schema edit: drop a refinement or predicate Link, or add a bound
                let cands: Vec<Id> = live
                    .elems
                    .iter()
                    .filter(|e| {
                        e.is_link()
                            && [
                                p::REFINES,
                                p::MIN_VALUE,
                                p::MAX_VALUE,
                                p::SUB_OF,
                                p::EXTERNAL,
                            ]
                            .contains(&e.ty)
                            && e.id.0 >= 65_536
                    })
                    .map(|e| e.id)
                    .collect();
                if self.c.chance(60) {
                    let x = self.pick(&cands)?;
                    Some(self.commit_step(vec![Op::Retract(x)], last))
                } else {
                    let l = self.pick(&Self::externals(live))?;
                    let id = self.fresh();
                    let v = self.c.next(200) as i64;
                    Some(self.commit_step(
                        vec![assert_el(
                            id,
                            l.home,
                            p::MIN_VALUE,
                            Some((l.subject()?, Term::Val(Value::Int(v)))),
                        )],
                        last,
                    ))
                }
            }
            14 => {
                // a client Link aimed at a Verdict
                if !self.c.chance(50) {
                    return None;
                }
                let vs: Vec<Id> = live
                    .elems
                    .iter()
                    .filter(|e| e.ty == CHK_VERDICT)
                    .map(|e| e.id)
                    .collect();
                let v = self.pick(&vs)?;
                let m = self.pick(&Self::member_links(live))?;
                let id = self.fresh();
                Some(self.commit_step(
                    vec![assert_el(
                        id,
                        p::ROOT,
                        p::MEMBERSHIP,
                        Some((m.subject()?, Term::Ref(v))),
                    )],
                    last,
                ))
            }
            15 => {
                // a client assert homed in the Ledger
                if !self.c.chance(40) {
                    return None;
                }
                let id = self.fresh();
                Some(self.commit_step(vec![assert_el(id, CHK_LEDGER, CHK_VERDICT, None)], last))
            }
            16 => {
                // a Ledger commit that writes outside the Ledger, or retracts a Verdict
                if !self.c.chance(40) {
                    return None;
                }
                let vs: Vec<Id> = live
                    .elems
                    .iter()
                    .filter(|e| e.ty == CHK_VERDICT)
                    .map(|e| e.id)
                    .collect();
                let ctxs: Vec<Id> = live
                    .elems
                    .iter()
                    .filter(|e| e.ty == p::CONTEXT && e.is_atom() && e.id != CHK_LEDGER)
                    .map(|e| e.id)
                    .collect();
                // homed in the Ledger, but not a Verdict: a Type, or a Verdict's Link on, or a
                // Membership in, a client Context
                let d = if self.c.chance(50) && !ctxs.is_empty() {
                    let m = self.pick(&ctxs)?;
                    let (ty, link) = match self.c.next(3) {
                        0 => (p::TYPE, None),
                        1 => (CHK_NOTE, Some((m, Term::Val(Value::Int(1))))),
                        _ => (p::MEMBERSHIP, Some((m, Term::Ref(m)))),
                    };
                    vec![assert_el(self.fresh(), CHK_LEDGER, ty, link)]
                } else if self.c.chance(50) || vs.is_empty() {
                    vec![assert_el(self.fresh(), p::ROOT, p::TYPE, None)]
                } else {
                    vec![Op::Retract(self.pick(&vs)?)]
                };
                Some(json!({ "ledger": commit_request(d, last + 10) }))
            }
            17..=18 => Some(json!({ "drain": last + 10 })),
            19 => {
                let h = if self.c.chance(10) {
                    last + 5
                } else {
                    1 + self.c.next(last.max(1) as usize) as i64
                };
                Some(json!({ "compact": h }))
            }
            _ => Some(match self.c.next(5) {
                0 => json!({ "obligations": true }),
                1 => json!({ "pending": true }),
                2 => json!({ "verdicts": true }),
                3 => json!({ "judge": true }),
                _ => json!({ "frames": true }),
            }),
        }
    }
}

#[derive(Default)]
struct Tally {
    cases: usize,
    steps: usize,
    commits: usize,
    accepted: usize,
    rules: BTreeMap<String, usize>,
    frames: usize,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

fn tally(steps: &[J], replies: &[J]) {
    let mut g = TALLY.lock().unwrap();
    let t = g.get_or_insert_with(Tally::default);
    t.cases += 1;
    t.steps += steps.len();
    for (s, r) in steps.iter().zip(replies) {
        if s.get("commit").is_some() || s.get("ledger").is_some() {
            t.commits += 1;
            if r["ok"] == json!(true) {
                t.accepted += 1;
            }
            for v in r["violations"].as_array().into_iter().flatten() {
                *t.rules
                    .entry(v["rule"].as_str().unwrap().to_string())
                    .or_default() += 1;
            }
        }
        if let Some(fs) = r.get("frames").and_then(|f| f.as_array()) {
            t.frames += fs.len();
        }
    }
}

/// The full run: 1,000 cases, three configurations, every rule id asserted.
fn full() -> bool {
    std::env::var_os("CHK_FULL").is_some()
}

fn configs() -> Vec<Config> {
    let all = vec![
        Config {
            slice: Some(1),
            workers: Some(1),
        },
        Config {
            slice: Some(64),
            workers: Some(4),
        },
        Config {
            slice: Some(99_991),
            workers: Some(1),
        },
    ];
    let n: usize = std::env::var("CHK_CONFIGS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(if full() { 3 } else { 1 });
    all[..n.clamp(1, 3)].to_vec()
}

/// Generate a case's steps by running them on the first configuration.
fn generate(codec: LeanCodec, ch: &[u32]) -> (J, Vec<J>, Vec<J>) {
    let seeds = seeds();
    let mut c = Choices { ch, i: 0 };
    let (seed, then) = seeds[c.next(seeds.len())].clone();
    let with_then = c.chance(60);
    let cfgs = configs();
    let r = Runner::new(codec, &seed, cfgs[0]);
    let mut g = Gen { c, next: 900_000 };
    let mut steps = Vec::new();
    let mut replies = Vec::new();
    if let (true, Some(t)) = (with_then, then) {
        let s = json!({ "commit": t, "reasoner": true });
        replies.push(r.exec(&s));
        steps.push(s);
    }
    let n = 3 + g.c.next(7);
    for _ in 0..n {
        let (live, last) = r.live();
        let Some(s) = g.step(&live, last) else {
            continue;
        };
        let t0 = std::time::Instant::now();
        replies.push(r.exec(&s));
        if std::env::var_os("CHK_TRACE").is_some() {
            eprintln!(
                "  {:>8.0} ms {}",
                t0.elapsed().as_secs_f64() * 1e3,
                s.to_string().chars().take(40).collect::<String>()
            );
        }
        steps.push(s);
    }
    // every case ends with a drain and the full listings
    for s in [
        json!({ "drain": r.live().1 + 10 }),
        json!({ "judge": true }),
        json!({ "frames": true }),
        json!({ "verdicts": true }),
        json!({ "pending": true }),
        json!({ "obligations": true }),
    ] {
        let t0 = std::time::Instant::now();
        replies.push(r.exec(&s));
        if std::env::var_os("CHK_TRACE").is_some() {
            eprintln!(
                "  {:>8.0} ms {}",
                t0.elapsed().as_secs_f64() * 1e3,
                s.to_string().chars().take(40).collect::<String>()
            );
        }
        steps.push(s);
    }
    (seed, steps, replies)
}

/// 8.1a: a full scan of the Rust `FrameView`, in the All scope and in the Context of its obligation,
/// lists exactly the elements of the reference's `frame` (all, and its Members of the Context by the
/// kernel's `member`); the digest and the elements themselves were compared with the reply.
fn scans_agree(steps: &[J], rust: &[J], lean: &[J]) -> Result<(), String> {
    for (i, s) in steps.iter().enumerate() {
        if s.get("frames").is_none() {
            continue;
        }
        for rf in rust[i]["frames"].as_array().unwrap() {
            let lf = lean[i]["frames"]
                .as_array()
                .unwrap()
                .iter()
                .find(|l| l["obligation"] == rf["obligation"])
                .ok_or_else(|| format!("step {i}: no reference Frame for {}", rf["obligation"]))?;
            let els: Vec<metastrudel_core::Element> = lf["elements"]
                .as_array()
                .unwrap()
                .iter()
                .map(|e| parse_element(e).unwrap())
                .collect();
            let present = Present::new(els);
            let ctx = parse_id(&rf["obligation"]["ctx"]).unwrap();
            let all: Vec<J> = present.elems.iter().map(|e| id_j(e.id)).collect();
            let inctx: Vec<J> = present
                .elems
                .iter()
                .filter(|e| metastrudel_core::kernel::member(&present, ctx, e.id))
                .map(|e| id_j(e.id))
                .collect();
            if rf["rustScans"]["all"] != json!(all) || rf["rustScans"]["ctx"] != json!(inctx) {
                return Err(format!(
                    "step {i}: a scan of the Frame of {} differs from the reference's",
                    rf["obligation"]
                ));
            }
        }
    }
    Ok(())
}

fn vector(seed: &J, steps: &[J]) -> String {
    serde_json::to_string(&json!({
        "format": 3, "capability": "certified-checking", "requirement": "Lean reference for certified checking",
        "scenario": "Generated sequence", "request": { "kind": "history", "request": seed, "steps": steps }
    }))
    .unwrap()
}

fn check(codec: LeanCodec, ch: &[u32]) -> Result<(), TestCaseError> {
    let (seed, steps, first) = generate(codec, ch);
    let lean =
        metastrudel_ref_bridge::ask(&json!({ "kind": "history", "request": seed, "steps": steps }));
    let Some(lean_steps) = lean["steps"].as_array() else {
        return Err(TestCaseError::fail(format!(
            "the reference answered {lean}\nVECTOR: {}",
            vector(&seed, &steps)
        )));
    };
    let want: Vec<J> = lean_steps.iter().map(normalised).collect();
    let mut runs = vec![first];
    for cfg in configs().into_iter().skip(1) {
        let r = Runner::new(codec, &seed, cfg);
        runs.push(steps.iter().map(|s| r.exec(s)).collect());
    }
    for (i, run) in runs.iter().enumerate() {
        let got: Vec<J> = run.iter().map(normalised).collect();
        if got != want {
            let at = got
                .iter()
                .zip(&want)
                .position(|(a, b)| a != b)
                .unwrap_or(got.len().min(want.len()));
            return Err(TestCaseError::fail(format!(
                "Rust (configuration {i}) and metastrudel-ref disagree at step {at}: {}\nrust {}\nref  {}\nVECTOR: {}",
                steps.get(at).map(|s| s.to_string()).unwrap_or_default(),
                got.get(at).map(|s| s.to_string()).unwrap_or_default(),
                want.get(at).map(|s| s.to_string()).unwrap_or_default(),
                vector(&seed, &steps)
            )));
        }
    }
    scans_agree(&steps, &runs[0], lean_steps)
        .map_err(|m| TestCaseError::fail(format!("{m}\nVECTOR: {}", vector(&seed, &steps))))?;
    tally(&steps, lean_steps);
    Ok(())
}

// @tg: verifies:: [[openspec:certified-checking#Lean reference for certified checking#Divergence is captured]] {level: differential}
#[test]
fn the_vector_printed_for_a_divergence_replays_the_sequence() {
    let codec = LeanCodec::new().unwrap();
    let ch: Vec<u32> = (0..400u32)
        .map(|i| i.wrapping_mul(2_654_435_761) >> 7)
        .collect();
    let (seed, steps, _) = generate(codec, &ch);
    assert!(!steps.is_empty());
    let printed: J =
        serde_json::from_str(&vector(&seed, &steps)).expect("the printed vector is JSON");
    let req = &printed["request"];
    assert_eq!(req["kind"], "history");
    assert_eq!(req["steps"], json!(steps));
    // the vector replays: the reference answers it as it answers the sequence
    let direct =
        metastrudel_ref_bridge::ask(&json!({ "kind": "history", "request": seed, "steps": steps }));
    let replay = metastrudel_ref_bridge::ask(
        &json!({ "kind": "history", "request": req["request"], "steps": req["steps"] }),
    );
    assert_eq!(direct, replay);
    assert_eq!(
        direct["steps"].as_array().map(|a| a.len()),
        Some(steps.len())
    );
}

// @tg: verifies:: [[openspec:certified-checking#Lean reference for certified checking]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Judging view]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Verdict currency]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Checker composition]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Commit-mode guarantee is a store invariant]] {level: differential}
#[test]
fn generated_certified_checking_sequences_agree_with_metastrudel_ref() {
    let cases: u32 = std::env::var("CHK_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(if full() { 1000 } else { 100 });
    let config = PConfig {
        cases,
        failure_persistence: None,
        ..PConfig::default()
    };
    let mut runner = if std::env::var_os("CHK_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha))
    };
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let result = runner.run(&prop::collection::vec(any::<u32>(), 40..200), |ch| {
        check(codec, &ch)
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    let t = TALLY.lock().unwrap().take().unwrap_or_default();
    let share = t.accepted as f64 / t.commits.max(1) as f64;
    eprintln!(
        "certified-checking differential: {cases} cases, {} steps, {} commits, {:.1}% accepted, {} frames compared",
        t.steps, t.commits, 100.0 * share, t.frames
    );
    for (r, n) in &t.rules {
        eprintln!("  {r:<22} {n}");
    }
    // A light run draws about 200 commits, too few for the share to be stable (26.4% at 100 cases);
    // the 1,000-case run (CHK_FULL=1) draws about 2,000 and must reach 30%.
    if full() || cases >= 1000 {
        assert!(share >= 0.30, "fewer than 30% of commits accepted");
    }
    let missing: Vec<&str> = [
        "external-shape",
        "external-predicate",
        "external-fails",
        "external-budget",
        "external-error",
        "external-unavailable",
        "ledger-write",
        "ledger-scope",
    ]
    .into_iter()
    .filter(|n| !t.rules.contains_key(*n))
    .collect();
    if full() || cases >= 1000 {
        assert!(
            missing.is_empty(),
            "checking rule ids never hit: {missing:?}"
        );
    } else if !missing.is_empty() {
        eprintln!("  (rule ids not hit in this light run: {missing:?}; CHK_FULL=1 asserts them)");
    }
    let _ = (live_obligations as fn(&Present) -> Vec<Obligation>,);
}

/* ---------- replay (CC-08): equal Ledgers from different interleavings ---------- */

/// The live Verdicts of a runner after draining to quiescence, with the `judgedAt` removed (Verdict ids
/// are not part of the listing): obligation, outcome, limit, engine, currency, Certificate and note.
fn quiescent_ledger(r: &Runner) -> Vec<String> {
    let mut last = r.live().1;
    for _ in 0..6 {
        last += 10;
        let d = r.exec(&json!({ "drain": last }));
        if std::env::var_os("CHK_TRACE").is_some() {
            eprintln!(
                "  quiescence drain: {}",
                d.to_string().chars().take(300).collect::<String>()
            );
        }
        if d["ok"] == json!(true) && d["delta"].as_array().is_some_and(|a| a.is_empty()) {
            break;
        }
    }
    let mut vs: Vec<String> = r.exec(&json!({ "verdicts": true }))["verdicts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| {
            let mut v = v.clone();
            v.as_object_mut().unwrap().remove("judgedAt");
            v.to_string()
        })
        .collect();
    vs.sort();
    vs
}

/// The seeds whose graph has an offline obligation: the others have no Verdict to compare.
fn offline_seeds(codec: LeanCodec) -> &'static Vec<J> {
    static S: OnceLock<Vec<J>> = OnceLock::new();
    S.get_or_init(|| {
        seeds()
            .iter()
            .map(|(b, _)| b)
            .filter(|b| {
                let r = Runner::new(codec, b, Config::default());
                let (live, _) = r.live();
                live_obligations(&live).iter().any(|o| !o.is_commit())
            })
            .cloned()
            .collect()
    })
}

fn replay_case(codec: LeanCodec, ch: &[u32]) -> Result<(), TestCaseError> {
    let seeds = offline_seeds(codec);
    let mut c = Choices { ch, i: 0 };
    let seed = seeds[c.next(seeds.len())].clone();
    // generate client commits with a drain after each, so the clocks leave room for the drains
    let a = Runner::new(
        codec,
        &seed,
        Config {
            slice: Some(1),
            workers: Some(1),
        },
    );
    let mut g = Gen { c, next: 900_000 };
    let mut commits: Vec<J> = Vec::new();
    for _ in 0..3 + g.c.next(6) {
        let (live, last) = a.live();
        let Some(s) = g.step(&live, last + 100) else {
            continue;
        };
        if s.get("commit").is_none() {
            continue;
        }
        a.exec(&s);
        a.exec(&json!({ "drain": a.live().1 + 10 }));
        commits.push(s);
    }
    let la = quiescent_ledger(&a);
    // B: every commit first, one drain at the end; C: a drain every other commit, other slices and workers
    let b = Runner::new(
        codec,
        &seed,
        Config {
            slice: Some(64),
            workers: Some(4),
        },
    );
    for s in &commits {
        b.exec(s);
    }
    let lb = quiescent_ledger(&b);
    let cr = Runner::new(
        codec,
        &seed,
        Config {
            slice: Some(99_991),
            workers: Some(1),
        },
    );
    for (i, s) in commits.iter().enumerate() {
        cr.exec(s);
        if i % 2 == 0 {
            cr.exec(&json!({ "drain": cr.live().1 + 10 }));
        }
    }
    let lc = quiescent_ledger(&cr);
    if la != lb || la != lc {
        return Err(TestCaseError::fail(format!(
            "replays give different Ledgers\nA {la:?}\nB {lb:?}\nC {lc:?}\nVECTOR: {}",
            vector(&seed, &commits)
        )));
    }
    if !la.is_empty() {
        NONEMPTY.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }
    Ok(())
}

static NONEMPTY: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

// @tg: verifies:: [[openspec:certified-checking#Judgments are replayable#Replay gives equal Ledgers]] {level: differential}
#[test]
fn replays_with_different_interleavings_give_equal_ledgers() {
    let cases: u32 = std::env::var("CHK_REPLAY_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(if full() { 200 } else { 25 });
    let config = PConfig {
        cases,
        failure_persistence: None,
        ..PConfig::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let codec = LeanCodec::new().expect("the Lean pool starts");
    if let Err(e) = runner.run(&prop::collection::vec(any::<u32>(), 40..200), |ch| {
        replay_case(codec, &ch)
    }) {
        panic!("{e}");
    }
    let n = NONEMPTY.load(std::sync::atomic::Ordering::SeqCst);
    eprintln!("replay: {cases} cases, {n} with a non-empty Ledger");
    assert!(
        n * 2 >= cases as usize,
        "most replays compare a non-empty Ledger ({n} of {cases})"
    );
}
