//! Generated typing differential testing (add-typing task 10.2 and 10.4,
//! design D10, `openspec:typing#Typing reference and differential testing`):
//! proptest generates sequences of up to 10 commits of up to 20 ops on top of
//! the scenario fixture, runs each sequence on the in-memory store with the
//! FastChecker (cached, and again uncached) and on `metastrudel-ref serve`,
//! and requires identical replies: every commit outcome and violation set,
//! the affected set of every commit and every `typed` answer.
//!
//! The moves come from two sources: the step deltas of every typing vector
//! (whole, cut down to a subset, or two joined), so that every typing rule id
//! is within reach, and hand-written moves over the fixture vocabulary:
//! Memberships in and out, closing and opening Contexts, rules, cardinalities,
//! a Parameter with bindings and rebinding, extension cycles, `sub_of` links
//! that make and resolve conflicts, and refinements with every predicate form.
//! Retracts pick any id asserted earlier in the sequence. About one commit in
//! eight is made by the no-op Checker, so the FastChecker also runs its full
//! check after another checker's commit.
//!
//! The run fails below 30% accepted commits (the fixture commit not counted)
//! or with any typing rule id unhit.
//!
//! `cargo test -p metastrudel-store-mem --features differential --release --test typing_differential -- --nocapture`
//! (`TYPING_CASES=n` sets the number of cases, 1,000 by default).
#![cfg(feature = "differential")]

mod common;

use common::Typing;
use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{Delta, Op, TypingRuleId};
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use metastrudel_store_conformance::vectors::{self, CommitQ, Request, TypedQ};
use metastrudel_types::fixture::*;
use metastrudel_types::FastChecker;
use proptest::prelude::*;
use proptest::test_runner::{Config, RngAlgorithm, TestCaseError, TestRng, TestRunner};
use serde_json::Value as J;
use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};

/* ---------- choices ---------- */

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
    fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.next(xs.len())].clone()
    }
}

/* ---------- the move library: step deltas of the typing vectors ---------- */

struct Library {
    /// Every step delta (after the fixture commit) of every fixture-based typing vector.
    steps: Vec<Delta>,
    /// Types and refined types asserted by the library (atoms of type `Type`).
    types: Vec<u128>,
}

fn library() -> &'static Library {
    static LIB_: OnceLock<Library> = OnceLock::new();
    LIB_.get_or_init(|| {
        let dir = vectors::corpus_v2_dir().join("typing");
        let mut steps = Vec::new();
        let mut types = Vec::new();
        for path in vectors::vector_paths(&dir) {
            let v = vectors::read_vector(&path).unwrap();
            let cs = &v.request.commits;
            // Only vectors built on the scenario fixture (the coverage witnesses start bare).
            if cs.first().map(|(d, _)| d.len()) != Some(fixture().len()) {
                continue;
            }
            for (d, _) in &cs[1..] {
                if d.is_empty() || d.len() > 20 {
                    continue;
                }
                for o in d {
                    if let Op::Assert(n) = o {
                        if n.link.is_none() && n.ty == p::TYPE {
                            types.push(n.id.0);
                        }
                    }
                }
                steps.push(d.clone());
            }
        }
        types.sort();
        types.dedup();
        assert!(steps.len() > 100, "typing vector library not found");
        Library { steps, types }
    })
}

/* ---------- hand-written moves over the fixture vocabulary ---------- */

/// A refined type of the generator, refining Int or Str.
const RT: [u128; 3] = [73900, 73901, 73902];
const INT: u128 = 22;
const STR: u128 = 24;
const RANGE_RULE: u128 = 73910;

struct Gen {
    next: u128,
    /// Every id asserted so far in this sequence (accepted or not).
    asserted: Vec<u128>,
}

impl Gen {
    fn fresh(&mut self) -> u128 {
        self.next += 1;
        self.next
    }
}

fn value(c: &mut Choices) -> Term {
    match c.next(5) {
        0 | 1 => int(c.next(40) as i64 - 5),
        2 => str(c.pick(&["", "a", "ab", "abc", "Alice", "x1", "ünï"])),
        3 => Term::Val(Value::Bool(c.chance(50))),
        _ => int(c.pick(&[0, 10, 18, 20, 99])),
    }
}

fn hand_move(g: &mut Gen, c: &mut Choices) -> Delta {
    let ctx = c.pick(&[TEAM42, TEAM7]);
    match c.next(20) {
        // Data in a team: owner links and members, in and out.
        0 | 1 => {
            let id = g.fresh();
            vec![link(
                id,
                ctx,
                c.pick(&[OWNER, CO_OWNER]),
                c.pick(&[OWNS7, ALICE]),
                r(c.pick(&[ALICE, BOB, R2D2])),
            )]
        }
        2 => {
            let id = g.fresh();
            vec![atom(id, ctx, c.pick(&[PERSON, OWNS, ROBOT, EMPLOYEE]))]
        }
        3 => {
            // Link an outside Element in by Membership (Team's Membership Link type).
            let id = g.fresh();
            vec![link(
                id,
                HR,
                c.pick(&[TEAM_PERSON, 11]),
                ctx,
                r(c.pick(&[R2D2, ALICE, BOB])),
            )]
        }
        // Closing and opening.
        4 => vec![if c.chance(50) { conf42() } else { conf7() }],
        5 => vec![retract(c.pick(&[72000, 72001]))],
        // Rules of Team or Org: card, range, domain, member card.
        6 => {
            let id = g.fresh();
            vec![link(
                id,
                c.pick(&[TEAM, ORG]),
                p::CARD.0,
                c.pick(&[OWNER, CO_OWNER, TEAM_PERSON]),
                str(c.pick(&["0..1", "1..1", "0..*", "1..2", "2..3", "1..*"])),
            )]
        }
        7 => {
            let id = g.fresh();
            vec![link(
                id,
                c.pick(&[TEAM, ORG]),
                p::RANGE.0,
                c.pick(&[OWNER, AGE, NAME]),
                r(c.pick(&[PERSON, ROBOT, EMPLOYEE, INT, STR, RT[0], RT[1]])),
            )]
        }
        8 => {
            let id = g.fresh();
            vec![link(
                id,
                c.pick(&[TEAM, ORG]),
                p::DOMAIN.0,
                c.pick(&[OWNER, CO_OWNER, AGE]),
                r(c.pick(&[OWNS, PERSON, ROBOT])),
            )]
        }
        // Extension, cycles included.
        9 => {
            let id = g.fresh();
            let (a, b) = c.pick(&[(TEAM, ORG), (ORG, TEAM), (SQUAD, TEAM), (TEAM, SQUAD)]);
            vec![link(id, LIB, p::EXTENDS.0, a, r(b))]
        }
        // Conforming to a second Signature.
        10 => {
            let id = g.fresh();
            vec![link(
                id,
                ctx,
                p::CONFORMS_TO.0,
                ctx,
                r(c.pick(&[ORG, SQUAD])),
            )]
        }
        // A Parameter of Team, a rule naming it, a binding (rebinding when repeated).
        11 => {
            let (rule, b) = (g.fresh(), g.fresh());
            let mut d = vec![
                atom(AGENT, c.pick(&[TEAM, TEAM, ORG]), p::PARAMETER.0),
                link(rule, TEAM, p::RANGE.0, OWNER, r(AGENT)),
            ];
            if c.chance(60) {
                d.push(bind42(b, c.pick(&[PERSON, ROBOT, EMPLOYEE, AGENT])));
            }
            d
        }
        12 => {
            let b = g.fresh();
            vec![bind42(b, c.pick(&[PERSON, ROBOT, EMPLOYEE]))]
        }
        // sub_of links that make or resolve conflicts.
        13 => {
            let id = g.fresh();
            let (a, b) = c.pick(&[
                (ROBOT, PERSON),
                (PERSON, ROBOT),
                (EMPLOYEE, ROBOT),
                (OWNS, PERSON),
                (RT[0], INT),
                (RT[1], RT[0]),
                (ROBOT, INT),
            ]);
            vec![link(id, LIB, p::SUB_OF.0, a, r(b))]
        }
        // Refinements with every predicate form.
        14 | 15 => {
            let t = c.pick(&RT);
            let base = c.pick(&[INT, INT, STR, RT[0], PERSON]);
            let (rf, pr) = (g.fresh(), g.fresh());
            let mut d = vec![atom(t, LIB, p::TYPE.0)];
            if c.chance(85) {
                d.push(link(rf, LIB, p::REFINES.0, t, r(base)));
            }
            let pred = c.pick(&[p::MIN_VALUE, p::MAX_VALUE, p::ONE_OF, p::LENGTH, p::PATTERN]);
            let obj = if pred == p::LENGTH {
                str(c.pick(&["0..3", "1..*", "2..2", "x"]))
            } else if pred == p::PATTERN {
                str(c.pick(&["a+", "[a-c]*", "x|", "^a", "a{2,3}", "."]))
            } else {
                value(c)
            };
            d.push(link(pr, LIB, pred.0, t, obj));
            d
        }
        // A rule ranging over a refined type, and data checked against it.
        16 => {
            let t = c.pick(&RT);
            vec![
                atom(t, LIB, p::TYPE.0),
                link(RANGE_RULE, TEAM, p::RANGE.0, AGE, r(t)),
            ]
        }
        17 => {
            let id = g.fresh();
            vec![link(id, ctx, AGE, c.pick(&[ALICE, OWNS7]), value(c))]
        }
        // An atom of a refined type (refined-instance).
        18 => {
            let (id, rf) = (g.fresh(), g.fresh());
            let t = c.pick(&RT);
            match c.next(3) {
                // A refined type and an atom of it.
                0 => vec![
                    atom(t, LIB, p::TYPE.0),
                    link(rf, LIB, p::REFINES.0, t, r(INT)),
                    atom(id, c.pick(&[ctx, HR]), t),
                ],
                // Refining a type that has instances.
                1 => vec![link(rf, LIB, p::REFINES.0, c.pick(&[ROBOT, OWNS]), r(INT))],
                _ => vec![atom(id, c.pick(&[ctx, HR]), t)],
            }
        }
        // A rule of one Signature naming another's Parameter (foreign-parameter).
        _ => {
            let id = g.fresh();
            vec![
                atom(AGENT, c.pick(&[TEAM, ORG]), p::PARAMETER.0),
                link(id, c.pick(&[ORG, TEAM]), p::RANGE.0, NAME, r(AGENT)),
            ]
        }
    }
}

fn ids_of(d: &Delta) -> impl Iterator<Item = u128> + '_ {
    d.iter().filter_map(|o| match o {
        Op::Assert(n) => Some(n.id.0),
        Op::Retract(_) => None,
    })
}

/// One generated commit.
fn step(g: &mut Gen, c: &mut Choices) -> Delta {
    let lib = library();
    let mut d: Delta = match c.next(10) {
        0..=2 => c.pick(&lib.steps),
        3 => {
            // A subset of a library step.
            let s = c.pick(&lib.steps);
            let keep: Vec<Op> = s.iter().filter(|_| c.chance(70)).cloned().collect();
            if keep.is_empty() {
                s
            } else {
                keep
            }
        }
        4 => {
            let mut a = c.pick(&lib.steps);
            a.extend(c.pick(&lib.steps));
            a
        }
        5 if !g.asserted.is_empty() => {
            // Retract one or two earlier asserts (Membership out, unbinding, rule removal).
            let mut d = vec![retract(c.pick(&g.asserted))];
            if c.chance(30) {
                d.push(retract(c.pick(&g.asserted)));
            }
            d
        }
        _ => {
            let mut d = hand_move(g, c);
            if c.chance(25) {
                d.extend(hand_move(g, c));
            }
            d
        }
    };
    d.truncate(20);
    g.asserted.extend(ids_of(&d));
    g.asserted.sort();
    g.asserted.dedup();
    d
}

fn typed_query(c: &mut Choices, n: usize) -> TypedQ {
    let lib = library();
    let mut types: Vec<u128> = vec![PERSON, EMPLOYEE, ROBOT, OWNS, INT, STR, 21, 23];
    types.extend(RT);
    types.extend(lib.types.iter().take(40));
    let term = match c.next(3) {
        0 => value(c),
        _ => r(c.pick(&[ALICE, BOB, R2D2, OWNS7, AGENT, PERSON])),
    };
    TypedQ {
        name: format!("q{n}"),
        context: Id(c.pick(&[HR, TEAM42, TEAM7, LIB])),
        term,
        ty: Id(c.pick(&types)),
    }
}

/// A generated request: the fixture, then up to 9 more commits.
fn generate(ch: &[u32]) -> Request {
    let mut c = Choices { ch, i: 0 };
    let mut g = Gen {
        next: 80000,
        asserted: fixture().iter().filter_map(op_id).collect(),
    };
    let mut commits = vec![(fixture(), clock(0))];
    let mut queries = vec![CommitQ {
        affected: true,
        ..CommitQ::default()
    }];
    let n = 1 + c.next(10);
    for i in 1..n {
        commits.push((step(&mut g, &mut c), clock(i)));
        let mut q = CommitQ {
            affected: true,
            ..CommitQ::default()
        };
        if c.chance(12) {
            q.checker = Some("none".into());
        }
        for k in 0..c.next(3) {
            q.typed.push(typed_query(&mut c, k));
        }
        queries.push(q);
    }
    Request {
        format: 2,
        checker: "fast".into(),
        commits,
        queries,
        ..Request::default()
    }
}

fn op_id(o: &Op) -> Option<u128> {
    match o {
        Op::Assert(n) => Some(n.id.0),
        Op::Retract(_) => None,
    }
}

/* ---------- the comparison ---------- */

#[derive(Default)]
struct Tally {
    commits: usize,
    accepted: usize,
    fast: usize,
    typed: usize,
    affected_nonempty: usize,
    rules: BTreeMap<String, usize>,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

fn run_rust(req: &Request, f: FastChecker) -> J {
    let mut t = Typing::with(blake3, f);
    vectors::normalise(vectors::run_request(&mut t, req))
}

fn check(ch: &[u32]) -> Result<(), TestCaseError> {
    let req = generate(ch);
    let cached = run_rust(&req, FastChecker::new());
    let uncached = run_rust(&req, FastChecker::without_cache());
    let reference = vectors::normalise(metastrudel_ref_bridge::ask(&vectors::request_j(&req)));
    let show = || serde_json::to_string(&vectors::request_j(&req)).unwrap();
    if cached != reference {
        return Err(TestCaseError::fail(format!(
            "FastChecker and metastrudel-ref disagree\nrust {cached}\nref  {reference}\nREQUEST: {}",
            show()
        )));
    }
    if uncached != cached {
        return Err(TestCaseError::fail(format!(
            "cache on and off disagree\ncached   {cached}\nuncached {uncached}\nREQUEST: {}",
            show()
        )));
    }
    let mut t = TALLY.lock().unwrap();
    let t = t.get_or_insert_with(Tally::default);
    for (i, cj) in cached["commits"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .skip(1)
    {
        t.commits += 1;
        t.fast += (req.checker_at(i) == "fast") as usize;
        t.typed += req.query_at(i).typed.len();
        t.affected_nonempty += cj["affected"].as_array().is_some_and(|a| !a.is_empty()) as usize;
        if cj["result"].get("ok").is_some() {
            t.accepted += 1;
        } else if let Some(err) = cj["result"]["err"].as_array() {
            for v in err {
                *t.rules
                    .entry(v["rule"].as_str().unwrap().to_string())
                    .or_default() += 1;
            }
        }
    }
    Ok(())
}

// @tg: verifies:: [[openspec:typing#Typing reference and differential testing#Generated typing sequences agree]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule table cache#Rule change invalidates the cached table]] {level: differential}
// @tg: verifies:: [[openspec:typing#Typing reference and differential testing]] {level: differential}
#[test]
fn generated_typing_sequences_agree_with_metastrudel_ref() {
    let cases: u32 = std::env::var("TYPING_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1000);
    let config = Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    };
    // Deterministic by default so CI is reproducible; TYPING_RANDOM=1 explores new seeds.
    let mut runner = if std::env::var_os("TYPING_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha))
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
        "typing differential: {cases} cases, {} generated commits ({} by fast), {:.1}% accepted, {} typed queries, {} non-empty affected sets",
        t.commits,
        t.fast,
        100.0 * share,
        t.typed,
        t.affected_nonempty
    );
    for (r, n) in &t.rules {
        eprintln!("  {r:<18} {n}");
    }
    assert!(share >= 0.30, "fewer than 30% of commits accepted");
    let missing: Vec<&str> = TypingRuleId::ALL
        .iter()
        .map(|r| r.name())
        .filter(|n| !t.rules.contains_key(*n))
        .collect();
    assert!(missing.is_empty(), "typing rule ids never hit: {missing:?}");
}
