//! Runs of two in-memory stores over the typing fixture, mixing Checkers, with
//! the commit notices of the shared FastChecker dropped or delivered late
//! (add-typing task 9.3, review round 3 §6). Every check of a FastChecker is
//! compared with a fresh FastChecker's and an uncached one's on the same view,
//! and every FastChecker commit outcome with `fullCheck` of metastrudel-ref
//! (the reference replays the store's history with the no-op Checker, then
//! the delta with `fast`, so it runs `fastCheckAfter (some "none")`).
//!
//! `cargo test -p metastrudel-store-mem --features differential --test fast_checker_runs -- --nocapture`
#![cfg(feature = "differential")]

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::Delta;
use metastrudel_core::*;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, CommitQ, Request};
use metastrudel_store_mem::MemStore;
use metastrudel_types::fixture::*;
use metastrudel_types::FastChecker;
use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError, TestRunner};
use serde_json::Value as J;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::sync::Mutex;

/* ---------- the shared FastChecker, with notices dropped or held back ---------- */

/// What happens to the commit notice of one commit made by the shared checker.
#[derive(Clone, Copy, Debug)]
enum Notice {
    Deliver,
    Drop,
    /// Delivered before a later check, after newer notices (reordered).
    Hold,
}

struct Flaky {
    inner: FastChecker,
    plan: RefCell<VecDeque<Notice>>,
    held: RefCell<Vec<CommitNotice>>,
    /// Release the held notices before the next check.
    release: RefCell<bool>,
    mismatches: RefCell<Vec<String>>,
}

/// Compare a FastChecker's verdict on a view with a fresh and an uncached one's.
fn same_as_fresh(
    name: &str,
    vs: &[Violation],
    view: &PostDeltaView<'_>,
    d: &Delta,
    out: &RefCell<Vec<String>>,
) {
    let fresh = FastChecker::new().check_delta(view, d);
    let nocache = FastChecker::without_cache().check_delta(view, d);
    if vs != fresh.as_slice() || vs != nocache.as_slice() {
        out.borrow_mut().push(format!(
            "{name}: cached {vs:?}\nfresh {fresh:?}\nuncached {nocache:?}\ndelta {d:?}"
        ));
    }
}

impl Checker for Flaky {
    fn name(&self) -> &str {
        "fast"
    }
    fn check_delta(&self, view: &PostDeltaView<'_>, d: &Delta) -> Vec<Violation> {
        if std::mem::take(&mut *self.release.borrow_mut()) {
            for n in self.held.borrow_mut().drain(..).rev() {
                self.inner.committed(&n);
            }
        }
        let vs = self.inner.check_delta(view, d);
        same_as_fresh("shared", &vs, view, d, &self.mismatches);
        vs
    }
    fn committed(&self, n: &CommitNotice) {
        match self
            .plan
            .borrow_mut()
            .pop_front()
            .unwrap_or(Notice::Deliver)
        {
            Notice::Deliver => self.inner.committed(n),
            Notice::Drop => {}
            Notice::Hold => self.held.borrow_mut().push(n.clone()),
        }
    }
}

/// Another FastChecker instance: commits it makes are recorded as `fast`, but
/// the shared checker is not told of them.
struct Other<'a> {
    inner: FastChecker,
    mismatches: &'a RefCell<Vec<String>>,
}

impl Checker for Other<'_> {
    fn name(&self) -> &str {
        "fast"
    }
    fn check_delta(&self, view: &PostDeltaView<'_>, d: &Delta) -> Vec<Violation> {
        let vs = self.inner.check_delta(view, d);
        same_as_fresh("other", &vs, view, d, self.mismatches);
        vs
    }
    fn committed(&self, n: &CommitNotice) {
        self.inner.committed(n)
    }
}

/* ---------- the moves ---------- */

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
    fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.next(xs.len())]
    }
}

struct World {
    h: Harness<MemStore>,
    /// Accepted commits that changed a version, as (delta, clock).
    history: Vec<(Delta, Timestamp)>,
    clock: Timestamp,
    next: u128,
    created: Vec<u128>,
}

impl World {
    fn new() -> World {
        World {
            h: Harness::new(&|clock| <MemStore as OpenStore>::open(clock, blake3)),
            history: vec![],
            clock: 0,
            next: 80000,
            created: vec![],
        }
    }
    fn fresh(&mut self) -> u128 {
        self.next += 1;
        self.created.push(self.next);
        self.next
    }
}

const AGE_T: u128 = 72900;

/// One delta over the fixture world.
fn delta(w: &mut World, c: &mut Choices) -> Delta {
    let ctx = c.pick(&[TEAM42, TEAM7]);
    match c.next(14) {
        0 | 1 => {
            let id = w.fresh();
            vec![link(id, ctx, OWNER, OWNS7, r(c.pick(&[ALICE, BOB, R2D2])))]
        }
        2 => {
            let (a, b) = (w.fresh(), w.fresh());
            vec![
                link(a, ctx, OWNER, OWNS7, r(ALICE)),
                link(b, ctx, c.pick(&[OWNER, CO_OWNER]), OWNS7, r(BOB)),
            ]
        }
        3 => {
            let id = w.fresh();
            vec![atom(id, ctx, c.pick(&[PERSON, OWNS, ROBOT, EMPLOYEE]))]
        }
        4 => {
            let id = w.fresh();
            vec![link(
                id,
                TEAM,
                16,
                OWNER,
                str(c.pick(&["0..1", "1..1", "0..*", "1..2", "2..3"])),
            )]
        }
        5 => {
            let id = w.fresh();
            vec![link(
                id,
                c.pick(&[TEAM, ORG]),
                15,
                OWNER,
                r(c.pick(&[PERSON, ROBOT, EMPLOYEE])),
            )]
        }
        6 => {
            let id = w.fresh();
            vec![link(id, TEAM, 14, OWNER, r(OWNS))]
        }
        7 => vec![if c.next(2) == 0 { conf42() } else { conf7() }],
        8 => {
            let n = w.created.len() + 3;
            match c.next(n) {
                0 => vec![retract(72000)],
                1 => vec![retract(72001)],
                2 => vec![retract(79000)],
                i => vec![retract(w.created[i - 3])],
            }
        }
        9 => vec![link(79000, LIB, 19, TEAM, r(ORG))],
        10 => {
            let (rule, b) = (w.fresh(), w.fresh());
            let mut d = vec![atom(AGENT, TEAM, 5), link(rule, TEAM, 15, OWNER, r(AGENT))];
            if c.next(2) == 0 {
                d.push(bind42(b, c.pick(&[PERSON, ROBOT])));
            }
            d
        }
        11 => {
            let id = w.fresh();
            vec![link(id, HR, 11, ctx, r(c.pick(&[R2D2, ALICE, BOB])))]
        }
        12 => {
            let id = w.fresh();
            vec![link(
                id,
                TEAM,
                16,
                TEAM_PERSON,
                str(c.pick(&["1..*", "0..1", "2..*"])),
            )]
        }
        _ => {
            let (p, a, l) = (w.fresh(), w.fresh(), w.fresh());
            let mut d = vec![atom(AGE_T, LIB, 2), link(72901, LIB, 13, AGE_T, r(22))];
            match c.next(3) {
                0 => d.push(link(
                    p,
                    LIB,
                    c.pick(&[29, 30]),
                    AGE_T,
                    int(c.next(30) as i64),
                )),
                1 => d.push(link(a, TEAM, 15, AGE, r(AGE_T))),
                _ => d.push(link(l, ctx, AGE, ALICE, int(c.next(40) as i64))),
            }
            d
        }
    }
}

/* ---------- the reference ---------- */

/// The outcome of `d` after `history` in metastrudel-ref, judged by `fullCheck`.
fn reference(history: &[(Delta, Timestamp)], d: &Delta, at: Timestamp) -> J {
    let mut commits = history.to_vec();
    commits.push((d.clone(), at));
    let mut queries = vec![CommitQ::default(); history.len()];
    queries.push(CommitQ {
        checker: Some("fast".into()),
        ..CommitQ::default()
    });
    let req = Request {
        format: 2,
        checker: "none".into(),
        commits,
        queries,
        ..Request::default()
    };
    let reply = vectors::normalise(metastrudel_ref_bridge::ask(&vectors::request_j(&req)));
    reply["commits"].as_array().unwrap().last().unwrap()["result"].clone()
}

fn rust_outcome(r: &Result<CommitResult, Vec<Violation>>) -> J {
    match r {
        Ok(_) => serde_json::json!("ok"),
        Err(vs) => {
            let mut e: Vec<J> = vs.iter().map(vectors::violation_j).collect();
            e.sort_by_key(|v| v.to_string());
            J::Array(e)
        }
    }
}

fn ref_outcome(j: &J) -> J {
    if j.get("ok").is_some() {
        serde_json::json!("ok")
    } else {
        j["err"].clone()
    }
}

#[derive(Default)]
struct Tally {
    fast_commits: usize,
    accepted: usize,
    full_checks: usize,
    rules: std::collections::BTreeMap<String, usize>,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

fn run(ch: &[u32]) -> Result<(), TestCaseError> {
    let mut c = Choices { ch, i: 0 };
    let shared = Flaky {
        inner: FastChecker::new(),
        plan: RefCell::new(VecDeque::new()),
        held: RefCell::new(vec![]),
        release: RefCell::new(false),
        mismatches: RefCell::new(vec![]),
    };
    let other = Other {
        inner: FastChecker::new(),
        mismatches: &shared.mismatches,
    };
    let mut worlds = [World::new(), World::new()];
    let steps = 8 + c.next(30);
    let mut s = 0;
    let mut log: Vec<String> = Vec::new();
    for _ in 0..steps {
        // Mostly stay on one store, so that the cache is reused across commits.
        if c.next(6) == 0 {
            s = 1 - s;
        }
        let w = &mut worlds[s];
        let d: Delta = if w.history.is_empty() {
            fixture()
        } else {
            delta(w, &mut c)
        };
        let chk = c.pick(&[
            "shared", "shared", "shared", "shared", "shared", "other", "none",
        ]);
        let notice = c.pick(&[
            Notice::Deliver,
            Notice::Deliver,
            Notice::Deliver,
            Notice::Drop,
            Notice::Hold,
        ]);
        if c.next(5) == 0 {
            *shared.release.borrow_mut() = true;
        }
        w.clock += 100;
        let at = w.clock;
        let last = w.h.store.write().expect("writer free").last_checker();
        let checker: &dyn Checker = match chk {
            "shared" => {
                shared.plan.borrow_mut().push_back(notice);
                &shared
            }
            "other" => &other,
            _ => &NoopChecker,
        };
        let r = w.h.commit_with(&d, at, checker);
        if chk == "shared"
            && !matches!(&r, Ok(res) if !(res.asserted.is_empty() && res.retracted.is_empty()))
        {
            // No notice for a rejected or unchanged commit: drop its plan entry.
            shared.plan.borrow_mut().pop_back();
        }
        log.push(format!(
            "store {s} {chk} at {at} (last {last:?}): {d:?} -> {}",
            rust_outcome(&r)
        ));
        if chk != "none" {
            let want = ref_outcome(&reference(&w.history, &d, at));
            let got = rust_outcome(&r);
            if want != got {
                return Err(TestCaseError::fail(format!(
                    "FastChecker and fullCheck disagree\nrust {got}\nref  {want}\nrun:\n{}",
                    log.join("\n")
                )));
            }
            let mut t = TALLY.lock().unwrap();
            let t = t.get_or_insert_with(Tally::default);
            t.fast_commits += 1;
            t.accepted += r.is_ok() as usize;
            t.full_checks += (last.as_deref() != Some("fast")) as usize;
            if let Err(vs) = &r {
                for v in vs {
                    *t.rules.entry(v.rule.name().to_string()).or_default() += 1;
                }
            }
        }
        if let Ok(res) = &r {
            if !(res.asserted.is_empty() && res.retracted.is_empty()) {
                w.history.push((d, at));
            }
        }
        let m = shared.mismatches.borrow();
        if !m.is_empty() {
            return Err(TestCaseError::fail(format!(
                "cached verdict differs: {}\nrun:\n{}",
                m.join("\n"),
                log.join("\n")
            )));
        }
    }
    Ok(())
}

// @tg: verifies:: [[openspec:typing#Full check after another checker's commit]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule table cache]] {level: differential}
#[test]
fn mixed_checker_runs_agree_with_full_check() {
    let cases = std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(128);
    let mut runner = TestRunner::new(Config {
        cases,
        failure_persistence: None,
        ..Config::default()
    });
    runner
        .run(&proptest::collection::vec(any::<u32>(), 400), |ch| run(&ch))
        .unwrap();
    let t = TALLY.lock().unwrap();
    let t = t.as_ref().unwrap();
    eprintln!(
        "mixed checker runs: {} cases, {} FastChecker commits, {} accepted, {} full checks; rules hit {:?}",
        cases, t.fast_commits, t.accepted, t.full_checks, t.rules
    );
    assert!(t.full_checks > 0 && t.fast_commits > t.full_checks);
    assert!(t.accepted > 0 && t.accepted < t.fast_commits);
    assert!(
        t.rules
            .keys()
            .filter(|r| Rule::from_name(r).is_some_and(|r| matches!(r, Rule::Typing(_))))
            .count()
            >= 3,
        "too few typing rules hit: {:?}",
        t.rules
    );
}
