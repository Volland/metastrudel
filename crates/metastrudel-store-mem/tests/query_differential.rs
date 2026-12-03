//! Query differential testing (add-query-engine tasks 10.1, 10.2): proptest
//! generates graphs as commits from the prelude (the M0 generator) and safe
//! queries with no Call, sends them to `metastrudel-ref serve` as `queries`,
//! `planChecks` and `history` entries, and requires the Rust engine and the
//! in-memory store to give the same replies.
//!
//! `cargo test -p metastrudel-store-mem --features differential --release --test query_differential -- --nocapture`
#![cfg(feature = "differential")]

mod gen;
use gen::*;

use metastrudel_core::kernel::{self, live_set};
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{CmpOp, Goal, Match, Query, ScopeRef, Slot};
use metastrudel_core::*;
use metastrudel_query::{prepare, Executor, Outcome, Planner, RunOptions};
use metastrudel_query_conformance::replay::{plan_j, query_j, replay_queries};
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{self, as_of_j, AsOfSpec, CommitQ, HistoryQ, Request, VectorFile};
use metastrudel_store_mem::MemStore;
use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError, TestRunner};
use serde_json::{json, Value as J};
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

fn make(clock: Arc<dyn Clock>) -> MemStore {
    <MemStore as OpenStore>::open(clock, metastrudel_core::identity::blake3)
}

/* ---------- the query generator ---------- */

/// What the graph offers as constants.
struct Pool {
    live: Vec<Element>,
    types: Vec<Id>,
    contexts: Vec<Id>,
    values: Vec<Term>,
}

impl Pool {
    fn of(g: &kernel::Graph) -> Pool {
        let live: Vec<Element> = live_set(g).into_iter().filter(|e| !e.id.is_reserved()).collect();
        let s = kernel::Present::new(live_set(g));
        let mut types: Vec<Id> = live.iter().filter(|e| e.ty == p::TYPE || e.ty == p::ATTRIBUTE).map(|e| e.id).collect();
        types.extend([p::TYPE, p::ATTRIBUTE, p::CONTEXT, p::SUB_OF, p::MEMBERSHIP]);
        let mut contexts: Vec<Id> = live.iter().filter(|e| s.is_context(e.id)).map(|e| e.id).collect();
        contexts.push(p::ROOT);
        let mut values: Vec<Term> = live.iter().filter_map(|e| e.link.as_ref().map(|(_, o)| o.clone())).collect();
        values.extend([Term::Val(Value::Int(0)), Term::Val(Value::str("a"))]);
        Pool { live, types, contexts, values }
    }
}

/// The goal forms a case is tallied under.
#[derive(Default)]
struct Forms(BTreeMap<&'static str, usize>);

impl Forms {
    fn hit(&mut self, k: &'static str) {
        *self.0.entry(k).or_default() += 1;
    }
}

/// Every goal form, slot kind and scope kind the generator must produce.
const FORMS: [&str; 16] = [
    "match", "closure", "cmp eq", "cmp ne", "cmp lt", "cmp le", "not", "scoped term", "scoped var",
    "slot var", "slot term", "slot any", "match scope term", "match scope var", "filter before binder",
    "eq binder",
];

struct QGen<'a, 'c> {
    c: &'c mut Choices<'a>,
    pool: &'c Pool,
    goals: usize,
    forms: Forms,
    /// The variables of the query so far, and of the Match being built.
    used: Vec<u32>,
    in_match: Vec<u32>,
}

impl QGen<'_, '_> {
    /// A variable: often one used before (a join), else a fresh one, never
    /// one already in the Match being built (which would force two of its
    /// fields equal); at most 4 in a query.
    fn var(&mut self) -> Slot {
        let reuse: Vec<u32> = self.used.iter().copied().filter(|v| !self.in_match.contains(v)).collect();
        let fresh = (0..4u32).find(|v| !self.used.contains(v));
        let v = match (self.c.chance(40), self.c.pick(&reuse), fresh) {
            (true, Some(v), _) | (false, Some(v), None) => v,
            (_, _, Some(f)) => f,
            _ => self.c.next(4) as u32,
        };
        if !self.used.contains(&v) {
            self.used.push(v);
        }
        self.in_match.push(v);
        Slot::Var(v)
    }

    /// A variable used before, for a comparison or a scope, if there is one.
    fn old_var(&mut self) -> Slot {
        match self.c.pick(&self.used.clone()) {
            Some(v) if self.c.chance(85) => Slot::Var(v),
            _ => self.var(),
        }
    }

    /// A slot that keeps `t` as a term, makes it a variable or `_`.
    fn slot(&mut self, t: Option<Term>) -> Slot {
        let k = self.c.next(10);
        let s = match (k, t) {
            (0..=2, Some(t)) => Slot::Term(t),
            (3..=6, Some(_)) => self.var(),
            // a field the element lacks (an atom's subject and object): rarely a variable
            (0, None) => self.var(),
            _ => Slot::Any,
        };
        self.forms.hit(match s {
            Slot::Var(_) => "slot var",
            Slot::Term(_) => "slot term",
            Slot::Any => "slot any",
        });
        s
    }

    /// A Match shaped after an element of the graph, so that it often has Answers.
    fn matcher(&mut self) -> Goal {
        self.forms.hit("match");
        self.in_match.clear();
        let e = self.c.pick(&self.pool.live);
        let ty_term = match &e {
            Some(e) if self.c.chance(90) => Some(Term::Ref(e.ty)),
            _ => self.c.pick(&self.pool.types).map(Term::Ref),
        };
        let mut m = Match {
            id: self.slot(e.as_ref().map(|e| Term::Ref(e.id))),
            home: if self.c.chance(70) { Slot::Any } else { self.slot(e.as_ref().map(|e| Term::Ref(e.home))) },
            ty: self.slot(ty_term),
            subject: self.slot(e.as_ref().and_then(|e| e.link.as_ref().map(|(s, _)| Term::Ref(*s)))),
            object: self.slot(e.as_ref().and_then(|e| e.link.as_ref().map(|(_, o)| o.clone()))),
            ..Default::default()
        };
        // the shape of the element it is shaped after, or rarely the other one
        m.shape = match (self.c.next(5), &e) {
            (0 | 1, Some(e)) => Some(if e.is_link() { Shape::Link } else { Shape::Atom }),
            (2, Some(e)) if self.c.chance(30) => Some(if e.is_link() { Shape::Atom } else { Shape::Link }),
            _ => None,
        };
        if matches!(m.ty, Slot::Term(_)) && self.c.chance(35) {
            m.with_subtypes = true;
            self.forms.hit("closure");
        }
        m.scope = match self.c.next(12) {
            0 => {
                self.forms.hit("match scope term");
                ScopeRef::Slot(Slot::Term(Term::Ref(self.c.pick(&self.pool.contexts).unwrap_or(p::ROOT))))
            }
            1 => {
                self.forms.hit("match scope var");
                ScopeRef::Slot(self.old_var())
            }
            _ => ScopeRef::All,
        };
        Goal::Match(m)
    }

    fn cmp(&mut self) -> Goal {
        let op = [CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Le][self.c.next(4)];
        self.forms.hit(match op {
            CmpOp::Eq => "cmp eq",
            CmpOp::Ne => "cmp ne",
            CmpOp::Lt => "cmp lt",
            CmpOp::Le => "cmp le",
        });
        self.in_match.clear();
        let a = self.old_var();
        let b = if self.c.chance(50) { self.old_var() } else { Slot::Term(self.c.pick(&self.pool.values).unwrap()) };
        Goal::Cmp(op, a, b)
    }

    fn goal(&mut self, depth: usize) -> Goal {
        self.goals += 1;
        let k = self.c.next(20);
        match k {
            0..=12 => self.matcher(),
            13..=15 => self.cmp(),
            16..=17 if depth < 2 => {
                self.forms.hit("not");
                let body = self.body(depth + 1, 2);
                Goal::Not { locals: vec![], body }
            }
            18..=19 if depth < 2 => {
                let s = if self.c.chance(60) {
                    self.forms.hit("scoped term");
                    Slot::Term(Term::Ref(self.c.pick(&self.pool.contexts).unwrap_or(p::ROOT)))
                } else {
                    self.forms.hit("scoped var");
                    self.in_match.clear();
                    self.old_var()
                };
                let body = self.body(depth + 1, 2);
                Goal::Scoped(s, body)
            }
            _ => self.matcher(),
        }
    }

    fn body(&mut self, depth: usize, max: usize) -> Vec<Goal> {
        let n = 1 + self.c.next(max);
        let mut out = Vec::new();
        for _ in 0..n {
            if self.goals >= 6 {
                break;
            }
            out.push(self.goal(depth));
        }
        out
    }

    fn query(&mut self) -> Query {
        self.goals = 0;
        self.used.clear();
        let body = self.body(0, 3);
        let mut vs = Vec::new();
        metastrudel_core::query::engine::goals_vars(&body, &mut vs);
        vs.sort();
        vs.dedup();
        let answer: Vec<u32> = vs.into_iter().filter(|_| self.c.chance(70)).collect();
        Query { answer, body }
    }
}

/// Whether a filter (a comparison or a negation) comes before a Match in `body`.
fn filter_first(body: &[Goal]) -> bool {
    let f = body.iter().position(|g| matches!(g, Goal::Cmp(..) | Goal::Not { .. }));
    let m = body.iter().position(|g| matches!(g, Goal::Match(_)));
    matches!((f, m), (Some(f), Some(m)) if f < m)
}

/// Whether an `=` binds a variable that no Match binds.
fn eq_binder(q: &Query) -> bool {
    q.body.iter().any(|g| matches!(g, Goal::Cmp(CmpOp::Eq, Slot::Var(_), _)))
        && metastrudel_query::bound_set(&[], &q.body).len() > {
            let ms: Vec<Goal> = q.body.iter().filter(|g| matches!(g, Goal::Match(_))).cloned().collect();
            metastrudel_query::bound_set(&[], &ms).len()
        }
}

/// Statistics with an estimate given by a seed, for a replanned query.
struct Random<'v> {
    inner: &'v dyn Stats,
    seed: u64,
}

impl Stats for Random<'_> {
    fn versions(&self) -> u64 {
        self.inner.versions()
    }
    fn estimate(&self, pat: &ScanPattern) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        (self.seed, pat).hash(&mut h);
        h.finish() % 1_000
    }
    fn distinct(&self, k: IndexKey) -> u64 {
        1 + (self.seed ^ k as u64) % 50
    }
}

/* ---------- a case ---------- */

struct Case {
    request: Request,
    safe: usize,
    too_large: usize,
    forms: Forms,
}

/// The versions a query may read on the Rust engine before the case drops it.
/// The reference enumerates every tuple of a plan before deduplicating, so a
/// cross product of unjoined Matches over a few hundred elements would take it
/// minutes; dropped queries are counted and reported.
const SIZE_LIMIT: u64 = 20_000;

const QUERIES: usize = 4;

fn generate(ch: &[u32]) -> Result<Case, String> {
    let mut c = Choices { ch, i: 0 };
    let mut w = World { g: metastrudel_core::vocab::base(), hash: metastrudel_core::identity::blake3, next: 1_000_000, clock: 0 };
    let mut commits = Vec::new();
    let mut clocks = Vec::new();
    for _ in 0..1 + c.next(8) {
        w.clock += 100;
        let mut d = Vec::new();
        for _ in 0..1 + c.next(3) {
            d.extend(action(&mut w, &mut c, false));
        }
        d.truncate(20);
        if w.client().len() > 200 {
            d.clear();
        }
        if let Ok((g, r)) = kernel::commit_graph(w.hash, &w.g, &d, w.clock) {
            w.g = g;
            clocks.push(r.tx);
        }
        commits.push((d, w.clock));
    }
    // the Rust store, to plan on and to find history cursors
    let h = Harness::new(&make);
    for (d, t) in &commits {
        let _ = h.commit(d, *t);
    }
    let last = h.store.last_commit();
    let pool = Pool::of(&w.g);
    let mut qg = QGen { c: &mut c, pool: &pool, goals: 0, forms: Forms::default(), used: vec![], in_match: vec![] };
    let mut queries = Vec::new();
    let mut plan_checks = Vec::new();
    let mut safe = 0;
    let mut too_large = 0;
    for k in 0..QUERIES {
        let q = qg.query();
        let tx = match qg.c.next(6) {
            0 => qg.c.pick(&clocks),
            1 => Some(last + 1), // future-view
            _ => None,
        };
        let as_of = AsOfSpec { tx, valid: qg.c.chance(15).then_some(w.clock + 500_000) };
        let scope = qg.c.chance(20).then(|| qg.c.pick(&pool.contexts).unwrap_or(p::ROOT));
        let mut e = json!({ "name": format!("q{k}"), "asOf": as_of_j(&as_of), "query": query_j(&q) });
        if let Some(m) = scope {
            e["scope"] = vectors::id_j(m);
        }
        queries.push(e.clone());
        let Ok(prepared) = prepare(&vec![], &q) else { continue };
        safe += 1;
        if filter_first(&prepared.body) {
            qg.forms.hit("filter before binder");
        }
        if eq_binder(&prepared) {
            qg.forms.hit("eq binder");
        }
        let Some(at) = vectors::resolve(last, &as_of) else { continue };
        let view = h.store.view(at).map_err(|e| format!("{e:?}"))?;
        // planner totality: every safe query has a plan
        let ours = Planner::new(&view).plan(&prepared).map_err(|e| format!("no plan for a safe query {q:?}: {e:?}"))?;
        let run_scope = scope.map(Scope::Ctx).unwrap_or(Scope::All);
        let mut run = Executor::run(&ours, &view, run_scope, RunOptions { version_limit: Some(SIZE_LIMIT), ..RunOptions::default() });
        for _ in run.by_ref() {}
        if matches!(run.outcome(), Some(Outcome::Exhausted)) {
            queries.pop();
            too_large += 1;
            continue;
        }
        let random = Random { inner: &view, seed: qg.c.next(1 << 16) as u64 };
        let other = Planner::new(&random).plan(&prepared).map_err(|e| format!("no random plan for {q:?}: {e:?}"))?;
        for (n, plan) in [("own", ours), ("random", other)] {
            let mut pc = e.clone();
            pc["name"] = json!(format!("q{k}-{n}"));
            pc["plan"] = plan_j(&plan);
            plan_checks.push(pc);
        }
    }
    // history: a pattern from the scan constraints, limited, resumed at a cursor
    let mut history = Vec::new();
    for k in 0..2 {
        let e = qg.c.pick(&pool.live);
        let pattern = ScanPattern {
            shape: qg.c.chance(30).then_some(if qg.c.chance(50) { Shape::Atom } else { Shape::Link }),
            home: qg.c.chance(20).then(|| e.as_ref().map(|e| e.home).unwrap_or(p::ROOT)),
            ty: if qg.c.chance(40) {
                let ty = e.as_ref().map(|e| e.ty).unwrap_or(p::TYPE);
                Some(if qg.c.chance(90) { TyFilter::Exact(ty) } else { TyFilter::WithSubtypes(ty) })
            } else {
                None
            },
            subject: qg.c.chance(20).then(|| e.as_ref().and_then(|e| e.subject()).unwrap_or(p::ROOT)),
            object: None,
            member_of: qg.c.chance(5).then_some(p::ROOT),
        };
        let lo = qg.c.next(last as usize + 2) as Timestamp;
        let hi = (lo + qg.c.next(last as usize + 3) as Timestamp).min(last + 2);
        let limit = if qg.c.chance(50) { 1 + qg.c.next(5) as u32 } else { 10_000 };
        let after = match HistoryPattern::of_scan(&pattern) {
            Ok(hp) if qg.c.chance(50) => {
                let all = vectors::drain_history(h.store.history(lo, hi, &hp, HistoryOptions::default()));
                match all {
                    Ok((evs, _)) => qg.c.pick(&evs).map(|ev| HistoryCursor::of(&ev).key()),
                    Err(_) => None,
                }
            }
            _ => None,
        };
        history.push(HistoryQ { name: format!("h{k}"), lo, hi, pattern, limit, after });
    }
    let forms = std::mem::take(&mut qg.forms);
    let n = commits.len();
    let mut cqs = vec![CommitQ::default(); n];
    cqs[n - 1] = CommitQ { queries, plan_checks, history, ..CommitQ::default() };
    Ok(Case {
        request: Request { format: 2, commits, queries: cqs, ..Request::default() },
        safe,
        too_large,
        forms,
    })
}

/* ---------- the property ---------- */

#[derive(Default)]
struct Tally {
    cases: usize,
    safe: usize,
    too_large: usize,
    answered: usize,
    non_empty: usize,
    forms: BTreeMap<&'static str, usize>,
}

static TALLY: Mutex<Option<Tally>> = Mutex::new(None);

/// The Rust replies to a request's `history` entries, from the store replay.
fn history_of(reply: &J) -> Vec<J> {
    reply["commits"].as_array().into_iter().flatten().map(|c| c.get("history").cloned().unwrap_or(J::Null)).collect()
}

/// One case: the reference's replies against the engine's and the store's.
// @tg: implements:: [[openspec:query#Query differential testing]]
fn check(ch: &[u32]) -> Result<(), TestCaseError> {
    let case = generate(ch).map_err(TestCaseError::fail)?;
    let req = vectors::request_j(&case.request);
    if let Some(p) = std::env::var_os("QDUMP") {
        let _ = std::fs::write(p, req.to_string());
    }
    let lean = metastrudel_ref_bridge::ask(&req);
    if let Some(e) = lean.get("error") {
        return Err(TestCaseError::fail(format!("metastrudel-ref refused the request: {e}\n{req}")));
    }
    let v = VectorFile { path: "generated".into(), name: "generated".into(), request: case.request.clone(), expected: lean.clone() };
    let (_, mut diffs) = replay_queries(&make, &v).map_err(TestCaseError::fail)?;
    let mut h = Harness::new(&make);
    let rust = vectors::run_request(&mut h, &case.request);
    if history_of(&rust) != history_of(&lean) {
        diffs.push(format!("history: engine {:?}, reference {:?}", history_of(&rust), history_of(&lean)));
    }
    compare(&req, &lean, &diffs).map_err(TestCaseError::fail)?;
    let mut t = TALLY.lock().unwrap();
    let t = t.get_or_insert_with(Tally::default);
    t.cases += 1;
    t.safe += case.safe;
    t.too_large += case.too_large;
    let last = lean["commits"].as_array().and_then(|c| c.last()).cloned().unwrap_or(J::Null);
    for (name, r) in last["queries"].as_object().into_iter().flatten() {
        if std::env::var_os("QDBG").is_some() {
            let q = req["commits"].as_array().and_then(|c| c.last()).and_then(|c| c["queries"].as_array())
                .and_then(|qs| qs.iter().find(|e| e["name"] == *name)).map(|e| e["query"].clone());
            eprintln!("QDBG {} {}", r.get("answers").and_then(J::as_array).map(|a| a.len() as i64).unwrap_or(-1), q.unwrap_or(J::Null));
        }
        if let Some(a) = r.get("answers").and_then(J::as_array) {
            t.answered += 1;
            t.non_empty += usize::from(!a.is_empty());
        }
    }
    for (k, n) in case.forms.0 {
        *t.forms.entry(k).or_default() += usize::from(n > 0);
    }
    Ok(())
}

/// On a divergence, the message carries the case as a format 2 vector whose
/// expected reply is the reference's (task 10.2).
fn compare(req: &J, lean: &J, diffs: &[String]) -> Result<(), String> {
    if diffs.is_empty() {
        return Ok(());
    }
    let vector = json!({ "format": 2, "capability": "regressions", "requirement": "generated",
        "scenario": "query divergence", "request": req, "expected": lean });
    Err(format!("Rust and metastrudel-ref diverge:\n{}\nVECTOR: {}", diffs.join("\n"), vector))
}

fn runner(cases: u32) -> TestRunner {
    let config = Config { cases, failure_persistence: None, ..Config::default() };
    if std::env::var_os("DIFF_RANDOM").is_some() {
        TestRunner::new(config)
    } else {
        TestRunner::new_with_rng(
            config,
            proptest::test_runner::TestRng::deterministic_rng(proptest::test_runner::RngAlgorithm::ChaCha),
        )
    }
}

// @tg: verifies:: [[openspec:query#Query differential testing]] {level: differential}
// @tg: verifies:: [[openspec:query#Safe queries have plans]] {level: differential}
// @tg: verifies:: [[openspec:query#Plans preserve answers#Two join orders, one answer set]] {level: differential}
// @tg: verifies:: [[openspec:query#Planner order]] {level: differential}
// @tg: verifies:: [[openspec:query#Run outcomes]] {level: differential}
#[test]
fn rust_engine_agrees_with_metastrudel_ref() {
    let cases: u32 = std::env::var("DIFF_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(1000);
    let result = runner(cases).run(&prop::collection::vec(any::<u32>(), 128..768), |ch| check(&ch));
    if let Err(e) = result {
        panic!("{e}");
    }
    let t = TALLY.lock().unwrap().take().unwrap_or_default();
    let share = t.non_empty as f64 / t.answered.max(1) as f64;
    eprintln!(
        "query differential: {} cases, {} safe queries ({} dropped over {} versions), {} answered, {:.1}% non-empty",
        t.cases,
        t.safe,
        t.too_large,
        SIZE_LIMIT,
        t.answered,
        100.0 * share
    );
    for f in FORMS {
        eprintln!("  {:<22} {} cases", f, t.forms.get(f).copied().unwrap_or(0));
    }
    assert!(share >= 0.30, "fewer than 30% of answer sets are non-empty");
    assert!(t.too_large * 10 <= t.safe, "more than 10% of safe queries were too large to compare");
    let missing: Vec<&str> = FORMS.iter().copied().filter(|f| !t.forms.contains_key(f)).collect();
    assert!(missing.is_empty(), "goal forms never generated: {missing:?}");
}

// @tg: verifies:: [[openspec:query#Query differential testing#Divergence is captured]] {level: differential}
#[test]
fn query_divergence_is_captured() {
    // a case with at least one answered query
    let mut seed = 0u32;
    let (case, lean) = loop {
        let ch: Vec<u32> = (0..512u32).map(|i| (i ^ seed).wrapping_mul(2_654_435_761)).collect();
        let case = generate(&ch).unwrap();
        let lean = metastrudel_ref_bridge::ask(&vectors::request_j(&case.request));
        let n = case.request.commits.len() - 1;
        if lean["commits"][n]["queries"].as_object().is_some_and(|m| m.values().any(|r| r.get("answers").is_some())) {
            break (case, lean);
        }
        seed += 1;
    };
    let req = vectors::request_j(&case.request);
    // inject a divergence: drop one Answer, or add one where there are none
    let n = case.request.commits.len() - 1;
    let mut tampered = lean.clone();
    let (name, _) = lean["commits"][n]["queries"].as_object().unwrap().iter().find(|(_, r)| r.get("answers").is_some()).unwrap();
    let answers = tampered["commits"][n]["queries"][name]["answers"].as_array_mut().unwrap();
    if answers.pop().is_none() {
        answers.push(json!([[0, { "ref": "000000000000000000000000000f4241" }]]));
    }
    let v = VectorFile { path: "generated".into(), name: "generated".into(), request: case.request.clone(), expected: tampered.clone() };
    let (_, diffs) = replay_queries(&make, &v).unwrap();
    let msg = compare(&req, &tampered, &diffs).unwrap_err();
    let json = msg.split_once("VECTOR: ").unwrap().1;
    let printed: J = serde_json::from_str(json).unwrap();
    // the printed vector replays the case: parsed back, the engine reports the same divergence
    assert_eq!(printed["format"], 2);
    let request = vectors::parse_request(&printed["request"]).unwrap();
    let back = VectorFile { path: "printed".into(), name: "printed".into(), request, expected: printed["expected"].clone() };
    let (_, again) = replay_queries(&make, &back).unwrap();
    assert_eq!(again, diffs);
    // and with the reference's reply it agrees
    let honest = VectorFile { expected: lean, ..back };
    assert!(replay_queries(&make, &honest).unwrap().1.is_empty());
}
