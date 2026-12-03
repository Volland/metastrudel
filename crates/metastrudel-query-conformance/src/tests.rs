//! The query requirement tests that read a store, generic over the store:
//! run outcomes, budgets, faults and cancellation (task 9.2), versions
//! touched (task 9.3), the planner's reads (task 8.2), the executor on the
//! safety scenarios (task 8.1) and the query vector replay (task 11.1).

use crate::fixture::*;
use crate::replay::{query_vectors, replay_queries};
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{Answer, CmpOp, Goal, Match, Query, Slot};
use metastrudel_core::*;
use metastrudel_query::{prepare, Executor, Outcome, Planner, RunOptions, DEFAULT_VERSION_LIMIT};
use metastrudel_store_conformance::query_store::FaultyView;
use metastrudel_store_conformance::suite::{atom, link, Harness, Make};
use std::cell::Cell;
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

fn person_q() -> Query {
    q(&[0], vec![person(X)])
}

/// Run a query over a view with options: the Answers, the outcome and the
/// versions received.
fn run_on(v: &dyn ReadView, query: &Query, opts: RunOptions) -> (Vec<Answer>, Outcome, u64) {
    let query = prepare(&vec![], query).unwrap();
    let plan = Planner::new(v).plan(&query).unwrap();
    let mut run = Executor::run(&plan, v, Scope::All, opts);
    let out: Vec<Answer> = run.by_ref().collect();
    (out, run.outcome().cloned().unwrap(), run.received())
}

fn limit(n: u64) -> RunOptions {
    RunOptions { answer_limit: Some(n), ..Default::default() }
}

/* ---------- wrapper views ---------- */

/// A view that calls `hook(k)` as its scans yield their `k`-th version (from 1).
struct Tap<'h, V> {
    inner: V,
    yielded: Cell<u64>,
    hook: &'h dyn Fn(u64),
}

impl<V: ReadView> Stats for Tap<'_, V> {
    fn versions(&self) -> u64 {
        self.inner.versions()
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        self.inner.estimate(p)
    }
    fn distinct(&self, k: IndexKey) -> u64 {
        self.inner.distinct(k)
    }
}

impl<V: ReadView> ReadView for Tap<'_, V> {
    fn as_of(&self) -> AsOf {
        self.inner.as_of()
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        self.inner.get(id)
    }
    fn scan<'a>(&'a self, p: &ScanPattern) -> Scan<'a> {
        Box::new(self.inner.scan(p).inspect(move |_| {
            self.yielded.set(self.yielded.get() + 1);
            (self.hook)(self.yielded.get());
        }))
    }
}

/// A view whose every scan yields `n` copies of one Element.
struct Endless {
    e: Element,
    n: u64,
}

impl Stats for Endless {
    fn versions(&self) -> u64 {
        self.n
    }
    fn estimate(&self, _p: &ScanPattern) -> u64 {
        self.n
    }
    fn distinct(&self, _k: IndexKey) -> u64 {
        1
    }
}

impl ReadView for Endless {
    fn as_of(&self) -> AsOf {
        AsOf::Tx(2)
    }
    fn get(&self, _id: Id) -> Result<Option<Element>, StoreError> {
        Ok(None)
    }
    fn scan<'a>(&'a self, _p: &ScanPattern) -> Scan<'a> {
        Box::new((0..self.n).map(|_| Ok(self.e.clone())))
    }
}

/* ---------- run outcomes (task 9.2) ---------- */

// @tg: verifies:: [[openspec:query#Run outcomes#Limit returns a subset]] {level: integration}
pub fn limit_returns_a_subset<S: Store>(make: Make<S>) {
    let h = persons(make, 50);
    let v = last_view(&h);
    let (all, o, _) = run_on(&v, &person_q(), RunOptions::default());
    assert_eq!((all.len(), o), (50, Outcome::Complete));
    let (some, o, _) = run_on(&v, &person_q(), limit(10));
    assert_eq!(o, Outcome::Truncated);
    assert_eq!(some.iter().collect::<HashSet<_>>().len(), 10);
    assert!(some.iter().all(|a| all.contains(a)));
}

// @tg: verifies:: [[openspec:query#Run outcomes#Limit above the answer count]] {level: integration}
pub fn limit_above_the_answer_count<S: Store>(make: Make<S>) {
    let h = persons(make, 3);
    let (a, o, _) = run_on(&last_view(&h), &person_q(), limit(10));
    assert_eq!((a.len(), o), (3, Outcome::Complete));
}

// @tg: verifies:: [[openspec:query#Run outcomes#Limit equal to the answer count]] {level: integration}
pub fn limit_equal_to_the_answer_count<S: Store>(make: Make<S>) {
    let h = persons(make, 3);
    let (a, o, _) = run_on(&last_view(&h), &person_q(), limit(3));
    assert_eq!((a.len(), o), (3, Outcome::Truncated));
}

// @tg: verifies:: [[openspec:query#Outcome precedence#Cancellation wins over the version limit]] {level: integration}
pub fn cancellation_wins_over_the_version_limit<S: Store>(make: Make<S>) {
    let h = persons(make, 50);
    let cancel = Arc::new(AtomicBool::new(false));
    let c = cancel.clone();
    // the 6th version is the one beyond the limit of 5: the flag is set as it arrives
    let hook = move |k: u64| {
        if k == 6 {
            c.store(true, Ordering::SeqCst)
        }
    };
    let v = Tap { inner: last_view(&h), yielded: Cell::new(0), hook: &hook };
    let opts = RunOptions { version_limit: Some(5), cancel, ..Default::default() };
    let (_, o, received) = run_on(&v, &person_q(), opts);
    assert_eq!(o, Outcome::Cancelled);
    assert!(received <= 5);
}

// @tg: verifies:: [[openspec:query#Store faults end runs#Store fault ends the run failed]] {level: integration}
pub fn store_fault_ends_the_run_failed<S: Store>(make: Make<S>) {
    let h = persons(make, 50);
    let (all, _, _) = run_on(&last_view(&h), &person_q(), RunOptions::default());
    let v = FaultyView::new(last_view(&h), 20);
    let (some, o, _) = run_on(&v, &person_q(), RunOptions::default());
    assert!(matches!(o, Outcome::Failed(StoreError::Storage { applied: Applied::No, .. })), "{o:?}");
    assert!(some.len() <= 20 && some.iter().all(|a| all.contains(a)));
}

// @tg: verifies:: [[openspec:query#Run budgets#Version budget ends the run]] {level: integration}
pub fn version_budget_ends_the_run<S: Store>(make: Make<S>) {
    let h = persons(make, 100_000);
    let opts = RunOptions { version_limit: Some(1_000), ..Default::default() };
    let (a, o, received) = run_on(&last_view(&h), &person_q(), opts);
    assert_eq!(o, Outcome::Exhausted);
    assert!(received <= 1_000 && a.len() <= 1_000);
}

// @tg: verifies:: [[openspec:query#Versions received#Negation probes count as received]] {level: integration}
pub fn negation_probes_count_as_received<S: Store>(make: Make<S>) {
    let mut d = Vec::new();
    for k in 0..100u128 {
        d.push(at(Id(1_000_000 + k), p::ROOT, PERSON));
        d.push(ln(2_000_000 + k, p::ROOT, MANAGER, Id(1_000_000 + k), r(BOB)));
    }
    d.push(at(BOB, p::ROOT, PERSON));
    let h = graph(make, d);
    let query = q(&[0], vec![person(X), not(vec![lk(MANAGER, X, Y)])]);
    let (_, o, received) = run_on(&last_view(&h), &query, RunOptions::default());
    assert_eq!(o, Outcome::Complete);
    assert!(received > 150, "persons and probes together: {received}");
    let opts = RunOptions { version_limit: Some(150), ..Default::default() };
    let (_, o, received) = run_on(&last_view(&h), &query, opts);
    assert_eq!(o, Outcome::Exhausted);
    assert!(received <= 150);
}

// @tg: verifies:: [[openspec:query#Default run limits#Default version limit]] {level: integration}
pub fn default_version_limit<S: Store>(make: Make<S>) {
    let h = persons(make, 1);
    let e = last_view(&h).get(Id(1_000_000)).unwrap().unwrap();
    let v = Endless { e, n: DEFAULT_VERSION_LIMIT + 1 };
    let (a, o, received) = run_on(&v, &person_q(), RunOptions::default());
    assert_eq!(o, Outcome::Exhausted);
    assert_eq!(received, DEFAULT_VERSION_LIMIT);
    assert_eq!(a.len(), 1);
}

// @tg: verifies:: [[openspec:query#Cancellation#Cancel during a long scan]] {level: integration}
pub fn cancel_during_a_long_scan<S: Store>(make: Make<S>) {
    let h = persons(make, 100_000);
    let cancel = Arc::new(AtomicBool::new(false));
    // set from another thread when the scan has yielded 5,000 versions
    let c = cancel.clone();
    let hook = move |k: u64| {
        if k == 5_000 {
            let c = c.clone();
            std::thread::spawn(move || c.store(true, Ordering::SeqCst)).join().unwrap();
        }
    };
    let v = Tap { inner: last_view(&h), yielded: Cell::new(0), hook: &hook };
    let opts = RunOptions { cancel: cancel.clone(), ..Default::default() };
    let query = prepare(&vec![], &person_q()).unwrap();
    let plan = Planner::new(&v).plan(&query).unwrap();
    let mut run = Executor::run(&plan, &v, Scope::All, opts);
    let mut after_flag = 0;
    for _ in run.by_ref() {
        if cancel.load(Ordering::SeqCst) {
            after_flag += 1;
        }
    }
    assert_eq!(run.outcome(), Some(&Outcome::Cancelled));
    assert_eq!(after_flag, 0, "no Answer after the flag is seen");
    assert!(run.received() - 5_000 <= 1_024, "received {} after the flag", run.received() - 5_000);
}

/* ---------- versions touched (task 9.3) ---------- */

/// The schema at 1, `extra` at 2, then Persons up to 100,000 Elements in all.
fn hundred_thousand<S: Store>(make: Make<S>, extra: Vec<Op>) -> Harness<S> {
    let h = Harness::new(make);
    h.commit(&schema(), 1).unwrap();
    let mut done = extra.len() as u128;
    h.commit(&extra, 2).unwrap();
    let mut t = 3;
    while done < 100_000 {
        let k = (100_000 - done).min(10_000);
        let d: Vec<Op> = (done..done + k).map(|i| at(Id(1_000_000 + i), p::ROOT, PERSON)).collect();
        h.commit(&d, t).unwrap();
        done += k;
        t += 1;
    }
    h
}

// @tg: verifies:: [[openspec:query#Executor streams answers#First answer comes early]] {level: integration}
pub fn first_answer_comes_early<S: Store>(make: Make<S>) {
    let h = hundred_thousand(make, vec![]);
    let v = last_view(&h);
    let query = prepare(&vec![], &person_q()).unwrap();
    let plan = Planner::new(&v).plan(&query).unwrap();
    let before = touched(&h);
    let mut run = Executor::run(&plan, &v, Scope::All, RunOptions::default());
    assert!(run.next().is_some());
    let read = touched(&h) - before;
    assert!(read <= 66, "read {read} versions for the first Answer");
}

// @tg: verifies:: [[openspec:query#Index nested-loop bound#Owner's items]] {level: integration}
pub fn owners_items<S: Store>(make: Make<S>) {
    let mut d = vec![at(ALICE, p::ROOT, PERSON), at(LAPTOP, p::ROOT, PERSON)];
    for k in 0..10u128 {
        let e = Id(2_000_000 + 3 * k);
        d.push(at(e, p::ROOT, OWNS));
        d.push(ln(2_000_001 + 3 * k, p::ROOT, OWNER, e, r(ALICE)));
        d.push(ln(2_000_002 + 3 * k, p::ROOT, ITEM, e, r(LAPTOP)));
    }
    let h = hundred_thousand(make, d);
    let query = q(&[1], vec![lk(OWNER, Z, t(ALICE)), lk(ITEM, Z, Y)]);
    let before = touched(&h);
    let (a, o) = run(&h, &query, &vec![]).unwrap();
    let read = touched(&h) - before;
    assert_eq!(o, Outcome::Complete);
    assert_eq!(a, vec![vec![(1, r(LAPTOP))]]);
    assert!(read <= 744, "read {read} versions");
}

// @tg: verifies:: [[openspec:query#Query time#Commit during a run is not seen]] {level: integration}
pub fn commit_during_a_run_is_not_seen<S: Store>(make: Make<S>) {
    let h = hundred_thousand(make, vec![]);
    let last = h.store.last_commit();
    let v = last_view(&h);
    let query = prepare(&vec![], &person_q()).unwrap();
    let plan = Planner::new(&v).plan(&query).unwrap();
    let mut run = Executor::run(&plan, &v, Scope::All, RunOptions::default());
    let mut got: Vec<Answer> = run.by_ref().take(10).collect();
    let fresh = Id(9_000_000);
    h.commit(&[at(fresh, p::ROOT, PERSON)], last + 1).unwrap();
    got.extend(run.by_ref());
    assert_eq!(run.outcome(), Some(&Outcome::Complete));
    assert_eq!(got.len(), 100_000);
    assert!(!got.contains(&vec![(0, r(fresh))]));
    // a view opened after the commit sees it
    assert_eq!(ans(&h, &person_q()).len(), 100_001);
}

/* ---------- the planner's reads (task 8.2) ---------- */

// @tg: verifies:: [[openspec:query#Planning cost is bounded#Planning reads nothing]] {level: unit}
pub fn planning_reads_nothing<S: Store>(make: Make<S>) {
    let h = graph(make, (0..10_000u128).map(|i| atom(Id(1_000_000 + i), p::ROOT, PERSON)).collect());
    let v = last_view(&h);
    let m = |id: Slot, ty: Id, subject: Slot, object: Slot| {
        Goal::Match(Match { id, ty: t(ty), subject, object, ..Default::default() })
    };
    let w = Slot::Var(3);
    // 8 Matches with no closure flag
    let query = q(
        &[0, 1],
        vec![
            m(X, PERSON, Slot::Any, Slot::Any),
            m(Slot::Any, NAME, X, Y),
            m(Slot::Any, MANAGER, X, Slot::Term(r(BOB))),
            m(Slot::Any, OWNER, Z, Slot::Term(r(ALICE))),
            m(Slot::Any, ITEM, Z, w.clone()),
            m(w.clone(), PERSON, Slot::Any, Slot::Any),
            m(Slot::Any, AGE, X, Slot::Any),
            m(Z, OWNS, Slot::Any, Slot::Any),
        ],
    )
    .annotate();
    let before = touched(&h);
    let mut planner = Planner::new(&v);
    let plan = planner.plan(&query).unwrap();
    assert_eq!(plan.steps.len(), 8);
    assert_eq!(touched(&h), before, "planning read a version");
    assert!(planner.estimates_asked() <= 8);
    assert!(planner.distinct_asked() <= 6);
}

// @tg: verifies:: [[openspec:query#Planning cost is bounded#Planning a sugared query reads only the closure]] {level: unit}
pub fn planning_a_sugared_query_reads_only_the_closure<S: Store>(make: Make<S>) {
    let h = Harness::new(make);
    let subs = [Id(70_100), Id(70_101), Id(70_102)];
    let mut d = schema();
    for (k, s) in subs.iter().enumerate() {
        d.push(atom(*s, p::ROOT, p::ATTRIBUTE));
        d.push(link(Id(70_200 + k as u128), p::SUB_OF, *s, r(NAME), None));
    }
    h.commit(&d, 1).unwrap();
    for (t0, c) in (2..).zip(0..10u128) {
        let d: Vec<Op> = (0..10_000u128).map(|i| atom(Id(1_000_000 + c * 10_000 + i), p::ROOT, PERSON)).collect();
        h.commit(&d, t0).unwrap();
    }
    let v = last_view(&h);
    // name X N, name Y N
    let query = q(&[0, 1, 2], vec![lk(NAME, X, Z), lk(NAME, Y, Z)]).annotate();
    let before = touched(&h);
    let mut planner = Planner::new(&v);
    planner.plan(&query).unwrap();
    let read = touched(&h) - before;
    assert!(read <= 70, "read {read} versions");
    assert_eq!(planner.estimates_asked(), 1, "the closure of name is walked once");
}

/* ---------- the executor on the safety scenarios (task 8.1) ---------- */

// @tg: verifies:: [[openspec:query#Safe queries have plans#Negation before its binder is safe]] {level: unit}
pub fn negation_before_its_binder_is_safe<S: Store>(make: Make<S>) {
    let h = mgr_graph(make);
    let first = q(&[0], vec![not(vec![lk(MANAGER, X, Y)]), person(X)]);
    let last = q(&[0], vec![person(X), not(vec![lk(MANAGER, X, Y)])]);
    assert!(prepare(&vec![], &first).is_ok());
    assert_eq!(ans(&h, &first), ans(&h, &last));
    assert_eq!(ans(&h, &first), vec![vec![(0, r(BOB))]]);
}

// @tg: verifies:: [[openspec:query#Bound variables#Equality binds in any order]] {level: unit}
pub fn equality_binds_in_any_order<S: Store>(make: Make<S>) {
    let gs = vec![person(X), Goal::Not { locals: vec![1], body: vec![lk(MANAGER, X, Y)] }, Goal::Cmp(CmpOp::Eq, Z, X)];
    assert!(metastrudel_query::bound_set(&[], &gs).contains(&2));
    let h = mgr_graph(make);
    assert_eq!(ans(&h, &q(&[2], gs)), vec![vec![(2, r(BOB))]]);
}

/* ---------- scope and time ---------- */

// @tg: verifies:: [[openspec:query#Negation is scoped absence#Open and closed contexts answer alike]] {level: integration}
pub fn open_and_closed_contexts_answer_alike<S: Store>(make: Make<S>) {
    let (sig, closed, open) = (Id(70_300), Id(70_301), Id(70_302));
    let mut d = vec![
        at(sig, p::ROOT, p::SIGNATURE),
        at(closed, p::ROOT, p::CONTEXT),
        at(open, p::ROOT, p::CONTEXT),
        ln(70_310, p::ROOT, p::CONFORMS_TO, closed, r(sig)),
        at(ALICE, p::ROOT, PERSON),
        at(BOB, p::ROOT, PERSON),
        ln(70_311, p::ROOT, MANAGER, ALICE, r(BOB)),
    ];
    // the same members in both: alice, bob and the manager Link
    let mut k = 70_320;
    for m in [closed, open] {
        for x in [ALICE, BOB, Id(70_311)] {
            d.push(ln(k, p::ROOT, p::MEMBERSHIP, m, r(x)));
            k += 1;
        }
    }
    let h = graph(make, d);
    let in_scope = |m: Id| q(&[0], vec![Goal::Scoped(t(m), vec![person(X), not(vec![lk(MANAGER, X, Y)])])]);
    let a = ans(&h, &in_scope(closed));
    assert_eq!(a, vec![vec![(0, r(BOB))]]);
    assert_eq!(a, ans(&h, &in_scope(open)));
}

// @tg: verifies:: [[openspec:query#Answers as of the past are stable#Later retract leaves a past run unchanged]] {level: integration}
pub fn later_retract_leaves_a_past_run_unchanged<S: Store>(make: Make<S>) {
    let h = graph(make, vec![at(ALICE, p::ROOT, PERSON), at(BOB, p::ROOT, PERSON), ln(70_053, p::ROOT, MANAGER, ALICE, r(BOB))]);
    let query = q(&[0, 1], vec![lk(MANAGER, X, Y)]);
    let at_t = |h: &Harness<S>| {
        let v = h.store.view(AsOf::Tx(2)).unwrap();
        metastrudel_query::answers(&v, Scope::All, &vec![], &query, RunOptions::default()).unwrap().0
    };
    let before = at_t(&h);
    assert_eq!(before, vec![vec![(0, r(ALICE)), (1, r(BOB))]]);
    h.commit(&[Op::Retract(Id(70_053))], 3).unwrap();
    assert_eq!(at_t(&h), before);
    assert!(ans(&h, &query).is_empty(), "the retract is seen as of now");
}

/* ---------- query vectors (task 11.1) ---------- */

/// Every `queries` and `planChecks` entry of `testvectors/v2/query/`, run
/// through the planner and the executor on a fresh store.
// @tg: verifies:: [[openspec:query#Query vectors#Query vector replay]] {level: differential}
pub fn query_vector_replay<S: Store>(make: Make<S>) {
    let vs = query_vectors();
    assert!(vs.len() >= 30, "query vector corpus not found ({} vectors)", vs.len());
    let mut failures = Vec::new();
    let mut checked = 0;
    for v in &vs {
        match replay_queries(make, v) {
            Ok((n, d)) if d.is_empty() => checked += n,
            Ok((_, d)) => failures.push(format!("{}:\n  {}", v.path.display(), d.join("\n  "))),
            Err(e) => failures.push(format!("{}: {e}", v.path.display())),
        }
    }
    assert!(failures.is_empty(), "{} vectors differ:\n{}", failures.len(), failures.join("\n"));
    assert!(checked >= vs.len(), "only {checked} entries checked in {} vectors", vs.len());
    eprintln!("query vector replay: {checked} entries in {} vectors", vs.len());
}
