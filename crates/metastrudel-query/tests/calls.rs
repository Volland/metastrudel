//! Calls in queries (add-reasoning task 7.7, the `query` delta): runs whose
//! Calls are answered by `DatalogReasoner` (with `ViewTyper` for `of`) over
//! the in-memory store, the rules encoded into `q:` Elements by `LeanCodec`.
mod common;
use common::*;

use metastrudel_codec::LeanCodec;
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{builtin, Answer, EngineError, Goal, Match, Query, ScopeRef, Slot};
use metastrudel_core::query::{Codec, NameEntry};
use metastrudel_core::reason::{
    rule_base, rule_base_with, BudgetMeter, CancelToken, Caps, Goal as RGoal, RClause, ReasonError, Reasoner, RuleBase, Solutions,
};
use metastrudel_core::vocab::Q_LIBRARY;
use metastrudel_core::*;
use metastrudel_query::{answers_with_calls, prepare_with, Access, Executor, Outcome, Plan, Planner, Reasoning, RunOptions, Step};
use metastrudel_reason_datalog::DatalogReasoner;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_mem::MemStore;
use metastrudel_types::{external_under_negation, ViewTyper};
use smol_str::SmolStr;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

const LIB: Id = Id(71000);
const DEP: Id = Id(71001);
const TO: Id = Id(71002);
const NA: Id = Id(71003);
const NB: Id = Id(71004);
const NC: Id = Id(71005);
const EMAIL: Id = Id(71006);
const VALID_EMAIL: Id = Id(71007);
const A_T: Id = Id(71008);
const B_T: Id = Id(71009);
/// `Str`, and the link type of an External refinement (`metastrudel_types::typed`).
const STR: Id = Id(24);
const EXT: Id = Id(34);

const E: Slot = Slot::Var(2);
const M: Slot = Slot::Var(3);

fn codec() -> Arc<LeanCodec> {
    Arc::new(LeanCodec::new().expect("the Lean pool starts"))
}

fn names() -> Vec<NameEntry> {
    let e = |s: &str, target: Id, declared_type: Id| NameEntry { symbol: SmolStr::new(s), target, declared_type };
    vec![e("depends_on", DEP, p::LINK_TYPE), e("a_t", A_T, p::TYPE), e("b_t", B_T, p::TYPE)]
}

/// The `q:` Elements of the rule text `text` in the library.
fn rules(codec: &dyn Codec, text: &str) -> Vec<Op> {
    let (prog, locals, _) = codec.parse(text, &names(), LIB).expect("the rules parse");
    codec.encode(LIB, &prog, &locals).expect("the rules encode").into_iter().map(Op::Assert).collect()
}

/// The id of the predicate `name/arity` of the library, from the parse of a fact.
fn pred(codec: &dyn Codec, name: &str, arity: usize) -> Id {
    let text: String = std::iter::once(name).chain((0..arity).map(|_| "0")).collect::<Vec<_>>().join(" ") + ".";
    codec.parse(&text, &[], LIB).expect("the fact parses").0.clauses[0].pred
}

const REACH: &str = "reach X Y :- depends_on X Y.\nreach X Z :- depends_on X Y, reach Y Z.";

/// The schema of `common`, the library and its link types at 1, `d` at 2,
/// the rules `text` at 3.
fn graph_with(codec: &dyn Codec, d: Vec<Op>, text: &str) -> Harness<MemStore> {
    let h = store();
    let mut s = schema();
    s.extend([at(LIB, p::ROOT, Q_LIBRARY), at(DEP, p::ROOT, p::LINK_TYPE), at(TO, p::ROOT, p::LINK_TYPE)]);
    h.commit(&s, 1).unwrap();
    h.commit(&d, 2).unwrap();
    if !text.is_empty() {
        h.commit(&rules(codec, text), 3).unwrap();
    }
    h
}

fn view(h: &Harness<MemStore>) -> <MemStore as Store>::View<'_> {
    h.store.view(AsOf::Tx(h.store.last_commit())).unwrap()
}

fn datalog() -> Arc<dyn Reasoner> {
    Arc::new(
        DatalogReasoner::new(Arc::new(ViewTyper::new()))
            .with_ext_check(Arc::new(|rb: &RuleBase, v: &dyn ReadView| external_under_negation(rb, v))),
    )
}

fn reasoning(codec: Arc<LeanCodec>, reasoner: Arc<dyn Reasoner>) -> Reasoning {
    Reasoning {
        reasoner,
        codec,
        ext_check: Some(Arc::new(|rb: &RuleBase, v: &dyn ReadView| external_under_negation(rb, v))),
        supplied: Arc::new(Vec::new()),
    }
}

fn opts(r: Reasoning) -> RunOptions {
    RunOptions { reasoning: Some(r), ..RunOptions::default() }
}

fn call(p: Id, args: Vec<Slot>) -> Goal {
    Goal::Call(p, args)
}

fn sorted(mut a: Vec<Answer>) -> Vec<Answer> {
    a.sort();
    a
}

/// A reasoner that counts its solves, by predicate and scope.
struct Counting {
    inner: Arc<dyn Reasoner>,
    solves: Mutex<Vec<(Id, Scope)>>,
}

impl Reasoner for Counting {
    fn capabilities(&self) -> Caps {
        self.inner.capabilities()
    }
    fn solve(
        &self,
        rules: &RuleBase,
        goal: &RGoal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Solutions, ReasonError> {
        self.solves.lock().unwrap().push((goal.pred, scope));
        self.inner.solve(rules, goal, scope, view, budget, cancel)
    }
}

/// A view that counts the versions it yields (scans and lookups).
struct CountingView<'v> {
    inner: &'v (dyn ReadView + Sync),
    yielded: AtomicU64,
}

impl Stats for CountingView<'_> {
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

impl ReadView for CountingView<'_> {
    fn as_of(&self) -> AsOf {
        self.inner.as_of()
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        let e = self.inner.get(id)?;
        if e.is_some() {
            self.yielded.fetch_add(1, Ordering::Relaxed);
        }
        Ok(e)
    }
    fn scan<'a>(&'a self, pat: &ScanPattern) -> Scan<'a> {
        Box::new(self.inner.scan(pat).inspect(|_| {
            self.yielded.fetch_add(1, Ordering::Relaxed);
        }))
    }
}

/// A hand-built view: every Element visible.
struct ListView(Vec<Element>);

impl Stats for ListView {
    fn versions(&self) -> u64 {
        self.0.len() as u64
    }
    fn estimate(&self, _: &ScanPattern) -> u64 {
        self.0.len() as u64
    }
    fn distinct(&self, _: IndexKey) -> u64 {
        1
    }
}

impl ReadView for ListView {
    fn as_of(&self) -> AsOf {
        AsOf::Tx(0)
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self.0.iter().find(|e| e.id == id).cloned())
    }
    fn scan<'a>(&'a self, pat: &ScanPattern) -> Scan<'a> {
        let v = metastrudel_core::kernel::Present::new(self.0.clone());
        let out: Vec<Element> =
            self.0.iter().filter(|e| metastrudel_core::kernel::matches(&v, pat, e)).cloned().collect();
        Box::new(out.into_iter().map(Ok))
    }
}

/* ---------- Calls need a reasoner ---------- */

// Employee sub_of Person, alice of declared type Employee homed in team42.
// @tg: verifies:: [[openspec:query#Calls need a reasoner#Derived typing with a reasoner]] {level: integration}
#[test]
fn derived_typing_with_a_reasoner() {
    let codec = codec();
    let h = graph_with(codec.as_ref(), vec![at(ALICE, TEAM42, EMPLOYEE)], "");
    let v = view(&h);
    // team42 |- person X
    let q = Query {
        answer: vec![0],
        body: vec![Goal::Scoped(t(TEAM42), vec![call(builtin::OF, vec![t(TEAM42), X, t(PERSON)])])],
    };
    // without a Reasoner, refused as before
    assert_eq!(answers_with_calls(&v, Scope::All, &vec![], &q, RunOptions::default()), Err(EngineError::CallNeedsReasoner(builtin::OF)));
    let prepared = prepare_with(&vec![], &q, true).unwrap();
    let plan = Planner::new(&v).with_reasoner(true).plan(&prepared).unwrap();
    assert_eq!(
        plan.steps,
        vec![Step::Call { goal: 0, pred: builtin::OF, args: vec![t(TEAM42), X, t(PERSON)], scope: ScopeRef::Slot(t(TEAM42)) }]
    );
    let (a, o) = answers_with_calls(&v, Scope::All, &vec![], &q, opts(reasoning(codec, datalog()))).unwrap();
    assert_eq!(o, Outcome::Complete);
    assert_eq!(a, vec![vec![(0, r(ALICE))]]);
}

/* ---------- Plans preserve answers ---------- */

// el X _ Person _ _, reach X Y: planned with the Match first, and by hand
// with the Call first (the Match then a lookup).
// @tg: verifies:: [[openspec:query#Plans preserve answers#Two join orders around a Call]] {level: integration}
#[test]
fn two_join_orders_around_a_call() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let h = graph_with(
        codec.as_ref(),
        vec![
            at(NA, p::ROOT, PERSON),
            at(NB, p::ROOT, PERSON),
            at(NC, p::ROOT, EMPLOYEE),
            ln(71100, p::ROOT, DEP, NA, r(NB)),
            ln(71101, p::ROOT, DEP, NB, r(NC)),
            ln(71102, p::ROOT, DEP, NC, r(NA)),
        ],
        REACH,
    );
    let v = view(&h);
    let q = Query { answer: vec![0, 1], body: vec![person(X), call(reach, vec![X, Y])] };
    let prepared = prepare_with(&vec![], &q, true).unwrap();
    let match_first = Planner::new(&v).with_reasoner(true).plan(&prepared).unwrap();
    assert!(matches!(match_first.steps.as_slice(), [Step::Match { .. }, Step::Call { .. }]));
    let m = Match { id: X, ty: t(PERSON), ..Match::default() };
    let call_first = Plan {
        answer: vec![0, 1],
        steps: vec![
            Step::Call { goal: 1, pred: reach, args: vec![X, Y], scope: ScopeRef::All },
            Step::Match { goal: 0, m, access: Access::Lookup },
        ],
    };
    let o = opts(reasoning(codec, datalog()));
    let run = |plan: &Plan| {
        let mut run = Executor::run_with_calls(plan, &v, Scope::All, o.clone());
        let a: Vec<Answer> = run.by_ref().collect();
        assert_eq!(run.outcome(), Some(&Outcome::Complete));
        sorted(a)
    };
    let a = run(&match_first);
    assert_eq!(a, run(&call_first));
    let pairs = |x: Id, ys: &[Id]| ys.iter().map(move |&y| vec![(0, r(x)), (1, r(y))]).collect::<Vec<_>>();
    let mut want = pairs(NA, &[NA, NB, NC]);
    want.extend(pairs(NB, &[NA, NB, NC]));
    assert_eq!(a, sorted(want));
}

/* ---------- Call steps ---------- */

// to E M, M |- reach a Y: three `to` Links name team42, one names team7.
// @tg: verifies:: [[openspec:query#Call steps#One solve per scope]] {level: integration}
#[test]
fn one_solve_per_scope() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let edges = [Id(71010), Id(71011), Id(71012), Id(71013)];
    let mut d: Vec<Op> = edges.iter().chain(&[NA, NB, NC]).map(|&e| at(e, p::ROOT, p::NODE)).collect();
    d.extend([
        ln(71110, p::ROOT, TO, edges[0], r(TEAM42)),
        ln(71111, p::ROOT, TO, edges[1], r(TEAM42)),
        ln(71112, p::ROOT, TO, edges[2], r(TEAM42)),
        ln(71113, p::ROOT, TO, edges[3], r(TEAM7)),
        ln(71114, TEAM42, DEP, NA, r(NB)),
        ln(71115, TEAM7, DEP, NA, r(NC)),
    ]);
    let h = graph_with(codec.as_ref(), d, REACH);
    let v = view(&h);
    let q = Query {
        answer: vec![2, 1],
        body: vec![lk(TO, E, M), Goal::Scoped(M, vec![call(reach, vec![t(NA), Y])])],
    };
    let counting = Arc::new(Counting { inner: datalog(), solves: Mutex::new(vec![]) });
    let (a, o) = answers_with_calls(&v, Scope::All, &vec![], &q, opts(reasoning(codec, counting.clone()))).unwrap();
    assert_eq!(o, Outcome::Complete);
    let mut solves = counting.solves.lock().unwrap().clone();
    solves.sort_by_key(|(p, s)| (*p, format!("{s:?}")));
    let mut want = vec![(reach, Scope::Ctx(TEAM42)), (reach, Scope::Ctx(TEAM7))];
    want.sort_by_key(|(p, s)| (*p, format!("{s:?}")));
    assert_eq!(solves, want);
    let mut expected: Vec<Answer> = edges[..3].iter().map(|&e| vec![(1, r(NB)), (2, r(e))]).collect();
    expected.push(vec![(1, r(NC)), (2, r(edges[3]))]);
    assert_eq!(a, sorted(expected));
}

/* ---------- Calls have a scope-indexed interpretation ---------- */

// @tg: verifies:: [[openspec:query#Calls have a scope-indexed interpretation#A Call means different relations in two scopes]] {level: integration}
#[test]
fn a_call_means_different_relations_in_two_scopes() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let h = graph_with(
        codec.as_ref(),
        vec![at(NA, p::ROOT, p::NODE), at(NB, p::ROOT, p::NODE), ln(71120, TEAM42, DEP, NA, r(NB))],
        REACH,
    );
    let v = view(&h);
    let o = opts(reasoning(codec, datalog()));
    let in_scope = |m: Id| {
        let q = Query { answer: vec![1], body: vec![Goal::Scoped(t(m), vec![call(reach, vec![t(NA), Y])])] };
        answers_with_calls(&v, Scope::All, &vec![], &q, o.clone()).unwrap()
    };
    assert_eq!(in_scope(TEAM42), (vec![vec![(1, r(NB))]], Outcome::Complete));
    assert_eq!(in_scope(TEAM7), (vec![], Outcome::Complete));
}

/* ---------- Run outcomes compose with solve outcomes ---------- */

fn chain_graph(codec: &dyn Codec) -> Harness<MemStore> {
    let mut d = vec![at(NA, p::ROOT, PERSON), at(NB, p::ROOT, PERSON), at(NC, p::ROOT, PERSON)];
    d.extend([ln(71130, p::ROOT, DEP, NA, r(NB)), ln(71131, p::ROOT, DEP, NB, r(NC))]);
    graph_with(codec, d, REACH)
}

// el X _ Person _ _, reach X Y, with a step limit the solve of reach exceeds.
// @tg: verifies:: [[openspec:query#Run outcomes compose with solve outcomes#Exhausted solve exhausts the run]] {level: integration}
#[test]
fn exhausted_solve_exhausts_the_run() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let h = chain_graph(codec.as_ref());
    let v = view(&h);
    let q = Query { answer: vec![0, 1], body: vec![person(X), call(reach, vec![X, Y])] };
    let o = opts(reasoning(codec, datalog()));
    let (all, done) = answers_with_calls(&v, Scope::All, &vec![], &q, o.clone()).unwrap();
    assert_eq!(done, Outcome::Complete);
    assert_eq!(all.len(), 3);
    for limit in [0, 1, 5] {
        let (some, out) =
            answers_with_calls(&v, Scope::All, &vec![], &q, RunOptions { step_limit: Some(limit), ..o.clone() }).unwrap();
        assert_eq!(out, Outcome::Exhausted, "step limit {limit}");
        assert!(some.iter().all(|a| all.contains(a)), "step limit {limit}: {some:?}");
    }
}

/* ---------- Calls under negation ---------- */

// el X _ Person _ _, not (reach X b), with a step limit the solve of reach exceeds.
// @tg: verifies:: [[openspec:query#Calls under negation#Unfinished solve under negation]] {level: integration}
#[test]
fn unfinished_solve_under_negation() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let h = chain_graph(codec.as_ref());
    let v = view(&h);
    let q = Query {
        answer: vec![0],
        body: vec![person(X), Goal::Not { locals: vec![], body: vec![call(reach, vec![X, t(NB)])] }],
    };
    let o = opts(reasoning(codec, datalog()));
    // complete: b and c do not reach b
    let (all, done) = answers_with_calls(&v, Scope::All, &vec![], &q, o.clone()).unwrap();
    assert_eq!((all, done), (vec![vec![(0, r(NB))], vec![(0, r(NC))]], Outcome::Complete));
    let (some, out) = answers_with_calls(&v, Scope::All, &vec![], &q, RunOptions { step_limit: Some(3), ..o }).unwrap();
    assert_eq!((some, out), (vec![], Outcome::Exhausted));
}

/* ---------- External typing under query negation is refused ---------- */

// Email refines Str with an External predicate; name X N, not (email N).
// @tg: verifies:: [[openspec:query#External typing under query negation is refused#External refinement under query-level negation]] {level: unit}
#[test]
fn external_refinement_under_query_level_negation() {
    let codec = codec();
    let h = store();
    let mut sch = schema();
    sch.extend([at(LIB, p::ROOT, Q_LIBRARY), at(EMAIL, p::ROOT, p::TYPE), at(VALID_EMAIL, p::ROOT, p::TYPE)]);
    h.commit(&sch, 1).unwrap();
    h.commit(
        &[
            ln(71140, p::ROOT, p::REFINES, EMAIL, r(STR)),
            at(ALICE, p::ROOT, PERSON),
            ln(71142, p::ROOT, NAME, ALICE, s("a@b.c")),
        ],
        2,
    )
    .unwrap();
    // The External link type (id 34) is reserved until M6, so the store does
    // not take the Link: the view is the store's, with that Link added.
    let mut es = view(&h).scan_all(&ScanPattern::default()).unwrap();
    es.push(Element {
        id: Id(71141),
        home: p::ROOT,
        ty: EXT,
        link: Some((EMAIL, r(VALID_EMAIL))),
        valid: Interval::ALWAYS,
        tx: Interval::ALWAYS,
    });
    let v = ListView(es);
    let q = Query {
        answer: vec![0, 1],
        body: vec![lk(NAME, X, Y), Goal::Not { locals: vec![], body: vec![call(builtin::OF, vec![Slot::Any, Y, t(EMAIL)])] }],
    };
    let o = opts(reasoning(codec.clone(), datalog()));
    assert_eq!(answers_with_calls(&v, Scope::All, &vec![], &q, o.clone()), Err(EngineError::ExternalUnderNegation(EMAIL)));
    // the run returns no Answer
    let prepared = prepare_with(&vec![], &q, true).unwrap();
    let plan = Planner::new(&v).with_reasoner(true).plan(&prepared).unwrap();
    let mut run = Executor::run_with_calls(&plan, &v, Scope::All, o);
    assert_eq!(run.next(), None);
    assert_eq!(run.error(), Some(&EngineError::ExternalUnderNegation(EMAIL)));
    // the same Call, not negated, is answered (fail-closed: no Value is an Email)
    let pos = Query { answer: vec![0, 1], body: vec![lk(NAME, X, Y), call(builtin::OF, vec![t(p::ROOT), Y, t(EMAIL)])] };
    let (a, out) = answers_with_calls(&v, Scope::All, &vec![], &pos, opts(reasoning(codec, datalog()))).unwrap();
    assert_eq!((a, out), (vec![], Outcome::Complete));
}

/* ---------- Call budgets ---------- */

// p1 X, p2 Y: each solve receives at least 600 versions; the run's version
// limit is 1,000.
// @tg: verifies:: [[openspec:query#Call budgets#Two Calls share the run's versions]] {level: integration}
#[test]
fn two_calls_share_the_runs_versions() {
    let codec = codec();
    let (p1, p2) = (pred(codec.as_ref(), "p1", 1), pred(codec.as_ref(), "p2", 1));
    let mut d = Vec::new();
    for i in 0..600u128 {
        d.push(at(Id(72000 + i), p::ROOT, A_T));
        d.push(at(Id(73000 + i), p::ROOT, B_T));
    }
    let h = store();
    let mut s = schema();
    s.extend([at(LIB, p::ROOT, Q_LIBRARY), at(A_T, p::ROOT, p::TYPE), at(B_T, p::ROOT, p::TYPE)]);
    h.commit(&s, 1).unwrap();
    h.commit(&d, 2).unwrap();
    h.commit(&rules(codec.as_ref(), "p1 X :- el X _ a_t.\np2 X :- el X _ b_t."), 3).unwrap();
    let base = view(&h);
    let o = opts(reasoning(codec, datalog()));
    let run_on = |q: &Query, opts: RunOptions| {
        let v = CountingView { inner: &base, yielded: AtomicU64::new(0) };
        let prepared = prepare_with(&vec![], q, true).unwrap();
        let plan = Planner::new(&v).with_reasoner(true).plan(&prepared).unwrap();
        let mut run = Executor::run_with_calls(&plan, &v, Scope::All, opts);
        let n = run.by_ref().count();
        (n, run.outcome().cloned(), run.received(), v.yielded.load(Ordering::Relaxed))
    };
    // each solve alone receives at least 600 versions, and the view yields them
    for p in [p1, p2] {
        let q = Query { answer: vec![0], body: vec![call(p, vec![X])] };
        let (n, out, received, yielded) = run_on(&q, o.clone());
        assert_eq!((n, out), (600, Some(Outcome::Complete)));
        assert!(received >= 600 && yielded >= received, "{received} {yielded}");
    }
    let q = Query { answer: vec![0, 1], body: vec![call(p1, vec![X]), call(p2, vec![Y])] };
    let (n, out, received, _) = run_on(&q, RunOptions { version_limit: Some(1_000), ..o });
    assert_eq!((n, out), (0, Some(Outcome::Exhausted)));
    assert!(received <= 1_000, "{received}");
}

/* ---------- with no reasoner ---------- */

#[test]
fn a_call_step_without_a_reasoner_ends_the_run() {
    let codec = codec();
    let h = graph_with(codec.as_ref(), vec![at(ALICE, TEAM42, EMPLOYEE)], "");
    let v = view(&h);
    let plan = Plan {
        answer: vec![0],
        steps: vec![Step::Call { goal: 0, pred: builtin::OF, args: vec![t(TEAM42), X, t(PERSON)], scope: ScopeRef::All }],
    };
    let mut run = Executor::run(&plan, &v, Scope::All, opts(reasoning(codec, datalog())));
    assert_eq!(run.next(), None);
    assert_eq!(run.error(), Some(&EngineError::CallNeedsReasoner(builtin::OF)));
    assert_eq!(run.outcome(), None);
}

/* ---------- Supplied clauses (add-reasoning task 7.8) ---------- */

/// The decoded clauses of `text` in the library, supplied rather than stored.
fn supplied(codec: &dyn Codec, text: &str, names: &[NameEntry]) -> Vec<RClause> {
    let (prog, _, _) = codec.parse(text, names, LIB).expect("the clauses parse");
    prog.clauses.into_iter().map(|clause| RClause { home: LIB, clause }).collect()
}

fn with_supplied(mut r: Reasoning, cs: Vec<RClause>) -> Reasoning {
    r.supplied = Arc::new(cs);
    r
}

// depends_on a b and b c in team42, no stored clause of `reach`; `reach a Y`
// solved in team42 with REACH supplied.
// @tg: verifies:: [[openspec:reasoning#Solves over supplied clauses#Supplied clauses define a predicate]] {level: integration}
#[test]
fn supplied_clauses_define_a_predicate() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let d = vec![
        at(NA, p::ROOT, p::NODE),
        at(NB, p::ROOT, p::NODE),
        at(NC, p::ROOT, p::NODE),
        ln(71130, TEAM42, DEP, NA, r(NB)),
        ln(71131, TEAM42, DEP, NB, r(NC)),
    ];
    let h = graph_with(codec.as_ref(), d, "");
    let before = h.store.last_commit();
    let v = view(&h);
    let goal = RGoal { pred: reach, args: vec![t(NA), Slot::Var(0)] };
    let cs = supplied(codec.as_ref(), REACH, &names());
    assert!(rule_base(&v, codec.as_ref(), goal.clause()).unwrap().clauses.is_empty());
    let rb = rule_base_with(&v, codec.as_ref(), goal.clause(), &cs).unwrap();
    assert_eq!(rb.clauses.len(), 2);
    let sol = datalog()
        .solve(&rb, &goal, Scope::Ctx(TEAM42), &v, &BudgetMeter::new(RunOptions::default().budget()), &CancelToken::new())
        .unwrap();
    assert_eq!(sol.outcome, Outcome::Complete);
    let mut got: Vec<Term> = sol.answers.iter().map(|a| a[1].clone()).collect();
    got.sort();
    let mut want = vec![r(NB), r(NC)];
    want.sort();
    assert_eq!(got, want);
    assert_eq!(h.store.last_commit(), before);
}

// Persons alice and bob; `q X :- entry X.` with `entry X :- el X _ person_t.`
// supplied, then the same query with the clause committed and none supplied.
// @tg: verifies:: [[openspec:query#Runs with a supplied rule base#Entry predicate in supplied clauses]] {level: integration}
// @tg: verifies:: [[openspec:reasoning#Solves over supplied clauses#Supplied equals stored]] {level: integration}
#[test]
fn entry_predicate_in_supplied_clauses() {
    let codec = codec();
    let mut ns = names();
    ns.push(NameEntry { symbol: SmolStr::new("person_t"), target: PERSON, declared_type: p::TYPE });
    let text = "entry X :- el X _ person_t.";
    let cs = supplied(codec.as_ref(), text, &ns);
    let entry = cs[0].clause.pred;
    let h = graph_with(codec.as_ref(), vec![at(ALICE, p::ROOT, PERSON), at(BOB, p::ROOT, PERSON)], "");
    let before = h.store.last_commit();
    let q = Query { answer: vec![0], body: vec![call(entry, vec![Slot::Var(0)])] };
    let o = opts(with_supplied(reasoning(codec.clone(), datalog()), cs));
    let v = view(&h);
    let (a, out) = answers_with_calls(&v, Scope::All, &vec![], &q, o).unwrap();
    assert_eq!(out, Outcome::Complete);
    assert_eq!(a, sorted(vec![vec![(0, r(ALICE))], vec![(0, r(BOB))]]));
    assert_eq!(h.store.last_commit(), before);
    // without supplied clauses the predicate has no clause
    let (none, _) = answers_with_calls(&v, Scope::All, &vec![], &q, opts(reasoning(codec.clone(), datalog())))
        .map_or((vec![], Outcome::Complete), |x| x);
    assert!(none.is_empty());
    // the same clause committed, none supplied: the same answers
    let (prog, locals, _) = codec.parse(text, &ns, LIB).unwrap();
    let ops: Vec<Op> = codec.encode(LIB, &prog, &locals).unwrap().into_iter().map(Op::Assert).collect();
    h.commit(&ops, 4).unwrap();
    let v = view(&h);
    let (stored, out) = answers_with_calls(&v, Scope::All, &vec![], &q, opts(reasoning(codec, datalog()))).unwrap();
    assert_eq!(out, Outcome::Complete);
    assert_eq!(stored, a);
}

/* ---------- Rules and facts are read from one view (task 8.2) ---------- */

/// `reach a Y` solved on Datalog over the view as of `tx`, the rule base
/// collected from that view: the sorted Y.
fn reach_from_a(h: &Harness<MemStore>, codec: &dyn Codec, reach: Id, tx: Timestamp) -> Vec<Term> {
    let v = h.store.view(AsOf::Tx(tx)).unwrap();
    let goal = RGoal { pred: reach, args: vec![t(NA), Slot::Var(0)] };
    let rb = rule_base(&v, codec, goal.clause()).unwrap();
    let sol = datalog()
        .solve(&rb, &goal, Scope::All, &v, &BudgetMeter::new(RunOptions::default().budget()), &CancelToken::new())
        .unwrap();
    assert_eq!(sol.outcome, Outcome::Complete);
    let mut ys: Vec<Term> = sol.answers.iter().map(|a| a[1].clone()).collect();
    ys.sort();
    ys
}

/// depends_on a b and b c at 2, the base clause of `reach` at 3, its
/// recursive clause at 4 (its own program), retracted at 5.
fn retracted_rule_graph(codec: &dyn Codec) -> (Harness<MemStore>, Timestamp, Timestamp) {
    let d = vec![
        at(NA, p::ROOT, p::NODE),
        at(NB, p::ROOT, p::NODE),
        at(NC, p::ROOT, p::NODE),
        ln(71140, p::ROOT, DEP, NA, r(NB)),
        ln(71141, p::ROOT, DEP, NB, r(NC)),
    ];
    let h = graph_with(codec, d, "reach X Y :- depends_on X Y.");
    let rec = rules(codec, "reach X Z :- depends_on X Y, reach Y Z.");
    let root = rec
        .iter()
        .find_map(|op| match op {
            Op::Assert(e) if e.ty == metastrudel_core::vocab::Q_PROGRAM => Some(e.id),
            _ => None,
        })
        .expect("a q:Program root");
    let t1 = h.commit(&rec, 4).unwrap().tx;
    let v = h.store.view(AsOf::Tx(t1)).unwrap();
    let delta = codec.retract_program(LIB, root, &metastrudel_codec::load_home(&v, LIB).unwrap()).unwrap();
    let t2 = h.commit(&delta, 5).unwrap().tx;
    (h, t1, t2)
}

// @tg: verifies:: [[openspec:reasoning#Rules and facts are read from one view#Past view uses past rules]] {level: integration}
#[test]
fn past_view_uses_past_rules() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let (h, t1, t2) = retracted_rule_graph(codec.as_ref());
    assert!(t1 < t2);
    // as of t1 the recursive clause is part of the rule base: a reaches c
    assert_eq!(reach_from_a(&h, codec.as_ref(), reach, t1), vec![r(NB), r(NC)]);
    // as of t2 it is retracted
    assert_eq!(reach_from_a(&h, codec.as_ref(), reach, t2), vec![r(NB)]);
}

// @tg: verifies:: [[openspec:reasoning#Rules and facts are read from one view#Later commit does not change answers]] {level: integration}
#[test]
fn later_commit_does_not_change_answers() {
    let codec = codec();
    let reach = pred(codec.as_ref(), "reach", 2);
    let (h, t1, _) = retracted_rule_graph(codec.as_ref());
    let before = reach_from_a(&h, codec.as_ref(), reach, t1);
    h.commit(&[at(Id(71150), p::ROOT, p::NODE), ln(71151, p::ROOT, DEP, NC, r(Id(71150)))], 6).unwrap();
    assert_eq!(reach_from_a(&h, codec.as_ref(), reach, t1), before);
}

/* ---------- Reasoning extends query semantics (task 8.2) ---------- */

// The two Matches `el X _ person_t, depends_on X Y` as the body of a clause
// solved on Datalog, and as the body of a query run by M3's executor.
// @tg: verifies:: [[openspec:reasoning#Reasoning extends query semantics#Match-only goal]] {level: integration}
#[test]
fn match_only_goal() {
    let codec = codec();
    let mut ns = names();
    ns.push(NameEntry { symbol: SmolStr::new("person_t"), target: PERSON, declared_type: p::TYPE });
    let d = vec![
        at(ALICE, p::ROOT, PERSON),
        at(BOB, p::ROOT, PERSON),
        at(NA, p::ROOT, p::NODE),
        ln(71160, p::ROOT, DEP, ALICE, r(NA)),
        ln(71161, p::ROOT, DEP, ALICE, r(BOB)),
        ln(71162, TEAM42, DEP, BOB, r(NA)),
        ln(71163, p::ROOT, DEP, NA, r(ALICE)),
    ];
    let h = graph_with(codec.as_ref(), d, "");
    let v = view(&h);
    let cs = supplied(codec.as_ref(), "p X Y :- el X _ person_t, depends_on X Y.", &ns);
    let goal = RGoal { pred: cs[0].clause.pred, args: vec![Slot::Var(0), Slot::Var(1)] };
    let rb = rule_base_with(&v, codec.as_ref(), goal.clause(), &cs).unwrap();
    let q = Query { answer: vec![0, 1], body: vec![person(X), lk(DEP, X, Y)] };
    for scope in [Scope::All, Scope::Ctx(TEAM42)] {
        let sol = datalog()
            .solve(&rb, &goal, scope, &v, &BudgetMeter::new(RunOptions::default().budget()), &CancelToken::new())
            .unwrap();
        let mut by_datalog: Vec<Answer> =
            sol.answers.iter().map(|a| vec![(0, a[0].clone()), (1, a[1].clone())]).collect();
        by_datalog.sort();
        let (by_query, o) = answers_with_calls(&v, scope, &vec![], &q, RunOptions::default()).unwrap();
        assert_eq!(o, Outcome::Complete);
        assert_eq!(by_datalog, sorted(by_query), "{scope:?}");
        assert!(!by_datalog.is_empty() || scope != Scope::All);
    }
}
