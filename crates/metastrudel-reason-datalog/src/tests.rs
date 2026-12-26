//! Unit tests of the Datalog reasoner (add-reasoning tasks 5.1, 5.3 and 5.5)
//! over hand-built views. Ids follow `Datalog.lean`'s examples where they exist.

use super::*;
use metastrudel_core::kernel::{self, Delta, Present};
use metastrudel_core::prelude as p;
use metastrudel_core::query::{
    CodecFailure, Hints, Local, MatchPat, NameEntry, Program, QueryGraph, Shape as QShape, Slot as QSlot,
};
use metastrudel_core::reason::{rule_base, Budget, ExtJudgment, Note, RClause};
use metastrudel_core::store::{IndexKey, Scan, Stats as ViewStats};
use metastrudel_core::vocab::{Q_CLAUSE, Q_PRED};
use metastrudel_core::{AsOf, Element, Interval, NewElement, ScanPattern, TyFilter, Value};
use metastrudel_types::{external_under_negation, ViewTyper};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/* ---------- a hand-built view ---------- */

/// Every Element visible; scans read a subject or type index, then check
/// the pattern with the kernel's `matches`. Optionally a scan fails, or
/// cancels a token, on its n-th call.
struct TestView {
    present: Present,
    by_subject: HashMap<Id, Vec<usize>>,
    by_type: HashMap<Id, Vec<usize>>,
    scans: AtomicUsize,
    fail_at: Option<usize>,
    cancel_at: Option<(usize, CancelToken)>,
}

impl TestView {
    fn new(extra: Vec<Element>) -> TestView {
        let mut es = p::prelude();
        es.extend(extra);
        let present = Present::new(es);
        let mut by_subject: HashMap<Id, Vec<usize>> = HashMap::new();
        let mut by_type: HashMap<Id, Vec<usize>> = HashMap::new();
        for (i, e) in present.elems.iter().enumerate() {
            by_type.entry(e.ty).or_default().push(i);
            if let Some(s) = e.subject() {
                by_subject.entry(s).or_default().push(i);
            }
        }
        TestView { present, by_subject, by_type, scans: AtomicUsize::new(0), fail_at: None, cancel_at: None }
    }
}

impl ViewStats for TestView {
    fn versions(&self) -> u64 {
        self.present.elems.len() as u64
    }
    fn estimate(&self, _: &ScanPattern) -> u64 {
        self.present.elems.len() as u64
    }
    fn distinct(&self, _: IndexKey) -> u64 {
        1
    }
}

impl ReadView for TestView {
    fn as_of(&self) -> AsOf {
        AsOf::Tx(0)
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self.present.find(id).cloned())
    }
    fn scan<'a>(&'a self, pat: &ScanPattern) -> Scan<'a> {
        let n = self.scans.fetch_add(1, Ordering::SeqCst) + 1;
        if self.fail_at == Some(n) {
            return Box::new(std::iter::once(Err(StoreError::Poisoned)));
        }
        if let Some((k, t)) = &self.cancel_at {
            if *k == n {
                t.cancel();
            }
        }
        let all: Vec<usize>;
        let cands: &[usize] = match (pat.subject, pat.ty) {
            (Some(s), _) => self.by_subject.get(&s).map_or(&[], |v| v.as_slice()),
            (None, Some(TyFilter::Exact(t))) => self.by_type.get(&t).map_or(&[], |v| v.as_slice()),
            _ => {
                all = (0..self.present.elems.len()).collect();
                &all
            }
        };
        let out: Vec<Element> = cands
            .iter()
            .map(|&i| &self.present.elems[i])
            .filter(|e| kernel::matches(&self.present, pat, e))
            .cloned()
            .collect();
        Box::new(out.into_iter().map(Ok))
    }
}

/* ---------- ids and builders ---------- */

const LIB: Id = Id(70200);
const DEPENDS_ON: Id = Id(70201);
const REACH: Id = Id(70202);
const P: Id = Id(70203);
const Q: Id = Id(70204);
const ALICE: Id = Id(70206);
const MOVE: Id = Id(70211);
const WIN: Id = Id(70212);
const TEAM42: Id = Id(70300);
const TEAM7: Id = Id(70301);
const PERSON: Id = Id(70302);
const EMPLOYEE: Id = Id(70303);
const MANAGER: Id = Id(70304);
const MANAGED: Id = Id(70305);
const UNMANAGED: Id = Id(70306);
const BOB: Id = Id(70307);
const NODE: Id = Id(70308);
const OTHER: Id = Id(70309);
const G: Id = Id(70310);
const L2: Id = Id(70311);
const STAFF: Id = Id(70312);
const ACTIVE_AGENT: Id = Id(70313);
const SUSPICIOUS: Id = Id(70317);
const EMAIL_T: Id = Id(70315);
const VALID_EMAIL: Id = Id(70316);

fn atom(id: Id, home: Id, ty: Id) -> Element {
    Element { id, home, ty, link: None, valid: Interval::ALWAYS, tx: Interval::ALWAYS }
}

fn link(id: Id, home: Id, ty: Id, s: Id, o: Term) -> Element {
    Element { id, home, ty, link: Some((s, o)), valid: Interval::ALWAYS, tx: Interval::ALWAYS }
}

fn ctx(id: Id) -> Element {
    atom(id, p::ROOT, p::CONTEXT)
}

fn ty(id: Id) -> Element {
    atom(id, p::ROOT, p::TYPE)
}

fn v(i: u32) -> QTerm {
    QTerm::Var(i)
}

fn k(x: Id) -> QTerm {
    QTerm::Const(x)
}

fn here() -> QTerm {
    k(builtin::HERE)
}

fn call(p: Id, args: Vec<QTerm>) -> QGoal {
    QGoal::Call(p, args)
}

fn cl(p: Id, args: Vec<QTerm>, body: Vec<QGoal>) -> Clause {
    Clause { pred: p, args, body }
}

fn slot(t: QTerm) -> QSlot {
    match t {
        QTerm::Var(i) => QSlot::Var(i),
        QTerm::Const(x) => QSlot::Const(x),
        QTerm::Val(v) => QSlot::Val(v),
        _ => unreachable!(),
    }
}

/// A link Match `type subject object`.
fn mlink(t: Id, s: QTerm, o: QTerm) -> QGoal {
    QGoal::Match(MatchPat {
        id: None,
        home: None,
        ty: Some(QSlot::Const(t)),
        subject: Some(slot(s)),
        object: Some(slot(o)),
        with_subtypes: false,
        shape: Some(QShape::Link),
    })
}

/// `el X _ T`: an Element with an id and a type slot (`None`: `_`).
fn el(x: QTerm, t: Option<QTerm>) -> QGoal {
    QGoal::Match(MatchPat {
        id: Some(slot(x)),
        home: None,
        ty: t.map(slot),
        subject: None,
        object: None,
        with_subtypes: false,
        shape: None,
    })
}

/// `of q.here X T`, what `t X` Calls for a type t.
fn of(x: QTerm, t: Id) -> QGoal {
    call(builtin::OF, vec![here(), x, k(t)])
}

fn not(b: Vec<QGoal>) -> QGoal {
    QGoal::Not(b)
}

fn eq(a: QTerm, b: QTerm) -> QGoal {
    call(builtin::EQ, vec![a, b])
}

fn within(m: QTerm, b: Vec<QGoal>) -> QGoal {
    QGoal::Within(slot(m), b)
}

fn goal(p: Id, args: Vec<Slot>) -> Goal {
    Goal { pred: p, args }
}

fn gv(i: u32) -> Slot {
    Slot::Var(i)
}

fn gr(x: Id) -> Slot {
    Slot::Term(Term::Ref(x))
}

fn rb(g: &Goal, cs: Vec<Clause>) -> RuleBase {
    RuleBase::from_clauses(g.clause(), cs.into_iter().map(|clause| RClause { home: LIB, clause }).collect())
}

/// `reach X Y :- depends_on X Y.` and `reach X Z :- reach X Y, depends_on Y Z.`
fn reach_clauses() -> Vec<Clause> {
    vec![
        cl(REACH, vec![v(0), v(1)], vec![mlink(DEPENDS_ON, v(0), v(1))]),
        cl(REACH, vec![v(0), v(1)], vec![call(REACH, vec![v(0), v(2)]), mlink(DEPENDS_ON, v(2), v(1))]),
    ]
}

fn reasoner() -> DatalogReasoner {
    DatalogReasoner::new(Arc::new(ViewTyper::new()))
}

fn big() -> Budget {
    Budget { steps: 100_000_000, ..Budget::default() }
}

fn run_with(
    r: &DatalogReasoner,
    rules: &RuleBase,
    g: &Goal,
    s: Scope,
    view: &TestView,
    b: Budget,
) -> Result<(Solutions, Stats), ReasonError> {
    r.solve_stats(rules, g, s, view, &BudgetMeter::new(b), &CancelToken::new())
}

fn run(rules: &RuleBase, g: &Goal, s: Scope, view: &TestView) -> (Solutions, Stats) {
    run_with(&reasoner(), rules, g, s, view, big()).expect("no reasoning error")
}

fn set(a: &[Vec<Term>]) -> HashSet<Vec<Term>> {
    a.iter().cloned().collect()
}

fn r(x: Id) -> Term {
    Term::Ref(x)
}

/// A chain of `n` `depends_on` Links homed in `home`, over the nodes `Id(1_000_000 + i)`.
fn chain(n: u128, home: Id) -> Vec<Element> {
    let node = |i: u128| Id(1_000_000 + i);
    let mut es: Vec<Element> = (0..=n).map(|i| atom(node(i), home, NODE)).collect();
    es.extend((0..n).map(|i| link(Id(2_000_000 + i), home, DEPENDS_ON, node(i), r(node(i + 1)))));
    es
}

/* ---------- 5.1: the engine ---------- */

// @tg: verifies:: [[openspec:reasoning#Semi-naive Datalog engine#Long chain]] {level: unit}
#[test]
fn long_chain() {
    let view = TestView::new([vec![ctx(TEAM42)], chain(1_000, TEAM42)].concat());
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let (sol, stats) = run(&rb(&g, reach_clauses()), &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(sol.outcome, Outcome::Complete);
    assert_eq!(sol.answers.len(), 500_500);
    assert_eq!(set(&sol.answers).len(), 500_500);
    // the firing counter: semi-naive joins each round only with the previous round's new facts
    assert!(stats.firings <= 500_500 + 1_000, "{} firings", stats.firings);
    assert_eq!(stats.evaluated, vec![(REACH, Scope::Ctx(TEAM42))]);
}

// @tg: verifies:: [[openspec:reasoning#Least-fixpoint semantics#Transitive closure]] {level: unit}
#[test]
fn transitive_closure() {
    let (a, b, c) = (Id(70400), Id(70401), Id(70402));
    let view = TestView::new(vec![
        ctx(TEAM42),
        link(Id(70410), TEAM42, DEPENDS_ON, a, r(b)),
        link(Id(70411), TEAM42, DEPENDS_ON, b, r(c)),
        link(Id(70412), TEAM42, DEPENDS_ON, c, r(a)),
    ]);
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let (sol, _) = run(&rb(&g, reach_clauses()), &g, Scope::Ctx(TEAM42), &view);
    let want: HashSet<Vec<Term>> =
        [a, b, c].iter().flat_map(|&x| [a, b, c].map(|y| vec![r(x), r(y)])).collect();
    assert_eq!((sol.outcome, set(&sol.answers)), (Outcome::Complete, want));
}

// @tg: verifies:: [[openspec:reasoning#Least-fixpoint semantics#Clause order does not matter]] {level: unit}
#[test]
fn clause_order_does_not_matter() {
    let view = TestView::new([vec![ctx(TEAM42)], chain(20, TEAM42)].concat());
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let mut cs = reach_clauses();
    let (one, _) = run(&rb(&g, cs.clone()), &g, Scope::Ctx(TEAM42), &view);
    cs.reverse();
    let (two, _) = run(&rb(&g, cs), &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(set(&one.answers), set(&two.answers));
    assert_eq!(one.answers.len(), 210);
}

// @tg: verifies:: [[openspec:reasoning#Rule sets read the caller's scope#Same call, two scopes]] {level: unit}
#[test]
fn same_call_two_scopes() {
    let (a, b) = (Id(70400), Id(70401));
    let view = TestView::new(vec![ctx(TEAM42), ctx(TEAM7), link(Id(70410), TEAM42, DEPENDS_ON, a, r(b))]);
    let g = goal(REACH, vec![gr(a), gv(0)]);
    let rules = rb(&g, reach_clauses());
    let (in42, _) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(in42.answers, vec![vec![r(a), r(b)]]);
    let (in7, _) = run(&rules, &g, Scope::Ctx(TEAM7), &view);
    assert_eq!((in7.outcome, in7.answers.len()), (Outcome::Complete, 0));
}

// @tg: verifies:: [[openspec:reasoning#Demand-driven evaluation#Undemanded scopes are not evaluated]] {level: unit}
#[test]
fn undemanded_scopes_are_not_evaluated() {
    let (a, b, c) = (Id(70400), Id(70401), Id(70402));
    let view = TestView::new(vec![
        ctx(TEAM42),
        ctx(TEAM7),
        link(Id(70410), TEAM42, DEPENDS_ON, a, r(b)),
        link(Id(70411), TEAM7, DEPENDS_ON, a, r(c)),
    ]);
    let g = goal(REACH, vec![gr(a), gv(0)]);
    let (sol, stats) = run(&rb(&g, reach_clauses()), &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(sol.answers, vec![vec![r(a), r(b)]]);
    assert_eq!(stats.evaluated, vec![(REACH, Scope::Ctx(TEAM42))]);
}

// @tg: verifies:: [[openspec:reasoning#Rule sets read the caller's scope#Members include Membership objects]] {level: unit}
#[test]
fn members_include_membership_objects() {
    let view = TestView::new(vec![
        ctx(TEAM42),
        ty(PERSON),
        atom(ALICE, p::ROOT, PERSON),
        link(Id(70410), TEAM42, p::MEMBERSHIP, TEAM42, r(ALICE)),
    ]);
    // `m X :- el X _ _.`
    let g = goal(P, vec![gv(0)]);
    let (sol, _) = run(&rb(&g, vec![cl(P, vec![v(0)], vec![el(v(0), None)])]), &g, Scope::Ctx(TEAM42), &view);
    assert!(set(&sol.answers).contains(&vec![r(ALICE)]), "{:?}", sol.answers);
    // the Membership Link itself is homed in team42; Root's other Elements are not members
    assert!(!set(&sol.answers).contains(&vec![r(PERSON)]));
}

// @tg: verifies:: [[openspec:reasoning#q.here in a clause is the scope of the Call#q.here in a Match slot in scope All]] {level: unit}
#[test]
fn here_in_a_match_slot_in_scope_all() {
    let view = TestView::new(vec![ctx(TEAM42), atom(ALICE, TEAM42, TEAM42)]);
    // `self X :- el X _ q.here.`
    let g = goal(P, vec![gv(0)]);
    let rules = rb(&g, vec![cl(P, vec![v(0)], vec![el(v(0), Some(here()))])]);
    let (sol, _) = run(&rules, &g, Scope::All, &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
    // in team42, `here` is team42
    let (sol, _) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(sol.answers, vec![vec![r(ALICE)]]);
}

/// The scope of a Call: `g X :- team42 |- staff X.` with `staff X :- el X _ _, person X.`
#[test]
fn here_in_a_clause_is_the_calls_scope() {
    let view = TestView::new(vec![
        ctx(TEAM42),
        ty(PERSON),
        atom(ALICE, TEAM42, PERSON),
        atom(BOB, p::ROOT, PERSON),
    ]);
    let g = goal(G, vec![gv(0)]);
    let rules = rb(
        &g,
        vec![
            cl(G, vec![v(0)], vec![within(k(TEAM42), vec![call(STAFF, vec![v(0)])])]),
            cl(STAFF, vec![v(0)], vec![el(v(0), None), of(v(0), PERSON)]),
        ],
    );
    let (sol, stats) = run(&rules, &g, Scope::All, &view);
    assert_eq!(sol.answers, vec![vec![r(ALICE)]]);
    assert!(stats.evaluated.contains(&(STAFF, Scope::Ctx(TEAM42))));
    assert!(!stats.evaluated.contains(&(STAFF, Scope::All)));
}

// @tg: verifies:: [[openspec:reasoning#Scoped goals in clauses#Scope bound to an atom]] {level: unit}
#[test]
fn scope_bound_to_an_atom() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON)]);
    // `p X :- M = alice, M |- (el X _ _).`
    let g = goal(P, vec![gv(0)]);
    let rules = rb(&g, vec![cl(P, vec![v(0)], vec![eq(v(1), k(ALICE)), within(v(1), vec![el(v(0), None)])])]);
    let (sol, _) = run(&rules, &g, Scope::All, &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
    // a scope that is not a Context has no answers
    let (sol, _) = run(&rules, &g, Scope::Ctx(ALICE), &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
}

// @tg: verifies:: [[openspec:reasoning#Scoped goals in clauses#Scoped goal inside a clause]] {level: unit}
#[test]
fn scoped_goal_inside_a_clause() {
    // Team binds Agent to Person in team42 and to Robot in team7 would need Bindings;
    // here `person` holds by declared type, and `el X _ _` keeps each scope's members.
    let view = TestView::new(vec![
        ctx(TEAM42),
        ctx(TEAM7),
        ty(PERSON),
        atom(ALICE, TEAM42, PERSON),
        atom(BOB, TEAM42, PERSON),
        link(Id(70410), TEAM7, p::MEMBERSHIP, TEAM7, r(ALICE)),
    ]);
    // `in_both X :- team42 |- (el X _ _, person X), team7 |- (el X _ _, person X).`
    let both = |m: Id| within(k(m), vec![el(v(0), None), of(v(0), PERSON)]);
    let g = goal(P, vec![gv(0)]);
    let (sol, _) = run(&rb(&g, vec![cl(P, vec![v(0)], vec![both(TEAM42), both(TEAM7)])]), &g, Scope::All, &view);
    assert_eq!(sol.answers, vec![vec![r(ALICE)]]);
}

fn manager_rules(g: &Goal) -> RuleBase {
    rb(
        g,
        vec![
            // `managed X :- manager X M.`
            cl(MANAGED, vec![v(0)], vec![mlink(MANAGER, v(0), v(1))]),
            // `unmanaged X :- person X, not (managed X).`
            cl(UNMANAGED, vec![v(0)], vec![of(v(0), PERSON), el(v(0), None), not(vec![call(MANAGED, vec![v(0)])])]),
        ],
    )
}

// @tg: verifies:: [[openspec:reasoning#Negation is scoped absence in rule sets#Absence in an open context]] {level: unit}
#[test]
fn absence_in_an_open_context() {
    let view = TestView::new(vec![ctx(TEAM7), ty(PERSON), atom(ALICE, TEAM7, PERSON), atom(BOB, TEAM7, PERSON),
        link(Id(70410), TEAM7, MANAGER, BOB, r(ALICE))]);
    let g = goal(UNMANAGED, vec![gv(0)]);
    let (sol, _) = run(&manager_rules(&g), &g, Scope::Ctx(TEAM7), &view);
    assert_eq!(sol.answers, vec![vec![r(ALICE)]]);
}

// @tg: verifies:: [[openspec:reasoning#Negation is scoped absence in rule sets#A link outside the scope does not count]] {level: unit}
#[test]
fn a_link_outside_the_scope_does_not_count() {
    let view = TestView::new(vec![
        ctx(TEAM7),
        ctx(TEAM42),
        ty(PERSON),
        atom(ALICE, TEAM7, PERSON),
        link(Id(70410), TEAM42, MANAGER, ALICE, r(BOB)),
    ]);
    let g = goal(UNMANAGED, vec![gv(0)]);
    let rules = manager_rules(&g);
    let (sol, _) = run(&rules, &g, Scope::Ctx(TEAM7), &view);
    assert_eq!(sol.answers, vec![vec![r(ALICE)]]);
    // in All the Link counts
    let (sol, _) = run(&rules, &g, Scope::All, &view);
    assert!(!set(&sol.answers).contains(&vec![r(ALICE)]));
}

// @tg: verifies:: [[openspec:reasoning#Derived typing predicate#Subtype counts]] {level: unit}
#[test]
fn subtype_counts() {
    let view = TestView::new(vec![
        ctx(TEAM42),
        ty(PERSON),
        ty(EMPLOYEE),
        link(Id(70410), p::ROOT, p::SUB_OF, EMPLOYEE, r(PERSON)),
        atom(ALICE, TEAM42, EMPLOYEE),
    ]);
    let g = goal(builtin::OF, vec![gr(builtin::HERE), gv(0), gr(PERSON)]);
    let (sol, _) = run(&rb(&g, vec![]), &g, Scope::Ctx(TEAM42), &view);
    // `q.here` in the goal is the solve's scope
    assert_eq!(sol.answers, vec![vec![r(TEAM42), r(ALICE), r(PERSON)]]);
}

/// A Typer that counts its calls per (Context, Term, type).
struct Counting(ViewTyper, Mutex<HashMap<(Id, Term, Id), u32>>);

impl Typer for Counting {
    fn typed(&self, view: &(dyn ReadView + Sync), c: Id, t: &Term, ty: Id, ext: ExtJudgment) -> Result<bool, StoreError> {
        assert_eq!(ext, ExtJudgment::HoldsNone);
        *self.1.lock().unwrap().entry((c, t.clone(), ty)).or_default() += 1;
        self.0.typed(view, c, t, ty, ext)
    }
}

#[test]
fn typer_is_called_at_most_once_per_scope_element_and_type() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON), atom(BOB, TEAM42, PERSON)]);
    let typer = Arc::new(Counting(ViewTyper::new(), Mutex::new(HashMap::new())));
    let rsn = DatalogReasoner::new(typer.clone());
    // `p X :- el X _ _, person X, person X.` and `q X :- p X, person X.`
    let g = goal(Q, vec![gv(0)]);
    let rules = rb(
        &g,
        vec![
            cl(P, vec![v(0)], vec![el(v(0), None), of(v(0), PERSON), of(v(0), PERSON)]),
            cl(Q, vec![v(0)], vec![call(P, vec![v(0)]), of(v(0), PERSON)]),
        ],
    );
    let (sol, stats) = run_with(&rsn, &rules, &g, Scope::Ctx(TEAM42), &view, big()).unwrap();
    assert_eq!(set(&sol.answers), set(&[vec![r(ALICE)], vec![r(BOB)]]));
    let calls = typer.1.lock().unwrap();
    assert!(calls.values().all(|&n| n == 1), "{calls:?}");
    assert_eq!(stats.typer_calls, calls.len() as u64);
}

// @tg: verifies:: [[openspec:reasoning#Equality binds in clauses#Equality binds]] {level: unit}
#[test]
fn equality_binds_and_comparisons_use_cmp() {
    let view = TestView::new(vec![ctx(TEAM42)]);
    // `p X :- X = alice, not (q X).`
    let g = goal(P, vec![gv(0)]);
    let (sol, _) = run(&rb(&g, vec![cl(P, vec![v(0)], vec![eq(v(0), k(ALICE)), not(vec![call(Q, vec![v(0)])])])]), &g, Scope::All, &view);
    assert_eq!(sol.answers, vec![vec![r(ALICE)]]);
    // `<` through M3's cmp: Dec by value, false across Primitives
    let lt = |a: Value, b: Value| {
        let g = goal(P, vec![]);
        let rules = rb(&g, vec![cl(P, vec![], vec![call(builtin::LT, vec![QTerm::Val(a), QTerm::Val(b)])])]);
        run(&rules, &g, Scope::All, &view).0.answers.len() == 1
    };
    assert!(lt(Value::dec(15, 1), Value::dec(10, 0)));
    assert!(!lt(Value::Int(5), Value::dec(10, 1)));
    assert!(lt(Value::Int(1), Value::Int(2)) && !lt(Value::Int(2), Value::Int(2)));
}

/* ---------- 5.3: budgets, the answer limit and cancellation ---------- */

// @tg: verifies:: [[openspec:reasoning#Budget steps#Step limit on Datalog]] {level: unit}
#[test]
fn step_limit_on_datalog() {
    // 316 Links: 50,086 reach tuples
    let view = TestView::new([vec![ctx(TEAM42)], chain(316, TEAM42)].concat());
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let rules = rb(&g, reach_clauses());
    let (full, _) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert!(full.answers.len() >= 50_000);
    let b = Budget { steps: 10_000, ..Budget::default() };
    let (sol, _) = run_with(&reasoner(), &rules, &g, Scope::Ctx(TEAM42), &view, b).unwrap();
    assert_eq!((sol.outcome, sol.steps_used, sol.answers.len()), (Outcome::Exhausted, 10_000, 0));
}

// @tg: verifies:: [[openspec:reasoning#Budget steps#Scans count as steps]] {level: unit}
#[test]
fn scans_count_as_steps() {
    let mut es = vec![ty(PERSON), ty(OTHER)];
    es.extend((0..20_000u128).map(|i| atom(Id(1_000_000 + i), p::ROOT, PERSON)));
    let view = TestView::new(es);
    // `p X :- el X _ Person _ _, not (q X).` with `q X :- el X _ Other.`
    let g = goal(P, vec![gv(0)]);
    let rules = rb(
        &g,
        vec![
            cl(P, vec![v(0)], vec![el(v(0), Some(k(PERSON))), not(vec![call(Q, vec![v(0)])])]),
            cl(Q, vec![v(0)], vec![el(v(0), Some(k(OTHER)))]),
        ],
    );
    let b = Budget { steps: 10_000, ..Budget::default() };
    let (sol, stats) = run_with(&reasoner(), &rules, &g, Scope::All, &view, b).unwrap();
    assert_eq!((sol.outcome, sol.steps_used, sol.answers.len()), (Outcome::Exhausted, 10_000, 0));
    assert_eq!(stats.firings, 0);
}

// @tg: verifies:: [[openspec:reasoning#Solve outcomes#Answer limit]] {level: unit}
#[test]
fn answer_limit() {
    let mut es = vec![ty(PERSON)];
    es.extend((0..100u128).map(|i| atom(Id(1_000_000 + i), p::ROOT, PERSON)));
    let view = TestView::new(es);
    let g = goal(P, vec![gv(0)]);
    let rules = rb(&g, vec![cl(P, vec![v(0)], vec![el(v(0), Some(k(PERSON)))])]);
    let (all, _) = run(&rules, &g, Scope::All, &view);
    assert_eq!((all.outcome.clone(), all.answers.len()), (Outcome::Complete, 100));
    let b = Budget { max_answers: Some(10), ..big() };
    let (sol, _) = run_with(&reasoner(), &rules, &g, Scope::All, &view, b).unwrap();
    assert_eq!((sol.outcome, sol.answers.len(), set(&sol.answers).len()), (Outcome::Truncated, 10, 10));
    assert!(set(&sol.answers).is_subset(&set(&all.answers)));
}

#[test]
fn steps_are_versions_firings_and_typer_calls() {
    let view = TestView::new([vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON)], chain(30, TEAM42)].concat());
    let g = goal(P, vec![gv(0), gv(1)]);
    let mut cs = reach_clauses();
    // `p X Y :- reach X Y, el X _ _, person X` (no node is a person: typing work, no answer)
    cs.push(cl(P, vec![v(0), v(1)], vec![call(REACH, vec![v(0), v(1)]), el(v(0), None), of(v(0), PERSON)]));
    let meter = BudgetMeter::new(big());
    assert!(meter.try_steps(5));
    let (sol, stats) = reasoner().solve_stats(&rb(&g, cs), &g, Scope::Ctx(TEAM42), &view, &meter, &CancelToken::new()).unwrap();
    assert_eq!(sol.outcome, Outcome::Complete);
    assert!(stats.typer_calls > 0 && stats.firings > 0);
    // a solve reports its own steps, on a meter it shares
    assert_eq!(sol.steps_used, meter.steps_used() - 5);
    assert_eq!(sol.steps_used, meter.versions_used() + stats.firings + stats.typer_calls);
}

#[test]
fn version_limit_and_deadline_exhaust() {
    let view = TestView::new([vec![ctx(TEAM42)], chain(50, TEAM42)].concat());
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let rules = rb(&g, reach_clauses());
    let b = Budget { max_versions: 20, ..big() };
    let (sol, _) = run_with(&reasoner(), &rules, &g, Scope::Ctx(TEAM42), &view, b).unwrap();
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Exhausted, 0));
    let b = Budget { deadline: Some(Instant::now() - Duration::from_millis(1)), ..big() };
    let (sol, _) = run_with(&reasoner(), &rules, &g, Scope::Ctx(TEAM42), &view, b).unwrap();
    assert_eq!((sol.outcome, sol.answers.len(), sol.steps_used), (Outcome::Exhausted, 0, 0));
}

#[test]
fn cancellation() {
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let mut view = TestView::new([vec![ctx(TEAM42)], chain(200, TEAM42)].concat());
    let rules = rb(&g, reach_clauses());
    // a token cancelled before the solve
    let t = CancelToken::new();
    t.cancel();
    let (sol, _) = reasoner().solve_stats(&rules, &g, Scope::Ctx(TEAM42), &view, &BudgetMeter::new(big()), &t).unwrap();
    assert_eq!((sol.outcome, sol.answers.len(), sol.steps_used), (Outcome::Cancelled, 0, 0));
    // cancelled while it runs (on its 3rd scan): seen within 1,024 versions
    let t = CancelToken::new();
    view.cancel_at = Some((3, t.clone()));
    let meter = BudgetMeter::new(big());
    let (sol, _) = reasoner().solve_stats(&rules, &g, Scope::Ctx(TEAM42), &view, &meter, &t).unwrap();
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Cancelled, 0));
    assert!(meter.versions_used() < 300 + 1_024, "{}", meter.versions_used());
}

#[test]
fn a_store_fault_fails_with_no_answers() {
    let mut view = TestView::new([vec![ctx(TEAM42)], chain(20, TEAM42)].concat());
    view.fail_at = Some(5);
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let (sol, _) = run(&rb(&g, reach_clauses()), &g, Scope::Ctx(TEAM42), &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Failed(StoreError::Poisoned), 0));
}

/* ---------- 5.5: errors and router notes ---------- */

// @tg: verifies:: [[openspec:reasoning#Reasoning errors#Unknown predicate]] {level: unit}
#[test]
fn unknown_predicate() {
    let view = TestView::new(vec![]);
    let g = goal(Id(79999), vec![gv(0)]);
    assert_eq!(run_with(&reasoner(), &rb(&g, reach_clauses()), &g, Scope::All, &view, big()), Err(ReasonError::UnknownPredicate(Id(79999))));
}

// @tg: verifies:: [[openspec:reasoning#Reasoning errors]] {level: unit}
#[test]
fn arity() {
    let view = TestView::new(vec![]);
    let g = goal(REACH, vec![gv(0)]);
    let e = run_with(&reasoner(), &rb(&g, reach_clauses()), &g, Scope::All, &view, big()).unwrap_err();
    assert_eq!(e, ReasonError::Arity { pred: REACH, expected: 2, got: 1 });
    assert_eq!(e.kind(), "arity");
    let g = goal(builtin::OF, vec![gv(0), gv(1)]);
    assert_eq!(
        run_with(&reasoner(), &rb(&g, vec![]), &g, Scope::All, &view, big()),
        Err(ReasonError::Arity { pred: builtin::OF, expected: 3, got: 2 })
    );
}

/// `emailG` of `Datalog/Tests.lean`: Email refines Str with `External(validEmail)`.
fn email_view() -> TestView {
    TestView::new(vec![
        ctx(TEAM42),
        ty(EMAIL_T),
        ty(VALID_EMAIL),
        link(Id(70340), p::ROOT, p::REFINES, EMAIL_T, r(metastrudel_types::typed::STR)),
        link(Id(70341), p::ROOT, metastrudel_types::typed::EXT_LINK_TYPE, EMAIL_T, r(VALID_EMAIL)),
    ])
}

// @tg: verifies:: [[openspec:reasoning#Reasoning errors]] {level: unit}
// @tg: verifies:: [[openspec:reasoning#External refinements under negation are refused#External refinement under negation is refused]] {level: unit}
// @tg: verifies:: [[openspec:frontends#Classes with External refinements#External class under absence is refused]] {level: unit}
#[test]
fn external_under_negation_is_refused() {
    let view = email_view();
    // `suspicious X :- str X, not (email X).`
    let g = goal(SUSPICIOUS, vec![gv(0)]);
    let rules = rb(
        &g,
        vec![cl(SUSPICIOUS, vec![v(0)], vec![of(v(0), metastrudel_types::typed::STR), not(vec![of(v(0), EMAIL_T)])])],
    );
    let rsn = reasoner().with_ext_check(Arc::new(|rb: &RuleBase, v: &dyn ReadView| external_under_negation(rb, v)));
    let e = run_with(&rsn, &rules, &g, Scope::Ctx(TEAM42), &view, big()).unwrap_err();
    assert_eq!(e, ReasonError::ExternalUnderNegation { pred: SUSPICIOUS, ty: EMAIL_T });
    assert_eq!(e.kind(), "external-under-negation");
    // `of` alone fails closed on the External refinement and holds for Str
    let email = Term::Val(Value::str("a@b.c"));
    let ask = |t: Id| {
        let g = goal(builtin::OF, vec![gr(builtin::HERE), Slot::Term(email.clone()), gr(t)]);
        run_with(&rsn, &rb(&g, vec![]), &g, Scope::Ctx(TEAM42), &view, big()).unwrap().0.answers.len()
    };
    assert_eq!((ask(EMAIL_T), ask(metastrudel_types::typed::STR)), (0, 1));
}

/// The Datalog reasoner runs no lean-elpi SCC: it refuses with `engine`,
/// naming the SCC, and never answers for it.
// @tg: verifies:: [[openspec:reasoning#Reasoning errors]] {level: unit}
#[test]
fn engine_for_an_scc_routed_to_lean_elpi() {
    let view = TestView::new(vec![]);
    // `win X :- move X Y, not (win Y).`
    let g = goal(WIN, vec![gv(0)]);
    let rules = rb(&g, vec![cl(WIN, vec![v(0)], vec![mlink(MOVE, v(0), v(1)), not(vec![call(WIN, vec![v(1)])])])]);
    match run_with(&reasoner(), &rules, &g, Scope::All, &view, big()) {
        Err(e @ ReasonError::Engine(_)) => {
            assert_eq!(e.kind(), "engine");
            assert!(e.to_string().contains("lean-elpi") && e.to_string().contains(&format!("{WIN:?}")), "{e}");
        }
        other => panic!("{other:?}"),
    }
    // the router's note on it is `not-stratified`
    assert_eq!(notes(&rules), vec![Note::NotStratified(vec![WIN])]);
}

/* ---------- rule bases read through a codec: router notes ---------- */

/// A codec over a fixed table of (home, pred, clause element, clause).
struct TableCodec(Vec<(Id, Id, Id, Clause)>);

impl metastrudel_core::query::Codec for TableCodec {
    fn parse(&self, _: &str, _: &[NameEntry], _: Id) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        unimplemented!()
    }
    fn print(&self, _: &Program, _: &[NameEntry], _: Id, _: &[Local], _: &[Option<String>]) -> Result<String, CodecFailure> {
        unimplemented!()
    }
    fn encode(&self, _: Id, _: &Program, _: &[Local]) -> Result<Vec<NewElement>, CodecFailure> {
        unimplemented!()
    }
    fn decode(&self, _: &QueryGraph) -> Result<(Program, Vec<Local>), CodecFailure> {
        unimplemented!()
    }
    fn clauses_of(&self, home: Id, pred: Id, elements: &[Element]) -> Result<Vec<Clause>, CodecFailure> {
        Ok(self
            .0
            .iter()
            .filter(|(h, p, id, _)| *h == home && *p == pred && elements.iter().any(|e| e.id == *id && e.ty == Q_CLAUSE))
            .map(|(_, _, _, c)| c.clone())
            .collect())
    }
    fn clause_heads(&self, home: Id, elements: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure> {
        let mut out: Vec<(Id, Id)> = self
            .0
            .iter()
            .filter(|(h, _, id, _)| *h == home && elements.iter().any(|e| e.id == *id && e.ty == Q_CLAUSE))
            .map(|(_, p, id, _)| (*id, *p))
            .collect();
        out.sort();
        Ok(out)
    }
    fn retract_program(&self, _: Id, _: Id, _: &[Element]) -> Result<Delta, CodecFailure> {
        unimplemented!()
    }
}

// @tg: verifies:: [[openspec:reasoning#Typing clauses do not extend the typing predicate#Typing clause is not collected]] {level: unit}
#[test]
fn typing_clause_is_not_collected_and_foreign_clauses_are_noted() {
    let (c1, c2, c3) = (Id(70501), Id(70502), Id(70503));
    let view = TestView::new(vec![
        ctx(TEAM42),
        ty(PERSON),
        ty(ACTIVE_AGENT),
        atom(ALICE, TEAM42, PERSON),
        atom(BOB, TEAM42, ACTIVE_AGENT),
        atom(LIB, p::ROOT, p::CONTEXT),
        atom(L2, p::ROOT, p::CONTEXT),
        atom(STAFF, LIB, Q_PRED),
        atom(c1, LIB, Q_CLAUSE),
        atom(c2, LIB, Q_CLAUSE),
        atom(c3, L2, Q_CLAUSE),
    ]);
    // `staff X :- active_agent X.` in L; a typing clause `of S X active_agent :- el X _ Person.`
    // in L; and `staff X :- el X _ Person.` in L2
    let staff = cl(STAFF, vec![v(0)], vec![of(v(0), ACTIVE_AGENT)]);
    let typing = cl(builtin::OF, vec![v(1), v(0), k(ACTIVE_AGENT)], vec![el(v(0), Some(k(PERSON)))]);
    let foreign = cl(STAFF, vec![v(0)], vec![el(v(0), Some(k(PERSON)))]);
    let codec = TableCodec(vec![(LIB, STAFF, c1, staff.clone()), (LIB, builtin::OF, c2, typing), (L2, STAFF, c3, foreign)]);
    let g = goal(STAFF, vec![gv(0)]);
    let rules = rule_base(&view, &codec, g.clause()).unwrap();
    assert_eq!(rules.clauses, vec![RClause { home: LIB, clause: staff }]);
    let (sol, _) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!((sol.outcome, sol.answers), (Outcome::Complete, vec![vec![r(BOB)]]));
    assert!(sol.notes.contains(&Note::TypingClauseIgnored { home: LIB, clause: c2 }));
    assert!(sol.notes.contains(&Note::ForeignClause { home: L2, pred: STAFF, clause: c3 }));
    let names: HashSet<&str> = sol.notes.iter().map(Note::name).collect();
    assert_eq!(names, HashSet::from(["typing-clause-ignored", "foreign-clause"]));
    assert_eq!(sol.routes, vec![(vec![builtin::OF], Route::Datalog), (vec![STAFF], Route::Datalog)]);
}

/* ---------- 8.2: answers stay in the active domain ---------- */

// The rule base's only Value constant is Int 1; the view stores Str "x" and
// Int 2. Equality, Matches, recursion and `of` (which enumerates the active
// domain for an unbound element) bring in no other Value.
// @tg: verifies:: [[openspec:reasoning#Answers stay in the active domain#No new values]] {level: unit}
#[test]
fn no_new_values() {
    let view = TestView::new(vec![
        ctx(TEAM42),
        ty(PERSON),
        atom(ALICE, TEAM42, PERSON),
        link(Id(70400), TEAM42, DEPENDS_ON, ALICE, Term::Val(Value::Str("x".into()))),
        link(Id(70401), TEAM42, DEPENDS_ON, ALICE, Term::Val(Value::Int(2))),
    ]);
    let g = goal(P, vec![gv(0)]);
    let one = QTerm::Val(Value::Int(1));
    let rules = rb(
        &g,
        vec![
            cl(P, vec![v(0)], vec![eq(v(0), one)]),
            cl(P, vec![v(0)], vec![mlink(DEPENDS_ON, v(1), v(0))]),
            cl(P, vec![v(0)], vec![call(P, vec![v(1)]), eq(v(0), v(1))]),
            cl(P, vec![v(0)], vec![of(v(0), PERSON)]),
        ],
    );
    let allowed: HashSet<Value> = [Value::Int(1), Value::Str("x".into()), Value::Int(2)].into_iter().collect();
    for s in [Scope::All, Scope::Ctx(TEAM42)] {
        let (sol, _) = run(&rules, &g, s, &view);
        assert_eq!(sol.outcome, Outcome::Complete);
        let vals: HashSet<Value> = sol
            .answers
            .iter()
            .flatten()
            .filter_map(|t| match t {
                Term::Val(x) => Some(x.clone()),
                _ => None,
            })
            .collect();
        assert!(vals.is_subset(&allowed), "{vals:?}");
        assert_eq!(vals, allowed, "every stored Value and the constant are reached in {s:?}");
    }
}

/* ---------- 5.4 (part): kill surviving engine mutants ---------- */

// kills goal_clause: +→* (line 57), +=→-=/*= (line 66), -→+// (line 67)
#[test]
fn goal_clause_any_slot_gets_fresh_variable() {
    // With Var(5), next = 5+1 = 6; Slot::Any must map to Var(6), not Var(5).
    let g = Goal { pred: P, args: vec![Slot::Var(5), Slot::Any] };
    let c = goal_clause(&g);
    assert_eq!(c.args.len(), 2);
    assert_eq!(c.args[0], QTerm::Var(5));
    match &c.args[1] {
        QTerm::Var(n) => assert!(*n != 5, "Any-slot Var({n}) collides with existing Var(5)"),
        other => panic!("Any slot must be a Var, got {other:?}"),
    }
    // Var(5) in the Call body must also differ from the Any slot var
    let QGoal::Call(_, ref call_args) = c.body[0] else { panic!("body must be a Call") };
    assert_eq!(call_args[0], QTerm::Var(5));
    assert_ne!(call_args[0], call_args[1], "goal Call args must be distinct");
}

// kills is_context→Ok(true) and is_context_scope→Ok(true)
// (of in a non-Context scope must return 0 answers)
#[test]
fn of_in_non_context_scope_gives_no_answers() {
    // ALICE has type PERSON but is NOT a Context element.
    let view = TestView::new(vec![ty(PERSON), atom(ALICE, p::ROOT, PERSON)]);
    let g = goal(builtin::OF, vec![gr(builtin::HERE), gv(0), gr(PERSON)]);
    let (sol, _) = run(&rb(&g, vec![]), &g, Scope::Ctx(ALICE), &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
}

// kills the guard self.is_context_scope(s2)?→true in ELit::Scoped (~609)
#[test]
fn within_non_context_gives_no_answers() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON)]);
    // `g X :- within(alice, el X _ _).`  alice is NOT a context
    let g = goal(G, vec![gv(0)]);
    let (sol, _) = run(
        &rb(&g, vec![cl(G, vec![v(0)], vec![within(k(ALICE), vec![el(v(0), None)])])]),
        &g,
        Scope::All,
        &view,
    );
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
}

const DERIVED_CTX: Id = Id(70320);
const X_CTX: Id = Id(70321);

// kills supers loop: i<→==, i<→>, delete !seen.contains,
// delete `ty` field and delete `subject` field in supers ScanPattern
#[test]
fn is_context_true_for_subtype_of_context() {
    // DERIVED_CTX sub_of CONTEXT; X_CTX has type DERIVED_CTX.
    // X_CTX must be a valid context scope (supers must traverse one hop).
    let view = TestView::new(vec![
        ty(DERIVED_CTX),
        link(Id(70322), p::ROOT, p::SUB_OF, DERIVED_CTX, r(p::CONTEXT)),
        atom(X_CTX, p::ROOT, DERIVED_CTX),
        ty(PERSON),
        atom(ALICE, X_CTX, PERSON),
    ]);
    let g = goal(P, vec![gv(0)]);
    let (sol, _) = run(
        &rb(&g, vec![cl(P, vec![v(0)], vec![el(v(0), None)])]),
        &g,
        Scope::Ctx(X_CTX),
        &view,
    );
    assert_eq!(sol.outcome, Outcome::Complete);
    assert!(sol.answers.contains(&vec![r(ALICE)]), "subtype-of-context scope must work, got {:?}", sol.answers);
}

// kills member: delete `subject` field (Membership from another context would wrongly match)
#[test]
fn id_bound_match_excludes_element_from_other_context() {
    let view = TestView::new(vec![
        ctx(TEAM42), ctx(TEAM7), ty(PERSON),
        atom(ALICE, p::ROOT, PERSON),
        link(Id(70323), TEAM7, p::MEMBERSHIP, TEAM7, r(ALICE)),
    ]);
    // `p :- el alice _ _.` with ALICE bound → member check; ALICE is not in TEAM42
    let g = goal(P, vec![]);
    let (sol, _) = run(
        &rb(&g, vec![cl(P, vec![], vec![el(k(ALICE), None)])]),
        &g,
        Scope::Ctx(TEAM42),
        &view,
    );
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
}

// kills member: delete `ty` field (non-Membership link must not grant membership)
#[test]
fn non_membership_link_does_not_grant_membership() {
    let view = TestView::new(vec![
        ctx(TEAM42), ty(PERSON),
        atom(ALICE, p::ROOT, PERSON),
        link(Id(70324), TEAM42, DEPENDS_ON, TEAM42, r(ALICE)),
    ]);
    let g = goal(P, vec![]);
    let (sol, _) = run(
        &rb(&g, vec![cl(P, vec![], vec![el(k(ALICE), None)])]),
        &g,
        Scope::Ctx(TEAM42),
        &view,
    );
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
}

// kills ELit::Scoped delete arm Some(Term::Ref(x)) (~603):
// within(var bound to context, body) must execute the body.
#[test]
fn within_variable_bound_to_context_executes_body() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON)]);
    // `g X :- M = team42, within(M, el X _ _).`  M is a Var bound to a Ref
    let g = goal(G, vec![gv(0)]);
    let (sol, _) = run(
        &rb(&g, vec![cl(G, vec![v(0)], vec![eq(v(1), k(TEAM42)), within(v(1), vec![el(v(0), None)])])]),
        &g,
        Scope::All,
        &view,
    );
    assert!(sol.answers.contains(&vec![r(ALICE)]), "within(var=team42) must find ALICE, got {:?}", sol.answers);
}

// kills cmp_lit: delete arm (CmpOp::Eq, DTerm::Var(w)) on the lhs (Some(x), None) branch
#[test]
fn eq_with_constant_on_left_binds_variable() {
    let view = TestView::new(vec![ctx(TEAM42)]);
    // `p X :- alice = X.`  constant on left, unbound variable on right
    let g = goal(P, vec![gv(0)]);
    let (sol, _) = run(
        &rb(&g, vec![cl(P, vec![v(0)], vec![eq(k(ALICE), v(0))])]),
        &g,
        Scope::All,
        &view,
    );
    assert_eq!(sol.answers, vec![vec![r(ALICE)]], "eq(const, var) must bind the variable");
}

/* ---------- 5.4 (rest): the survivors of the second mutants run ---------- */

use metastrudel_core::reason::{CHECK_EVERY_STEPS, CHECK_EVERY_VERSIONS};

/// A pattern for `mel`: all slots empty, filled by the caller.
fn pat(id: Option<QTerm>, t: Option<QTerm>, with_subtypes: bool) -> MatchPat {
    MatchPat {
        id: id.map(slot),
        home: None,
        ty: t.map(slot),
        subject: None,
        object: None,
        with_subtypes,
        shape: None,
    }
}

/// Whether the goal-less rule `p :- <m>` holds in scope All over `view`.
fn holds(view: &TestView, m: MatchPat) -> bool {
    let g = goal(P, vec![]);
    let rules = rb(&g, vec![cl(P, vec![], vec![QGoal::Match(m)])]);
    let (sol, _) = run(&rules, &g, Scope::All, view);
    assert_eq!(sol.outcome, Outcome::Complete);
    !sol.answers.is_empty()
}

// kills goal_clause 66:22 `+=`, 67:33 `-`: the fresh variables are exactly the next free ones
#[test]
fn goal_clause_fresh_variables_are_the_next_free_ones() {
    let g = Goal { pred: P, args: vec![Slot::Var(5), Slot::Any, Slot::Any, Slot::Var(2)] };
    let c = goal_clause(&g);
    assert_eq!(c.args, vec![QTerm::Var(5), QTerm::Var(6), QTerm::Var(7), QTerm::Var(2)]);
    let none = Goal { pred: P, args: vec![Slot::Any] };
    assert_eq!(goal_clause(&none).args, vec![QTerm::Var(0)]);
}

// kills compile 98:33 `&&`→`||`: only a Call of the clause's own SCC is an occurrence, so a
// Call of a lower SCC adds no semi-naive pass (the firing count is exact: 4 for `ok`, then 3 + 2 + 1)
#[test]
fn a_call_of_a_lower_scc_adds_no_pass() {
    let view = TestView::new([vec![ctx(TEAM42)], chain(3, TEAM42)].concat());
    let g = goal(REACH, vec![gv(0), gv(1)]);
    // `ok Z :- el Z _ Node.`, `reach X Y :- depends_on X Y.` and
    // `reach X Z :- reach X Y, depends_on Y Z, ok Z.`
    let rules = rb(
        &g,
        vec![
            cl(P, vec![v(0)], vec![el(v(0), Some(k(NODE)))]),
            cl(REACH, vec![v(0), v(1)], vec![mlink(DEPENDS_ON, v(0), v(1))]),
            cl(
                REACH,
                vec![v(0), v(2)],
                vec![call(REACH, vec![v(0), v(1)]), mlink(DEPENDS_ON, v(1), v(2)), call(P, vec![v(2)])],
            ),
        ],
    );
    let (sol, stats) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 6));
    assert_eq!(stats.firings, 4 + 6);
}

// kills call 622:44 `&&`→`||`: of two occurrences of the SCC in a body, only the one
// numbered for the pass reads the delta; the other reads the full relation
#[test]
fn non_linear_recursion_joins_old_with_new() {
    let view = TestView::new([vec![ctx(TEAM42)], chain(4, TEAM42)].concat());
    let g = goal(REACH, vec![gv(0), gv(1)]);
    // `reach X Y :- depends_on X Y.` and `reach X Z :- reach X Y, reach Y Z.`
    let rules = rb(
        &g,
        vec![
            cl(REACH, vec![v(0), v(1)], vec![mlink(DEPENDS_ON, v(0), v(1))]),
            cl(REACH, vec![v(0), v(2)], vec![call(REACH, vec![v(0), v(1)]), call(REACH, vec![v(1), v(2)])]),
        ],
    );
    let (sol, _) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 10));
}

// kills push_const, lit_consts and program_consts → nothing: a constant of the
// program is in the active domain, which an unbound `of` argument ranges over
#[test]
fn program_constants_are_in_the_active_domain() {
    let view = TestView::new(vec![ctx(TEAM42)]);
    let g = goal(P, vec![gv(0)]);
    let int = Id(22);
    let rules = rb(
        &g,
        vec![
            // `p X :- of here X Int.`
            cl(P, vec![v(0)], vec![of(v(0), int)]),
            // the constants 777 (a comparison), 888 (a head argument) and 999 (a Call argument)
            cl(Q, vec![v(0)], vec![eq(v(0), QTerm::Val(Value::Int(777)))]),
            cl(Q, vec![QTerm::Val(Value::Int(888))], vec![]),
            cl(REACH, vec![v(0)], vec![call(Q, vec![v(0)]), call(Q, vec![QTerm::Val(Value::Int(999))])]),
        ],
    );
    let (sol, _) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(sol.outcome, Outcome::Complete);
    let got = set(&sol.answers);
    for n in [777, 888, 999] {
        assert!(got.contains(&vec![Term::Val(Value::Int(n))]), "{n} missing from {got:?}");
    }
}

/// A Typer that records the Context of each call and answers `false`.
struct Recorder(Mutex<Vec<Id>>);

impl Typer for Recorder {
    fn typed(&self, _: &(dyn ReadView + Sync), c: Id, _: &Term, _: Id, _: ExtJudgment) -> Result<bool, StoreError> {
        self.0.lock().unwrap().push(c);
        Ok(false)
    }
}

// kills scope_ctx → default: `of` is judged in the scope's Context, or the root in All
#[test]
fn of_is_judged_in_the_scopes_context() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON)]);
    let g = goal(P, vec![gv(0)]);
    let rules = rb(&g, vec![cl(P, vec![v(0)], vec![el(v(0), None), of(v(0), PERSON)])]);
    for (s, want) in [(Scope::Ctx(TEAM42), TEAM42), (Scope::All, p::ROOT)] {
        let rec = Arc::new(Recorder(Mutex::new(vec![])));
        let rsn = DatalogReasoner::new(rec.clone());
        run_with(&rsn, &rules, &g, s, &view, big()).unwrap();
        let seen = rec.0.lock().unwrap();
        assert!(!seen.is_empty() && seen.iter().all(|&c| c == want), "{s:?}: {seen:?}");
    }
}

/// A Typer that cancels its token on the first call and answers `false`.
struct CancelOnFirst(CancelToken, AtomicUsize);

impl Typer for CancelOnFirst {
    fn typed(&self, _: &(dyn ReadView + Sync), _: Id, _: &Term, _: Id, _: ExtJudgment) -> Result<bool, StoreError> {
        self.1.fetch_add(1, Ordering::SeqCst);
        self.0.cancel();
        Ok(false)
    }
}

// kills Meter::step 251:26 `+=`→`*=` and 252:29 `>=`→`<`: steps that read nothing
// (Typer calls) see a cancellation exactly every CHECK_EVERY_STEPS steps
#[test]
fn cancellation_is_seen_every_check_interval_of_steps() {
    let mut es = vec![ctx(TEAM42), ty(PERSON)];
    es.extend((0..100u128).map(|i| atom(Id(1_000_000 + i), TEAM42, PERSON)));
    let view = TestView::new(es);
    let token = CancelToken::new();
    let typer = Arc::new(CancelOnFirst(token.clone(), AtomicUsize::new(0)));
    let rsn = DatalogReasoner::new(typer.clone());
    // `p X T :- of here X T.`: one Typer call per pair of active-domain Terms
    let g = goal(P, vec![gv(0), gv(1)]);
    let rules = rb(&g, vec![cl(P, vec![v(0), v(1)], vec![call(builtin::OF, vec![here(), v(0), v(1)])])]);
    let meter = BudgetMeter::new(big());
    let (sol, _) = rsn.solve_stats(&rules, &g, Scope::Ctx(TEAM42), &view, &meter, &token).unwrap();
    assert!(meter.versions_used() < CHECK_EVERY_VERSIONS, "the version check must not decide it");
    assert_eq!((sol.outcome, sol.answers.len(), sol.steps_used), (Outcome::Cancelled, 0, CHECK_EVERY_STEPS));
}

// kills Meter::version 266:32 `>=`→`<`: a cancellation is seen every CHECK_EVERY_VERSIONS versions
#[test]
fn cancellation_is_seen_every_check_interval_of_versions() {
    let g = goal(REACH, vec![gv(0), gv(1)]);
    let mut view = TestView::new([vec![ctx(TEAM42)], chain(200, TEAM42)].concat());
    let t = CancelToken::new();
    view.cancel_at = Some((3, t.clone()));
    let meter = BudgetMeter::new(big());
    let (sol, _) = reasoner().solve_stats(&rb(&g, reach_clauses()), &g, Scope::Ctx(TEAM42), &view, &meter, &t).unwrap();
    assert_eq!(sol.outcome, Outcome::Cancelled);
    assert_eq!(meter.versions_used(), CHECK_EVERY_VERSIONS);
}

// kills supers 383:37 (drop `ty`): only `sub_of` Links make supertypes
#[test]
fn another_link_from_a_type_is_no_supertype() {
    // TEAM7's type `Staff` has a depends_on Link to Context: that does not make TEAM7 a Context
    let view = TestView::new(vec![
        ty(STAFF),
        link(Id(70330), p::ROOT, DEPENDS_ON, STAFF, r(p::CONTEXT)),
        atom(TEAM7, p::ROOT, STAFF),
        ty(PERSON),
        atom(ALICE, TEAM7, PERSON),
    ]);
    let g = goal(P, vec![gv(0)]);
    let (sol, _) = run(&rb(&g, vec![cl(P, vec![v(0)], vec![el(v(0), None)])]), &g, Scope::Ctx(TEAM7), &view);
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
}

// kills relation 488:26 (guard → true): a predicate without clauses is not evaluated
#[test]
fn a_predicate_without_clauses_is_not_evaluated() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON)]);
    let g = goal(P, vec![gv(0)]);
    let rules = rb(&g, vec![cl(P, vec![v(0)], vec![el(v(0), None), not(vec![call(Q, vec![v(0)])])])]);
    let (sol, stats) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(sol.answers, vec![vec![r(ALICE)]]);
    assert_eq!(stats.evaluated, vec![(P, Scope::Ctx(TEAM42))]);
}

fn two_teams() -> TestView {
    TestView::new(vec![
        ctx(TEAM42),
        ctx(TEAM7),
        ty(PERSON),
        atom(ALICE, TEAM42, PERSON),
        atom(BOB, TEAM42, PERSON),
        atom(Id(70340), TEAM7, PERSON),
    ])
}

// kills run_scc 623:20 (`!` deleted): a pair of the SCC in another scope is demanded and joins it
#[test]
fn a_pair_of_the_scc_in_another_scope_is_evaluated() {
    let view = two_teams();
    let g = goal(P, vec![gv(0)]);
    // `p X :- el X _ Person.` and `p X :- within team7 (p X).`
    let rules = rb(
        &g,
        vec![
            cl(P, vec![v(0)], vec![el(v(0), Some(k(PERSON)))]),
            cl(P, vec![v(0)], vec![within(k(TEAM7), vec![call(P, vec![v(0)])])]),
        ],
    );
    let (sol, stats) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(set(&sol.answers), set(&[vec![r(ALICE)], vec![r(BOB)], vec![r(Id(70340))]]));
    assert_eq!(stats.evaluated, vec![(P, Scope::Ctx(TEAM42)), (P, Scope::Ctx(TEAM7))]);
}

// kills run_scc 537 (`!` before `demanded.contains`, `&&`→`||`): a pair demanded
// many times in a round is evaluated once
#[test]
fn a_pair_demanded_twice_is_evaluated_once() {
    let view = two_teams();
    let g = goal(P, vec![gv(0)]);
    // `p X :- el X _ Person, within team7 (p X).` is read once per person of the scope
    let rules = rb(
        &g,
        vec![
            cl(P, vec![v(0)], vec![el(v(0), Some(k(PERSON)))]),
            cl(P, vec![v(0)], vec![el(v(0), Some(k(PERSON))), within(k(TEAM7), vec![call(P, vec![v(0)])])]),
        ],
    );
    let (sol, stats) = run(&rules, &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(set(&sol.answers), set(&[vec![r(ALICE)], vec![r(BOB)]]));
    assert_eq!(stats.evaluated, vec![(P, Scope::Ctx(TEAM42)), (P, Scope::Ctx(TEAM7))]);
}

// kills lit 593:20 (`!` deleted): both sides of `;` are read
#[test]
fn both_sides_of_or_are_read() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), ty(OTHER), atom(ALICE, TEAM42, PERSON), atom(BOB, TEAM42, OTHER)]);
    let g = goal(P, vec![gv(0)]);
    let or = QGoal::Or(vec![el(v(0), Some(k(PERSON)))], vec![el(v(0), Some(k(OTHER)))]);
    let (sol, _) = run(&rb(&g, vec![cl(P, vec![v(0)], vec![or])]), &g, Scope::Ctx(TEAM42), &view);
    assert_eq!(set(&sol.answers), set(&[vec![r(ALICE)], vec![r(BOB)]]));
}

// kills lit 609:33 (guard → true): `within` a scope that is no Context reads nothing,
// even when something is homed in it
#[test]
fn within_a_non_context_with_members_reads_nothing() {
    let view = TestView::new(vec![ctx(TEAM42), ty(PERSON), atom(ALICE, TEAM42, PERSON), atom(BOB, ALICE, PERSON)]);
    let g = goal(G, vec![gv(0)]);
    let (sol, _) = run(
        &rb(&g, vec![cl(G, vec![v(0)], vec![within(k(ALICE), vec![el(v(0), None)])])]),
        &g,
        Scope::All,
        &view,
    );
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 0));
}

// kills match_el 727:45 (`&&`→`||`): an Atom has no subject and no object
#[test]
fn an_atom_matches_no_subject_or_object_slot() {
    let view = TestView::new(vec![ty(PERSON), atom(ALICE, p::ROOT, PERSON)]);
    assert!(holds(&view, pat(Some(k(ALICE)), None, false)));
    let mut m = pat(Some(k(ALICE)), None, false);
    m.subject = Some(slot(v(0)));
    assert!(!holds(&view, m));
    let mut m = pat(Some(k(ALICE)), None, false);
    m.object = Some(slot(v(0)));
    assert!(!holds(&view, m));
}

// kills match_lit 707:44 (`&&`→`||`) and match_el 733:12 (`!` deleted): the type slot is
// judged on a bound id, exactly or through `sub_of`
#[test]
fn a_bound_id_is_judged_against_the_type_slot() {
    let view = TestView::new(vec![
        ty(PERSON),
        ty(EMPLOYEE),
        ty(OTHER),
        link(Id(70350), p::ROOT, p::SUB_OF, EMPLOYEE, r(PERSON)),
        atom(ALICE, p::ROOT, EMPLOYEE),
    ]);
    let m = |t: Id, sub: bool| pat(Some(k(ALICE)), Some(k(t)), sub);
    assert!(holds(&view, m(EMPLOYEE, false)));
    assert!(!holds(&view, m(PERSON, false)), "exact: an Employee is not exactly a Person");
    assert!(holds(&view, m(PERSON, true)), "with subtypes: an Employee is a Person");
    assert!(!holds(&view, m(OTHER, true)), "with subtypes: an Employee is no Other");
}
