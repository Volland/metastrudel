//! Unit tests of `RoutedReasoner` and its `CallHandler` (add-reasoning task
//! 7.1, the parts that need no lean-elpi engine) over the in-memory store.

use super::*;
use metastrudel_core::kernel::{Delta, Op};
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::query::{
    Clause, Goal as QGoal, MatchPat, Shape as QShape, Slot as QSlot, Term as QTerm,
};
use metastrudel_core::reason::{Budget, RClause};
use metastrudel_core::{AsOf, NewElement, OpenStore, Store};
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use std::collections::HashSet;

const LIB: Id = Id(76000);
const DEPENDS_ON: Id = Id(76001);
const NODE: Id = Id(76002);
const TEAM42: Id = Id(76003);
const PERSON: Id = Id(76004);
const REACH: Id = Id(76010);
const SAFE: Id = Id(76011);
const TRUSTED: Id = Id(76012);
const ISOLATED: Id = Id(76013);
const ALICE: Id = Id(76020);

fn node(i: u128) -> Id {
    Id(76100 + i)
}

fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid: None,
    })
}

fn link(id: Id, home: Id, ty: Id, s: Id, o: Term) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: Some((s, o)),
        valid: None,
    })
}

/// Types at 100; at 200 a chain `n0 → n1 → … → n{n}` of `depends_on` Links
/// in team42, and alice, a Person homed in team42.
fn store(n: u128) -> Harness<MemStore> {
    let h = Harness::new(&|clock| {
        <MemStore as OpenStore>::open(clock, vectors::hash_named("blake3").unwrap())
    });
    let schema: Delta = vec![
        atom(LIB, p::ROOT, p::CONTEXT),
        atom(DEPENDS_ON, p::ROOT, p::LINK_TYPE),
        atom(NODE, p::ROOT, p::TYPE),
        atom(PERSON, p::ROOT, p::TYPE),
        atom(TEAM42, p::ROOT, p::CONTEXT),
    ];
    h.commit(&schema, 100).expect("schema");
    let mut data: Delta = (0..=n).map(|i| atom(node(i), TEAM42, NODE)).collect();
    data.extend((0..n).map(|i| {
        link(
            Id(76500 + i),
            TEAM42,
            DEPENDS_ON,
            node(i),
            Term::Ref(node(i + 1)),
        )
    }));
    data.push(atom(ALICE, TEAM42, PERSON));
    h.commit(&data, 200).expect("data");
    h
}

fn v(i: u32) -> QTerm {
    QTerm::Var(i)
}

fn call(p: Id, args: Vec<QTerm>) -> QGoal {
    QGoal::Call(p, args)
}

fn cl(p: Id, args: Vec<QTerm>, body: Vec<QGoal>) -> Clause {
    Clause {
        pred: p,
        args,
        body,
    }
}

fn slot(t: QTerm) -> QSlot {
    match t {
        QTerm::Var(i) => QSlot::Var(i),
        QTerm::Const(x) => QSlot::Const(x),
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

/// `reach X Y :- depends_on X Y.`, `reach X Z :- reach X Y, depends_on Y Z.`
/// (datalog), and `safe X :- (trusted X => reach X Y).` (lean-elpi: `=>`).
fn mixed() -> Vec<Clause> {
    vec![
        cl(REACH, vec![v(0), v(1)], vec![mlink(DEPENDS_ON, v(0), v(1))]),
        cl(
            REACH,
            vec![v(0), v(1)],
            vec![call(REACH, vec![v(0), v(2)]), mlink(DEPENDS_ON, v(2), v(1))],
        ),
        cl(
            SAFE,
            vec![v(0)],
            vec![QGoal::Hyp(
                vec![cl(TRUSTED, vec![v(0)], vec![])],
                vec![call(REACH, vec![v(0), v(1)])],
            )],
        ),
    ]
}

fn rb(g: &Goal, cs: Vec<Clause>) -> RuleBase {
    RuleBase::from_clauses(
        g.clause(),
        cs.into_iter()
            .map(|clause| RClause { home: LIB, clause })
            .collect(),
    )
}

fn goal(pred: Id, args: Vec<Slot>) -> Goal {
    Goal { pred, args }
}

fn big() -> BudgetMeter {
    BudgetMeter::new(Budget {
        steps: 100_000_000,
        ..Budget::default()
    })
}

fn set(a: &[Vec<Term>]) -> HashSet<Vec<Term>> {
    a.iter().cloned().collect()
}

fn r(x: Id) -> Term {
    Term::Ref(x)
}

#[test]
fn routes_of_a_mixed_rule_base() {
    let g = goal(SAFE, vec![Slot::Var(0)]);
    let routes = route(&rb(&g, mixed()));
    assert_eq!(route_of(&routes, REACH), Route::Datalog);
    assert_eq!(route_of(&routes, SAFE), Route::LeanElpi);
    assert_eq!(route_of(&routes, builtin::OF), Route::Datalog);
    let part = datalog_part(&rb(&g, mixed()), &routes);
    assert!(part.clauses.iter().all(|rc| rc.clause.pred == REACH));
    assert_eq!(part.clauses.len(), 2);
}

// A Datalog goal is answered although another SCC of its rule base routes to
// lean-elpi; the Datalog reasoner alone refuses the whole rule base.
#[test]
fn a_datalog_goal_is_answered_beside_a_lean_elpi_scc() {
    let h = store(3);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let g = goal(REACH, vec![Slot::Term(r(node(0))), Slot::Var(0)]);
    let rules = rb(&g, mixed());
    let sol = RoutedReasoner::new()
        .solve(
            &rules,
            &g,
            Scope::Ctx(TEAM42),
            &view,
            &big(),
            &CancelToken::new(),
        )
        .unwrap();
    assert_eq!(sol.outcome, Outcome::Complete);
    let want: HashSet<Vec<Term>> = (1..=3).map(|i| vec![r(node(0)), r(node(i))]).collect();
    assert_eq!(set(&sol.answers), want);
    // the routes and notes are the whole rule base's
    assert_eq!(sol.routes, route(&rules));
    assert_eq!(sol.notes, notes(&rules));
    let alone = DatalogReasoner::new(Arc::new(ViewTyper::new()));
    let e = alone
        .solve(
            &rules,
            &g,
            Scope::Ctx(TEAM42),
            &view,
            &big(),
            &CancelToken::new(),
        )
        .unwrap_err();
    assert_eq!(e.kind(), "engine");
}

// A goal whose SCC routes to lean-elpi, with no lean-elpi engine configured,
// fails with `engine` naming the SCC.
#[test]
fn a_lean_elpi_goal_without_an_engine_is_an_engine_error() {
    let h = store(3);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let g = goal(SAFE, vec![Slot::Var(0)]);
    let e = RoutedReasoner::new()
        .solve(
            &rb(&g, mixed()),
            &g,
            Scope::Ctx(TEAM42),
            &view,
            &big(),
            &CancelToken::new(),
        )
        .unwrap_err();
    assert_eq!(e, lean_elpi_unavailable(&[SAFE]));
    assert!(e.to_string().contains("lean-elpi"), "{e}");
}

// `unknown-predicate` and `arity` come before routing, as in `solveError`.
#[test]
fn goal_errors_come_before_routing() {
    let h = store(1);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let routed = RoutedReasoner::new();
    let g = goal(ISOLATED, vec![Slot::Var(0)]);
    let e = routed
        .solve(
            &rb(&g, mixed()),
            &g,
            Scope::All,
            &view,
            &big(),
            &CancelToken::new(),
        )
        .unwrap_err();
    assert_eq!(e, ReasonError::UnknownPredicate(ISOLATED));
    let g = goal(SAFE, vec![Slot::Var(0), Slot::Var(1)]);
    let e = routed
        .solve(
            &rb(&g, mixed()),
            &g,
            Scope::All,
            &view,
            &big(),
            &CancelToken::new(),
        )
        .unwrap_err();
    assert_eq!(
        e,
        ReasonError::Arity {
            pred: SAFE,
            expected: 1,
            got: 2
        }
    );
}

/// A stand-in for the gated lean-elpi reasoner: it answers `safe X` with every
/// node X reaches something from, asking `reach` once per node through
/// `metastrudel.call`, and records the steps each call drew.
struct StubElpi {
    nodes: u128,
    drawn: Mutex<Vec<u64>>,
}

impl LeanElpiEngine for StubElpi {
    fn solve(
        &self,
        _rules: &RuleBase,
        _goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
        calls: &dyn CallHandler,
    ) -> Result<Solutions, ReasonError> {
        let mut answers = Vec::new();
        for i in 0..self.nodes {
            let before = budget.steps_used();
            let rows = match calls.call(
                REACH,
                scope,
                &[Some(r(node(i))), None],
                view,
                budget,
                cancel,
            ) {
                Ok(rows) => rows,
                Err(CallFailure::Exhausted) => {
                    return Ok(Solutions {
                        answers,
                        outcome: Outcome::Exhausted,
                        steps_used: 0,
                        notes: vec![],
                        routes: vec![],
                    })
                }
                Err(f) => return Err(ReasonError::Host(format!("{f:?}"))),
            };
            self.drawn
                .lock()
                .unwrap()
                .push(budget.steps_used() - before);
            if !rows.is_empty() {
                answers.push(vec![r(node(i))]);
            }
        }
        Ok(Solutions {
            answers,
            outcome: Outcome::Complete,
            steps_used: 0,
            notes: vec![],
            routes: vec![],
        })
    }
}

// The lean-elpi slot: the goal's SCC goes to the plugged engine, whose
// `metastrudel.call`s are answered from one evaluation of `reach` in team42,
// drawing on the solve's meter. The rest of "Relation computed once" needs
// the lean-elpi reasoner (gated).
// @tg: [[openspec:reasoning#Datalog predicates are callable from lean-elpi#Relation computed once]]
#[test]
fn the_lean_elpi_slot_gets_one_relation_per_predicate_and_scope() {
    let h = store(49);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let stub = Arc::new(StubElpi {
        nodes: 50,
        drawn: Mutex::new(vec![]),
    });
    let routed = RoutedReasoner::new().with_lean_elpi(stub.clone());
    let g = goal(SAFE, vec![Slot::Var(0)]);
    let rules = rb(&g, mixed());
    let meter = big();
    let sol = routed
        .solve(
            &rules,
            &g,
            Scope::Ctx(TEAM42),
            &view,
            &meter,
            &CancelToken::new(),
        )
        .unwrap();
    assert_eq!(sol.outcome, Outcome::Complete);
    assert_eq!(sol.answers.len(), 49);
    assert_eq!(sol.routes, route(&rules));
    let drawn = stub.drawn.lock().unwrap().clone();
    assert_eq!(drawn.len(), 50);
    assert!(
        drawn[0] > 0,
        "the first call evaluates reach on the solve's meter"
    );
    assert!(
        drawn[1..].iter().all(|&d| d == 0),
        "later calls are served from the cache: {drawn:?}"
    );
    assert!(meter.steps_used() >= drawn[0]);
}

#[test]
fn the_handler_evaluates_a_relation_once_per_predicate_and_scope() {
    let h = store(10);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let g = goal(REACH, vec![Slot::Var(0), Slot::Var(1)]);
    let rules = rb(&g, mixed());
    let part = datalog_part(&rules, &route(&rules));
    let datalog = DatalogReasoner::new(Arc::new(ViewTyper::new()));
    let calls = DatalogCalls::new(&datalog, &part);
    let (meter, cancel) = (big(), CancelToken::new());
    for i in 0..10 {
        let rows = calls
            .call(
                REACH,
                Scope::Ctx(TEAM42),
                &[Some(r(node(i))), None],
                &view,
                &meter,
                &cancel,
            )
            .unwrap();
        assert_eq!(rows.len() as u128, 10 - i, "rows of reach from n{i}");
    }
    let all = calls
        .call(
            REACH,
            Scope::Ctx(TEAM42),
            &[None, None],
            &view,
            &meter,
            &cancel,
        )
        .unwrap();
    assert_eq!(all.len(), 55);
    assert_eq!(calls.evaluations(), 1);
    // another scope is another relation
    let none = calls
        .call(
            REACH,
            Scope::All,
            &[Some(r(node(0))), Some(r(node(10)))],
            &view,
            &meter,
            &cancel,
        )
        .unwrap();
    assert_eq!((none.len(), calls.evaluations()), (1, 2));
    // a lean-elpi predicate is not served
    assert!(matches!(
        calls.call(SAFE, Scope::All, &[None], &view, &meter, &cancel),
        Err(CallFailure::Error(ReasonError::Engine(_)))
    ));
}

// An exhausted, cancelled or failed nested evaluation is a `CallFailure`,
// never zero rows, and nothing is cached for it. The rest of "Inner
// exhaustion is not an empty relation" needs the lean-elpi reasoner (gated).
// @tg: [[openspec:reasoning#Nested calls draw on the enclosing budget#Inner exhaustion is not an empty relation]]
#[test]
fn inner_exhaustion_is_a_call_failure() {
    let h = store(30);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let g = goal(REACH, vec![Slot::Var(0), Slot::Var(1)]);
    let rules = rb(&g, mixed());
    let part = datalog_part(&rules, &route(&rules));
    let datalog = DatalogReasoner::new(Arc::new(ViewTyper::new()));
    let calls = DatalogCalls::new(&datalog, &part);
    let small = BudgetMeter::new(Budget {
        steps: 20,
        ..Budget::default()
    });
    let got = calls.call(
        REACH,
        Scope::Ctx(TEAM42),
        &[None, None],
        &view,
        &small,
        &CancelToken::new(),
    );
    assert_eq!(got, Err(CallFailure::Exhausted));
    assert!(small.steps_used() <= 20);
    let cancel = CancelToken::new();
    cancel.cancel();
    let got = calls.call(
        REACH,
        Scope::Ctx(TEAM42),
        &[None, None],
        &view,
        &big(),
        &cancel,
    );
    assert_eq!(got, Err(CallFailure::Cancelled));
    // through the slot: the stand-in ends exhausted, with no answer
    let stub = Arc::new(StubElpi {
        nodes: 5,
        drawn: Mutex::new(vec![]),
    });
    let g = goal(SAFE, vec![Slot::Var(0)]);
    let sol = RoutedReasoner::new()
        .with_lean_elpi(stub)
        .solve(
            &rb(&g, mixed()),
            &g,
            Scope::Ctx(TEAM42),
            &view,
            &BudgetMeter::new(Budget {
                steps: 20,
                ..Budget::default()
            }),
            &CancelToken::new(),
        )
        .unwrap();
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Exhausted, 0));
}

// `of` through `metastrudel.call`: rows for the bound arguments, from the
// Datalog engine's `of` (M1's typing through the per-solve Typer).
#[test]
fn of_is_served_through_the_handler() {
    let h = store(1);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let g = goal(REACH, vec![Slot::Var(0), Slot::Var(1)]);
    let rules = rb(&g, mixed());
    let part = datalog_part(&rules, &route(&rules));
    let datalog = DatalogReasoner::new(Arc::new(ViewTyper::new()));
    let calls = DatalogCalls::new(&datalog, &part);
    let (meter, cancel) = (big(), CancelToken::new());
    let args = [Some(r(TEAM42)), None, Some(r(PERSON))];
    let rows = calls
        .call(
            builtin::OF,
            Scope::Ctx(TEAM42),
            &args,
            &view,
            &meter,
            &cancel,
        )
        .unwrap();
    assert_eq!(rows, vec![vec![r(TEAM42), r(ALICE), r(PERSON)]]);
    let rows = calls
        .call(
            builtin::OF,
            Scope::Ctx(TEAM42),
            &args,
            &view,
            &meter,
            &cancel,
        )
        .unwrap();
    assert_eq!((rows.len(), calls.evaluations()), (1, 1));
}

#[test]
fn solve_goal_needs_a_codec() {
    let h = store(1);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let g = goal(REACH, vec![Slot::Var(0), Slot::Var(1)]);
    let e = RoutedReasoner::new()
        .solve_goal(&g, Scope::All, &view, &big(), &CancelToken::new())
        .unwrap_err();
    assert_eq!(e.kind(), "runtime");
}

/// The view of `inner` plus a million `filler` Links between two nodes,
/// generated on a scan of their type and never stored.
struct MillionLinks<'v> {
    inner: &'v (dyn ReadView + Sync),
}

const FILLER: Id = Id(76900);
const MILLION: u64 = 1_000_000;

impl metastrudel_core::store::Stats for MillionLinks<'_> {
    fn versions(&self) -> u64 {
        self.inner.versions() + MILLION
    }
    fn estimate(&self, p: &metastrudel_core::ScanPattern) -> u64 {
        self.inner.estimate(p) + MILLION
    }
    fn distinct(&self, k: metastrudel_core::store::IndexKey) -> u64 {
        self.inner.distinct(k)
    }
}

impl ReadView for MillionLinks<'_> {
    fn as_of(&self) -> AsOf {
        self.inner.as_of()
    }
    fn get(&self, id: Id) -> Result<Option<metastrudel_core::Element>, metastrudel_core::StoreError> {
        self.inner.get(id)
    }
    fn scan<'a>(&'a self, pat: &metastrudel_core::ScanPattern) -> metastrudel_core::store::Scan<'a> {
        if pat.ty == Some(metastrudel_core::TyFilter::Exact(FILLER)) {
            let open = metastrudel_core::Interval { start: 0, end: None };
            Box::new((0..MILLION as u128).map(move |i| {
                Ok(metastrudel_core::Element {
                    id: Id(1 << 100 | i),
                    home: TEAM42,
                    ty: FILLER,
                    link: Some((node(0), Term::Ref(node(1)))),
                    valid: open,
                    tx: open,
                })
            }))
        } else {
            self.inner.scan(pat)
        }
    }
}

// One rule base, solved over an almost empty view and over the same view
// with a million more Links: the routes are identical (and are `route` of
// the rule base alone).
// @tg: verifies:: [[openspec:reasoning#Static routing per SCC#Routing ignores data]] {level: unit}
#[test]
fn routing_ignores_data() {
    let h = store(1);
    let view = h.store.view(AsOf::Tx(200)).unwrap();
    let big_view = MillionLinks { inner: &view };
    assert_eq!(big_view.scan_all(&metastrudel_core::ScanPattern { ty: Some(metastrudel_core::TyFilter::Exact(FILLER)), ..Default::default() }).unwrap().len(), MILLION as usize);
    let g = goal(REACH, vec![Slot::Term(r(node(0))), Slot::Var(0)]);
    let rules = rb(&g, mixed());
    let solve = |v: &(dyn ReadView + Sync)| {
        RoutedReasoner::new().solve(&rules, &g, Scope::Ctx(TEAM42), v, &big(), &CancelToken::new()).unwrap().routes
    };
    let (small, large) = (solve(&view), solve(&big_view));
    assert_eq!(small, large);
    assert_eq!(small, route(&rules));
}
