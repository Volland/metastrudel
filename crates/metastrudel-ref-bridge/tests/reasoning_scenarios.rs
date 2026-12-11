//! The scenarios of `specs/reasoning` that name both engines (add-reasoning 8.2): the same rule
//! base and view solved on Datalog, on lean-elpi (every SCC forced there) and through the router.
//! The world is small and known: nodes `n0..` in team42 with `depends_on` Links, some typed Person.

use metastrudel_codec::LeanCodec;
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::route::route;
use metastrudel_core::reason::{
    rule_base, Budget, BudgetMeter, CancelToken, Goal, Outcome, ReasonError, Reasoner, Route,
    RuleBase, Solutions, Typer,
};
use metastrudel_core::{Id, OpenStore, ReadView, Scope, Store, Term};
use metastrudel_engine::{datalog_part, RoutedReasoner};
use metastrudel_reason_datalog::DatalogReasoner;
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use metastrudel_types::ViewTyper;
use std::collections::BTreeSet;
use std::sync::Arc;

struct World {
    h: Harness<MemStore>,
    rb: RuleBase,
    goal: Goal,
}

/// `n` nodes in team42, the `depends_on` Links `links`, the nodes `persons` typed Person, the rules
/// `rules` in library L, and the goal `name` over `arity` unbound arguments.
fn world(
    n: usize,
    links: &[(usize, usize)],
    persons: &[usize],
    rules: &str,
    name: &str,
    arity: usize,
) -> World {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let schema = vec![
        rd::atom(rd::L, p::ROOT, metastrudel_core::vocab::Q_LIBRARY),
        rd::atom(rd::TEAM42, p::ROOT, p::CONTEXT),
        rd::atom(rd::TEAM7, p::ROOT, p::CONTEXT),
        rd::atom(rd::DEP, p::ROOT, p::LINK_TYPE),
        rd::atom(rd::PERSON, p::ROOT, p::TYPE),
    ];
    let mut data: Vec<Op> = (0..n)
        .map(|i| {
            rd::atom(
                rd::node(i),
                rd::TEAM42,
                if persons.contains(&i) {
                    rd::PERSON
                } else {
                    p::NODE
                },
            )
        })
        .collect();
    for (k, (a, b)) in links.iter().enumerate() {
        data.push(rd::link(
            Id(80_000 + k as u128),
            rd::TEAM42,
            rd::DEP,
            rd::node(*a),
            Term::Ref(rd::node(*b)),
        ));
    }
    let ns = rd::names(n, &[]);
    let rule_ops = rd::encode(&codec, rd::L, rules, &ns).expect("the rules encode");
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in [(schema, 100), (data, 200), (rule_ops, 300)] {
        h.commit(&d, t).expect("the store accepts the commit");
    }
    let pred = rd::pred_id(&codec, rd::L, name, arity).expect("the goal predicate");
    let goal = Goal {
        pred,
        args: (0..arity as u32).map(Slot::Var).collect(),
    };
    let view = h
        .store
        .view(
            vectors::resolve(
                h.store.last_commit(),
                &vectors::AsOfSpec {
                    tx: None,
                    valid: None,
                },
            )
            .unwrap(),
        )
        .unwrap();
    let rb = rule_base(&view, &codec, goal.clause())
        .unwrap_or_else(|_| panic!("the rule base collects"));
    drop(view);
    World { h, rb, goal }
}

fn view_of(w: &World) -> impl ReadView + '_ {
    let at = vectors::resolve(
        w.h.store.last_commit(),
        &vectors::AsOfSpec {
            tx: None,
            valid: None,
        },
    )
    .unwrap();
    w.h.store.view(at).unwrap()
}

fn typer() -> Arc<dyn Typer> {
    Arc::new(ViewTyper::new())
}

fn on_datalog(w: &World, scope: Scope) -> Solutions {
    let part = datalog_part(&w.rb, &route(&w.rb));
    DatalogReasoner::new(typer())
        .solve(
            &part,
            &w.goal,
            scope,
            &view_of(w),
            &BudgetMeter::default(),
            &CancelToken::new(),
        )
        .expect("a datalog solve")
}

fn on_elpi(w: &World, scope: Scope, steps: u64) -> Result<Solutions, ReasonError> {
    ElpiReasoner::new().unwrap().forced().solve(
        &w.rb,
        &w.goal,
        scope,
        &view_of(w),
        &BudgetMeter::new(Budget {
            steps,
            ..Budget::default()
        }),
        &CancelToken::new(),
    )
}

fn routed(w: &World, scope: Scope) -> Solutions {
    RoutedReasoner::new()
        .with_lean_elpi(Arc::new(ElpiReasoner::new().unwrap()))
        .solve(
            &w.rb,
            &w.goal,
            scope,
            &view_of(w),
            &BudgetMeter::default(),
            &CancelToken::new(),
        )
        .expect("a routed solve")
}

fn set(s: &Solutions) -> BTreeSet<Vec<Term>> {
    s.answers.iter().cloned().collect()
}

const REACH_R: &str = "reach X Y :- depends_on X Y.\nreach X Z :- depends_on X Y, reach Y Z.\n";
const CHAIN: &[(usize, usize)] = &[(0, 1), (1, 2), (0, 2)];

// @tg: verifies:: [[openspec:reasoning#Reasoner interface#One call, both reasoners]] {level: integration}
// @tg: verifies:: [[openspec:reasoning#Engines agree where lean-elpi terminates#Terminating program agrees]] {level: integration}
#[test]
fn one_call_both_reasoners_and_a_terminating_program_agrees() {
    let w = world(3, CHAIN, &[], REACH_R, "reach", 2);
    let d = on_datalog(&w, Scope::Ctx(rd::TEAM42));
    let e = on_elpi(&w, Scope::Ctx(rd::TEAM42), 1_000_000).expect("a lean-elpi solve");
    assert_eq!(d.outcome, Outcome::Complete);
    assert_eq!(e.outcome, Outcome::Complete);
    assert_eq!(d.answers.len(), 3, "reach holds for 0-1, 1-2 and 0-2");
    assert_eq!(set(&d), set(&e), "the same answer set");
}

// @tg: verifies:: [[openspec:reasoning#Answers are sets#lean-elpi duplicates collapse]] {level: integration}
#[test]
fn lean_elpi_duplicates_collapse() {
    // `p n0` has two proofs: n0 has two outgoing links
    let w = world(
        3,
        &[(0, 1), (0, 2)],
        &[],
        "p0 X :- depends_on X _.\n",
        "p0",
        1,
    );
    let e = on_elpi(&w, Scope::Ctx(rd::TEAM42), 1_000_000).expect("a lean-elpi solve");
    assert_eq!(e.answers, vec![vec![Term::Ref(rd::node(0))]], "X = n0 once");
}

// @tg: verifies:: [[openspec:reasoning#Answers are sets#Non-ground answer is an error]] {level: integration}
#[test]
fn a_clause_that_binds_nothing_is_a_non_ground_answer() {
    let w = world(2, &[], &[], "p0 X :- el n0 _ _.\n", "p0", 1);
    assert_eq!(
        on_elpi(&w, Scope::All, 1_000_000).unwrap_err(),
        ReasonError::NonGroundAnswer(w.goal.pred)
    );
}

// @tg: verifies:: [[openspec:reasoning#Routing preserves answers#Mixed program]] {level: differential}
#[test]
fn a_mixed_program_gives_the_same_answers_routed_and_all_on_lean_elpi() {
    // `safe` is higher-order (lean-elpi) and calls `reach` (datalog); acyclic data
    let rules = format!("{REACH_R}safe X :- pi y\\ (el X _ _, reach X _).\n");
    let w = world(4, &[(0, 1), (1, 2), (3, 2)], &[], &rules, "safe", 1);
    let routes = route(&w.rb);
    assert!(
        routes.iter().any(|(_, r)| *r == Route::Datalog)
            && routes.iter().any(|(_, r)| *r == Route::LeanElpi),
        "mixed routes"
    );
    let a = routed(&w, Scope::Ctx(rd::TEAM42));
    let b = on_elpi(&w, Scope::Ctx(rd::TEAM42), 1_000_000).expect("all on lean-elpi");
    assert_eq!((a.outcome.clone(), set(&a)), (Outcome::Complete, set(&b)));
    assert!(!a.answers.is_empty());
}

// @tg: verifies:: [[openspec:reasoning#Engines agree where lean-elpi terminates#Left recursion stops on lean-elpi]] {level: integration}
// @tg: verifies:: [[openspec:reasoning#Partial answers#Partial lean-elpi answers are sound]] {level: integration}
#[test]
fn left_recursion_stops_on_lean_elpi_with_a_subset_of_the_datalog_answers() {
    let rules = "reach X Y :- depends_on X Y.\nreach X Z :- reach X Y, depends_on Y Z.\n";
    let w = world(2, &[(0, 1), (1, 0)], &[], rules, "reach", 2);
    let d = on_datalog(&w, Scope::Ctx(rd::TEAM42));
    assert_eq!(d.outcome, Outcome::Complete);
    let e = on_elpi(&w, Scope::Ctx(rd::TEAM42), 10_000).expect("a lean-elpi solve");
    assert_eq!(
        e.outcome,
        Outcome::Exhausted,
        "left recursion on a cycle does not finish"
    );
    assert!(e.steps_used <= 10_000);
    assert!(
        set(&e).is_subset(&set(&d)),
        "what lean-elpi found is in the Datalog answers"
    );
}

// @tg: verifies:: [[openspec:reasoning#Value comparisons agree across engines#Dec compares by value]] {level: integration}
#[test]
fn dec_compares_by_value_on_both_engines() {
    let rules = "p0 X :- el X _ _, (metastrudel.dec \"1.5\") < (metastrudel.dec \"10\").\n";
    let w = world(3, &[], &[], rules, "p0", 1);
    let d = on_datalog(&w, Scope::Ctx(rd::TEAM42));
    let e = on_elpi(&w, Scope::Ctx(rd::TEAM42), 1_000_000).expect("a lean-elpi solve");
    assert_eq!(
        d.answers.len(),
        3,
        "1.5 < 10 holds, so every Element answers"
    );
    assert_eq!(set(&d), set(&e));
}

// @tg: verifies:: [[openspec:reasoning#Typing predicate evaluation#lean-elpi asks Datalog for of]] {level: integration}
#[test]
fn lean_elpi_asks_datalog_for_of() {
    // `safe` is higher-order and asks `person X` (the builtin `of`), which the Datalog engine answers
    let w = world(
        4,
        &[(0, 1)],
        &[0, 2],
        "safe X :- person X, pi y\\ (el X _ _).\n",
        "safe",
        1,
    );
    let got = routed(&w, Scope::Ctx(rd::TEAM42));
    assert_eq!(got.outcome, Outcome::Complete);
    let people: BTreeSet<Vec<Term>> = [0usize, 2]
        .iter()
        .map(|i| vec![Term::Ref(rd::node(*i))])
        .collect();
    assert_eq!(set(&got), people, "the Persons of team42");
}
