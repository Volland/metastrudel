//! The lean-elpi engine behind the router (add-reasoning 7.1): a goal on lean-elpi reaches
//! `datalog` predicates only through `metastrudel.call`, served from a per-solve cache that draws
//! on the enclosing budget.

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::{
    rule_base, BudgetMeter, CancelToken, Goal, Outcome, Reasoner, RuleBase,
};
use metastrudel_core::{OpenStore, ReadView, Scope, Store};
use metastrudel_engine::{datalog_part, DatalogCalls, RoutedReasoner};
use metastrudel_reason_datalog::DatalogReasoner;
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use metastrudel_types::ViewTyper;
use std::sync::Arc;

const REACH: &str = "reach X Y :- depends_on X Y.\nreach X Z :- depends_on X Y, reach Y Z.\n";

struct Fixture {
    h: Harness<MemStore>,
    rb: RuleBase,
    goal: Goal,
}

fn fixture(extra: &str, name: &str, arity: usize) -> Fixture {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let text = format!("{REACH}{extra}");
    let case = rd::probe(&vec![0u32; 300], &codec, &text, name, arity, None).expect("a case");
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in &case.commits {
        h.commit(d, *t).expect("the store accepts the commit");
    }
    let goal = Goal {
        pred: case.solves[0].pred,
        args: (0..arity as u32).map(Slot::Var).collect(),
    };
    let at = vectors::resolve(h.store.last_commit(), &case.solves[0].as_of).expect("as-of");
    let view = h.store.view(at).expect("a view");
    let rb = rule_base(&view, &codec, goal.clause())
        .unwrap_or_else(|_| panic!("the rule base collects"));
    Fixture { h, rb, goal }
}

fn view_of(f: &Fixture) -> impl ReadView + '_ {
    let at = vectors::resolve(
        f.h.store.last_commit(),
        &vectors::AsOfSpec {
            tx: None,
            valid: None,
        },
    )
    .unwrap();
    f.h.store.view(at).unwrap()
}

// @tg: verifies:: [[openspec:reasoning#Datalog predicates are callable from lean-elpi#Relation computed once]] {level: integration}
#[test]
fn a_datalog_relation_called_many_times_is_computed_once() {
    // `safe` is higher-order, so it routes to lean-elpi; it calls `reach` (datalog) once per Element
    let f = fixture("safe X :- pi y\\ (el X _ _, reach X _).\n", "safe", 1);
    let view = view_of(&f);
    let routes = metastrudel_core::reason::route::route(&f.rb);
    assert!(
        routes
            .iter()
            .any(|(_, r)| *r == metastrudel_core::reason::Route::LeanElpi),
        "safe routes to lean-elpi"
    );
    let datalog = DatalogReasoner::new(Arc::new(ViewTyper::new()));
    let part = datalog_part(&f.rb, &routes);
    let calls = DatalogCalls::new(&datalog, &part);
    let elpi = ElpiReasoner::new().expect("the reasoner starts");
    let budget = BudgetMeter::default();
    let s = elpi
        .solve_with(
            &f.rb,
            &f.goal,
            Scope::Ctx(rd::TEAM42),
            &view,
            &budget,
            &CancelToken::new(),
            Some(&calls),
        )
        .expect("a solve");
    assert_eq!(s.outcome, Outcome::Complete);
    assert!(s.steps_used > 0);
    assert_eq!(
        calls.evaluations(),
        1,
        "reach in team42 is evaluated once, however often it is called"
    );
    // the router gives the same answers
    let routed = RoutedReasoner::new()
        .with_typer(Arc::new(|| {
            Arc::new(ViewTyper::new()) as Arc<dyn metastrudel_core::reason::Typer>
        }))
        .with_lean_elpi(Arc::new(ElpiReasoner::new().unwrap()));
    let r = routed
        .solve(
            &f.rb,
            &f.goal,
            Scope::Ctx(rd::TEAM42),
            &view,
            &BudgetMeter::default(),
            &CancelToken::new(),
        )
        .expect("a routed solve");
    assert_eq!(r.outcome, Outcome::Complete);
    assert_eq!(r.answers, s.answers, "routing preserves the answers");
}

// @tg: verifies:: [[openspec:reasoning#Nested calls draw on the enclosing budget#Inner exhaustion is not an empty relation]] {level: integration}
#[test]
fn inner_exhaustion_is_not_an_empty_relation() {
    // `isolated X` negates `reach X _`: an exhausted `reach` must not read as "reaches nothing"
    let f = fixture(
        "isolated X :- pi y\\ (el X _ _, not (reach X _)).\n",
        "isolated",
        1,
    );
    let view = view_of(&f);
    let elpi = ElpiReasoner::new().unwrap();
    let routed = RoutedReasoner::new().with_lean_elpi(Arc::new(elpi));
    // with room to evaluate it, `isolated` has answers (Elements that reach nothing)
    let full = routed
        .solve(
            &f.rb,
            &f.goal,
            Scope::All,
            &view,
            &BudgetMeter::default(),
            &CancelToken::new(),
        )
        .expect("a solve");
    assert_eq!(full.outcome, Outcome::Complete);
    assert!(!full.answers.is_empty(), "some Element reaches nothing");
    // with a step limit the evaluation of `reach` exceeds, the solve is exhausted and derives nothing through the negation
    let small = BudgetMeter::new(metastrudel_core::reason::Budget {
        steps: 3,
        ..Default::default()
    });
    let cut = routed
        .solve(
            &f.rb,
            &f.goal,
            Scope::All,
            &view,
            &small,
            &CancelToken::new(),
        )
        .expect("a solve");
    assert_eq!(
        cut.outcome,
        Outcome::Exhausted,
        "the step limit ends the solve"
    );
    assert!(
        cut.answers.is_empty(),
        "no answer is derived through the negation: {:?}",
        cut.answers
    );
}
