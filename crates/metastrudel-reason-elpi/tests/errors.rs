//! One test per error kind of the lean-elpi reasoner (add-reasoning 5.5): `unknown-predicate`,
//! `arity`, `non-ground-answer`, `scope-unbound`, `engine` and `runtime`; `host` is the panicking
//! view of `concurrency.rs`. A store fault
//! is an outcome, not an error (`concurrency.rs`); `external-under-negation` is the router's
//! (`metastrudel-engine`'s tests, and `reason_diff`'s differential).

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::reason::{
    rule_base, BudgetMeter, CancelToken, Goal, ReasonError, Reasoner, RuleBase,
};
use metastrudel_core::{Id, OpenStore, Scope, Store};
use metastrudel_lean_sys::Config;
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_ref_bridge::reason_diff as rd;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;

struct Fixture {
    h: Harness<MemStore>,
    rb: RuleBase,
    pred: Id,
}

fn fixture(text: &str, name: &str, arity: usize) -> Fixture {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let case = rd::probe(&vec![0u32; 300], &codec, text, name, arity, None).expect("a case");
    let hash = vectors::hash_named("blake3").unwrap();
    let h = Harness::new(&|clock| <MemStore as OpenStore>::open(clock, hash));
    for (d, t) in &case.commits {
        h.commit(d, *t).expect("the store accepts the commit");
    }
    let pred = case.solves[0].pred;
    let goal = Goal {
        pred,
        args: (0..arity as u32).map(Slot::Var).collect(),
    };
    let at = vectors::resolve(h.store.last_commit(), &case.solves[0].as_of).expect("as-of");
    let view = h.store.view(at).expect("a view");
    let rb = rule_base(&view, &codec, goal.clause())
        .unwrap_or_else(|_| panic!("the rule base collects"));
    Fixture { h, rb, pred }
}

fn solve(f: &Fixture, goal: &Goal) -> Result<metastrudel_core::reason::Solutions, ReasonError> {
    let at = vectors::resolve(
        f.h.store.last_commit(),
        &vectors::AsOfSpec {
            tx: None,
            valid: None,
        },
    )
    .unwrap();
    let view = f.h.store.view(at).unwrap();
    ElpiReasoner::new().unwrap().solve(
        &f.rb,
        goal,
        Scope::All,
        &view,
        &BudgetMeter::default(),
        &CancelToken::new(),
    )
}

fn goal(pred: Id, n: u32) -> Goal {
    Goal {
        pred,
        args: (0..n).map(Slot::Var).collect(),
    }
}

// @tg: verifies:: [[openspec:reasoning#Reasoning errors#Unknown predicate]] {level: unit}
// @tg: verifies:: [[openspec:reasoning#Reasoning errors#Unknown predicate is reported on both reasoners]] {level: unit}
#[test]
fn unknown_predicate() {
    let f = fixture("p0 X :- pi y\\ el X _ _.", "p0", 1);
    let ghost = Id(0xdead_beef);
    assert_eq!(
        solve(&f, &goal(ghost, 1)).unwrap_err(),
        ReasonError::UnknownPredicate(ghost)
    );
}

#[test]
fn arity() {
    let f = fixture("p0 X :- pi y\\ el X _ _.", "p0", 1);
    assert_eq!(
        solve(&f, &goal(f.pred, 2)).unwrap_err(),
        ReasonError::Arity {
            pred: f.pred,
            expected: 1,
            got: 2
        }
    );
}

#[test]
fn non_ground_answer() {
    // the head variable is never bound: the solution leaves it free
    let f = fixture("p0 X :- pi y\\ el n0 _ _.", "p0", 1);
    assert_eq!(
        solve(&f, &goal(f.pred, 1)).unwrap_err(),
        ReasonError::NonGroundAnswer(f.pred)
    );
}

#[test]
fn scope_unbound() {
    // `S |- G` reached with S still unbound
    let f = fixture("p0 X :- pi y\\ (S |- el X _ _).", "p0", 1);
    assert_eq!(
        solve(&f, &goal(f.pred, 1)).unwrap_err(),
        ReasonError::ScopeUnbound(f.pred)
    );
}

#[test]
fn engine_error_for_a_goal_that_routes_to_datalog() {
    // a clause in the fragment: the router sends it to Datalog, which lean-elpi does not run
    let f = fixture("p0 X :- el X _ _.", "p0", 1);
    match solve(&f, &goal(f.pred, 1)) {
        Err(ReasonError::Engine(m)) => assert!(m.contains("datalog"), "{m}"),
        other => panic!("expected an engine error, got {other:?}"),
    }
}

#[test]
fn engine_error_from_a_datalog_call_without_a_handler() {
    // lean-elpi calls a datalog predicate and no call handler is configured
    let f = fixture("q0 X :- el X _ _.\np0 X :- pi y\\ q0 X.", "p0", 1);
    match solve(&f, &goal(f.pred, 1)) {
        Err(ReasonError::Engine(m)) => assert!(m.contains("call handler"), "{m}"),
        other => panic!("expected an engine error, got {other:?}"),
    }
}

#[test]
fn runtime_error_when_the_pool_does_not_start() {
    fn wrong_abi() -> u32 {
        u32::MAX
    }
    match ElpiReasoner::with_config(Config {
        workers: 1,
        abi_version: wrong_abi,
    }) {
        Err(ReasonError::Runtime(m)) => assert!(m.contains("does not start"), "{m}"),
        Err(e) => panic!("expected a runtime error, got {e:?}"),
        Ok(_) => panic!("a pool with the wrong ABI must not start"),
    }
}
