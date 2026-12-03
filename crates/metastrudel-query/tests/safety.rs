//! Safety, Calls and arguments (add-query-engine task 8.1), with the queries
//! of `EvalTests.lean`. The scenarios that run a query over a store are in
//! `metastrudel-query-conformance`.
mod common;
use common::*;
use metastrudel_core::query::engine::{builtin, CmpOp, EngineError, Goal, Match, Slot};
use metastrudel_query::{bound_set, prepare};

fn not(body: Vec<Goal>) -> Goal {
    Goal::Not { locals: vec![], body }
}

// @tg: verifies:: [[openspec:query#Safe queries#Answer variable only under negation]] {level: unit}
#[test]
fn answer_variable_only_under_negation() {
    let query = q(&[1], vec![person(X), not(vec![lk(MANAGER, X, Y)])]);
    assert_eq!(prepare(&vec![], &query), Err(EngineError::UnsafeVariable(1)));
}

// @tg: verifies:: [[openspec:query#Safe queries#Comparison on an unbound variable]] {level: unit}
#[test]
fn comparison_on_an_unbound_variable() {
    let query = q(&[0], vec![person(X), Goal::Cmp(CmpOp::Ne, Y, Slot::Term(s("")))]);
    assert_eq!(prepare(&vec![], &query), Err(EngineError::UnsafeVariable(1)));
}

// @tg: verifies:: [[openspec:query#Safe queries#Scope variable bound only inside its own scope]] {level: unit}
#[test]
fn scope_variable_bound_only_inside_its_own_scope() {
    let query = q(&[0], vec![Goal::Scoped(X, vec![el(X, Slot::Any, t(metastrudel_core::prelude::CONTEXT), Slot::Any, Slot::Any)])]);
    assert_eq!(prepare(&vec![], &query), Err(EngineError::UnsafeVariable(0)));
}

// @tg: verifies:: [[openspec:query#Safe queries#Scope variable bound only inside a nested scope]] {level: unit}
#[test]
fn scope_variable_bound_only_inside_a_nested_scope() {
    let inner = Goal::Scoped(X, vec![el(Slot::Any, X, t(PERSON), Slot::Any, Slot::Any)]);
    let query = q(&[0], vec![Goal::Scoped(t(TEAM42), vec![inner])]);
    assert_eq!(prepare(&vec![], &query), Err(EngineError::UnsafeVariable(0)));
}

// @tg: verifies:: [[openspec:query#Safe queries#Scope variables bound in each other's scopes]] {level: unit}
#[test]
fn scope_variables_bound_in_each_others_scopes() {
    let a = Goal::Scoped(X, vec![el(Slot::Any, Slot::Any, t(PERSON), Y, Slot::Any)]);
    let b = Goal::Scoped(Y, vec![el(X, Slot::Any, Slot::Any, Slot::Any, Slot::Any)]);
    let query = q(&[0, 1], vec![a, b]);
    assert_eq!(prepare(&vec![], &query), Err(EngineError::UnsafeVariable(0)));
    assert_eq!(metastrudel_query::safe::stuck(&query.annotate()), Some(0));
}

// @tg: verifies:: [[openspec:query#Subtype closure in a Match#Closure on an open type slot is refused]] {level: unit}
#[test]
fn closure_on_an_open_type_slot_is_refused() {
    let query = q(&[0], vec![Goal::Match(Match { id: X, with_subtypes: true, ..Default::default() })]);
    assert!(matches!(prepare(&vec![], &query), Err(EngineError::UnsupportedGoal(_))));
}

// @tg: verifies:: [[openspec:query#Unknown arguments are refused#Argument for an unknown variable]] {level: unit}
#[test]
fn argument_for_an_unknown_variable() {
    let query = q(&[0, 1], vec![lk(OWNER, Z, X), lk(ITEM, Z, Y)]);
    assert_eq!(prepare(&vec![(2, r(E1))], &query), Err(EngineError::UnknownArgument(2)));
}

// name X N, not (manager X Y, Y != N): X and N bound, Y bound only inside.
// @tg: verifies:: [[openspec:query#Bound variables#Bound variables flow into a negation]] {level: unit}
#[test]
fn bound_variables_flow_into_a_negation() {
    let inner = vec![lk(MANAGER, X, Z), Goal::Cmp(CmpOp::Ne, Z, Y)];
    let outer = vec![lk(NAME, X, Y), Goal::Not { locals: vec![2], body: inner.clone() }];
    assert_eq!(bound_set(&[], &outer), vec![0, 1]);
    assert_eq!(bound_set(&[0, 1], &inner), vec![0, 1, 0, 2]);
}

// @tg: verifies:: [[openspec:query#Calls need a reasoner#Derived typing is refused]] {level: unit}
#[test]
fn derived_typing_is_refused() {
    let query = q(&[0], vec![person(X), Goal::Call(builtin::OF, vec![Slot::Any, X, t(PERSON)])]);
    assert_eq!(prepare(&vec![], &query), Err(EngineError::CallNeedsReasoner(builtin::OF)));
    let mut planner = metastrudel_query::Planner::new(&NoStats);
    assert_eq!(planner.plan(&query.clone().annotate()), Err(EngineError::CallNeedsReasoner(builtin::OF)));
}

/// Statistics that know nothing.
struct NoStats;
impl metastrudel_core::Stats for NoStats {
    fn versions(&self) -> u64 {
        0
    }
    fn estimate(&self, _p: &metastrudel_core::ScanPattern) -> u64 {
        0
    }
    fn distinct(&self, _k: metastrudel_core::IndexKey) -> u64 {
        1
    }
}
