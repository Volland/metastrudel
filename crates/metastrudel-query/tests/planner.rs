//! Golden plans (add-query-engine task 8.2). The planning-cost scenarios,
//! which read a store, are in `metastrudel-query-conformance`.
mod common;
use common::*;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::*;
use metastrudel_query::{Access, Planner, SlotName, Step};
use std::cell::Cell;

/// Statistics given by a function, counting what the planner asks.
struct Fixed<F: Fn(&ScanPattern) -> u64> {
    f: F,
    asked: Cell<usize>,
    distinct_asked: Cell<usize>,
}

impl<F: Fn(&ScanPattern) -> u64> Fixed<F> {
    fn new(f: F) -> Self {
        Fixed { f, asked: Cell::new(0), distinct_asked: Cell::new(0) }
    }
}

impl<F: Fn(&ScanPattern) -> u64> Stats for Fixed<F> {
    fn versions(&self) -> u64 {
        100_000
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        self.asked.set(self.asked.get() + 1);
        (self.f)(p)
    }
    fn distinct(&self, _k: IndexKey) -> u64 {
        self.distinct_asked.set(self.distinct_asked.get() + 1);
        1_000
    }
}

fn shape(steps: &[Step]) -> Vec<(usize, Option<Access>)> {
    steps
        .iter()
        .map(|s| match s {
            Step::Match { goal, access, .. } => (*goal, Some(access.clone())),
            st => (st.goal(), None),
        })
        .collect()
}

// @tg: verifies:: [[openspec:query#Planner order#Selective constant goes first]] {level: unit}
#[test]
fn selective_constant_goes_first() {
    let stats = Fixed::new(|p| match (p.ty, &p.object) {
        (Some(TyFilter::WithSubtypes(t)), Some(Term::Ref(a))) if t == OWNER && *a == ALICE => 10,
        (Some(TyFilter::WithSubtypes(t)), _) if t == ITEM => 100_000,
        _ => 100_000,
    });
    // item E A, owner E alice
    let query = q(&[1], vec![lk(ITEM, Z, Y), lk(OWNER, Z, t(ALICE))]).annotate();
    let plan = Planner::new(&stats).plan(&query).unwrap();
    assert_eq!(
        shape(&plan.steps),
        vec![
            (1, Some(Access::Scan(vec![SlotName::Type, SlotName::Object]))),
            (0, Some(Access::Scan(vec![SlotName::Type, SlotName::Subject]))),
        ]
    );
}

// @tg: verifies:: [[openspec:query#Planner order#Ties keep goal order]] {level: unit}
#[test]
fn ties_keep_goal_order() {
    let stats = Fixed::new(|_| 500);
    let query = q(&[0, 1], vec![person(X), el(Y, Slot::Any, t(OWNS), Slot::Any, Slot::Any)]).annotate();
    let plan = Planner::new(&stats).plan(&query).unwrap();
    assert_eq!(plan.steps.iter().map(Step::goal).collect::<Vec<_>>(), vec![0, 1]);
}

// @tg: verifies:: [[openspec:query#Planner cost and access paths#Bound id becomes a lookup]] {level: unit}
#[test]
fn bound_id_becomes_a_lookup() {
    let stats = Fixed::new(|_| 1_000);
    // name X N, el X _ _ _ _
    let query = q(&[0, 1], vec![lk(NAME, X, Y), el(X, Slot::Any, Slot::Any, Slot::Any, Slot::Any)]).annotate();
    let plan = Planner::new(&stats).plan(&query).unwrap();
    assert_eq!(shape(&plan.steps)[1], (1, Some(Access::Lookup)));
}
