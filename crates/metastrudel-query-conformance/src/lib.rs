//! Query conformance: `run_all` replays every query vector of
//! `testvectors/v2/query/` through the planner and executor and runs every
//! `query` requirement test that reads a store, against one store
//! (change `add-query-engine`, task 11.1).

pub mod fixture;
pub mod replay;
pub mod tests;

use metastrudel_core::{Clock, OpenStore, Store};
use metastrudel_store_conformance::suite::{default_hash, Make, Test};
use std::sync::Arc;

/// The query requirement tests, by name.
pub fn all<S: Store>() -> Vec<(&'static str, Test<S>)> {
    use tests::*;
    vec![
        ("query_vector_replay", query_vector_replay::<S>),
        ("limit_returns_a_subset", limit_returns_a_subset::<S>),
        ("limit_above_the_answer_count", limit_above_the_answer_count::<S>),
        ("limit_equal_to_the_answer_count", limit_equal_to_the_answer_count::<S>),
        ("cancellation_wins_over_the_version_limit", cancellation_wins_over_the_version_limit::<S>),
        ("store_fault_ends_the_run_failed", store_fault_ends_the_run_failed::<S>),
        ("version_budget_ends_the_run", version_budget_ends_the_run::<S>),
        ("negation_probes_count_as_received", negation_probes_count_as_received::<S>),
        ("default_version_limit", default_version_limit::<S>),
        ("cancel_during_a_long_scan", cancel_during_a_long_scan::<S>),
        ("first_answer_comes_early", first_answer_comes_early::<S>),
        ("owners_items", owners_items::<S>),
        ("commit_during_a_run_is_not_seen", commit_during_a_run_is_not_seen::<S>),
        ("planning_reads_nothing", planning_reads_nothing::<S>),
        ("planning_a_sugared_query_reads_only_the_closure", planning_a_sugared_query_reads_only_the_closure::<S>),
        ("negation_before_its_binder_is_safe", negation_before_its_binder_is_safe::<S>),
        ("equality_binds_in_any_order", equality_binds_in_any_order::<S>),
        ("open_and_closed_contexts_answer_alike", open_and_closed_contexts_answer_alike::<S>),
        ("later_retract_leaves_a_past_run_unchanged", later_retract_leaves_a_past_run_unchanged::<S>),
    ]
}

/// Run every query vector and every query requirement test against the
/// store `S`, opened with the default hash; panics naming the first failure.
// @tg: implements:: [[openspec:query#Query vectors]]
// @tg: implements:: [[openspec:query#Query conformance across stores]]
pub fn run_all<S: OpenStore>() {
    let hash = default_hash();
    run_all_with::<S>(&move |clock: Arc<dyn Clock>| S::open(clock, hash));
}

/// [`run_all`] for a store opened by `make`, which must return a fresh,
/// empty store with the default hash on each call: a durable store creates
/// a new database (add-persistent-stores 11.4).
pub fn run_all_with<S: Store>(make: Make<S>) {
    for (name, test) in all::<S>() {
        eprintln!("query conformance: {name}");
        test(make);
    }
}
