//! The Datalog reasoner of change `add-reasoning` (design D6): a semi-naive,
//! stratified, demand-driven engine behind `metastrudel_core::reason::Reasoner`.
//!
//! This crate depends on `metastrudel-core` only: never on a store crate, a
//! query crate or the lean-elpi reasoner (`scripts/check-reasoner-deps.sh`
//! checks it in CI). It lowers rule bases with
//! `metastrudel_core::reason::fragment::lower`, compares Values with
//! `metastrudel_core::query::engine::cmp` and computes `of` through the
//! injected `metastrudel_core::reason::Typer`. The engine itself is task 5.1.

pub use metastrudel_core::reason;
