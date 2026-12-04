//! The store conformance suite (design D7): `run_all` takes a store
//! constructor and checks every store requirement against it, including a
//! replay of every vector of `testvectors/v1`. A store that declares
//! durability is tested with `run_all_durable` and a [`durable::DurableFixture`].

#[cfg(feature = "bench")]
pub mod bench;
pub mod compaction;
pub mod child;
pub mod crash;
pub mod durable;
pub mod durable_diff;
pub mod durable_faults;
pub mod durable_retention;
pub mod durable_tests;
pub mod query_store;
pub mod scenarios;
pub mod suite;
pub mod vectors;

pub use durable::{run_all_durable, DurableFixture, FaultKind, FaultPlan};
pub use suite::{run_all, run_store_tests, Harness, ScriptedClock};
