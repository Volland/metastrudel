//! The store conformance suite (design D7): `run_all` takes a store
//! constructor and checks every store requirement against it, including a
//! replay of every vector of `testvectors/v1`.

pub mod compaction;
pub mod query_store;
pub mod scenarios;
pub mod suite;
pub mod vectors;

pub use suite::{run_all, Harness, ScriptedClock};
