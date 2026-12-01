//! Metastrudel core: kernel types, both codecs, content identity, the store
//! traits and the single commit driver (`kernel`). No I/O, no clock and no
//! randomness. Mirrors `lean/Metastrudel` function for function; the Lean
//! source is normative (ADR 0027).

pub mod codec;
pub mod identity;
pub mod kernel;
pub mod prelude;
pub mod store;
pub mod types;

pub use identity::{HashFn, KeyEntry};
pub use kernel::{CheckedDelta, Delta, Op, RuleId, Source, Violation};
pub use store::*;
pub use types::*;
