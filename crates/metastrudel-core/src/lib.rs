//! Metastrudel core: kernel types, both codecs, content identity, the store
//! traits and the single commit driver (`kernel`). No I/O, no clock and no
//! randomness. Mirrors `lean/Metastrudel` function for function; the Lean
//! source is normative (ADR 0027).

pub mod codec;
pub mod identity;
pub mod kernel;
pub mod pattern;
pub mod prelude;
pub mod query;
pub mod reason;
pub mod store;
pub mod types;
pub mod vocab;

pub use identity::{HashFn, KeyEntry};
pub use kernel::{CheckedDelta, CheckerRuleId, Delta, DryRun, Op, Rule, RuleId, Source, TypingRuleId, Violation};
pub use store::*;
pub use types::*;
