//! The query codec over the Lean exports (design D10 of the query codec).
//!
//! It will hold `wire` (the mirror of `Wire.lean`), `LeanCodec`, which
//! implements [`metastrudel_core::query::Codec`] through `metastrudel-lean-sys`,
//! `load`, `load_home`, `names` and `store_hints` (task 8.1). It is the only
//! crate that reads `q:` Elements.

pub use metastrudel_core::query::{Codec, CodecFailure};
