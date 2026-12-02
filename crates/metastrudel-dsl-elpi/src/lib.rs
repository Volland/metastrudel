//! The Metastrudel DSL front end (design D10 of the query codec).
//!
//! It will hold `ElpiFrontend`, which implements
//! [`metastrudel_core::query::Frontend`]: `compile` is `parse` then `encode`
//! through `metastrudel-codec`, with every unknown name reported together
//! (task 8.2).

pub use metastrudel_core::query::Frontend;
