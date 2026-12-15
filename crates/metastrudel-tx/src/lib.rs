//! `metastrudel-tx`: the composed Checker of add-certified-checking (design D5). The tx guard, the
//! FastChecker and the ElpiChecker run in this order and the first non-empty result is the
//! commit's violations (`txCheck` in `lean/Metastrudel/Check/Tx.lean`).

mod checker;
pub mod guard;
pub mod ledger;
pub mod obligations;

pub use checker::{SharedCodec, TxChecker, Writer, TX};
