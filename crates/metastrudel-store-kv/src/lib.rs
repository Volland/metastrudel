//! What the durable Metastrudel stores share: everything about their format and
//! policy that does not touch redb or SQLite.
//!
//! The stores keep the same keys and records (design D5), check the same
//! header, order views and compactions by the same registry, hand the one
//! writer slot over by the same rules, and run the same retention policy. Each
//! keeps its own transactions, its crash handling and its table reads.
//!
//! This crate serves `metastrudel-store-redb` and `metastrudel-store-sqlite`;
//! its interface may change with them in any release.
#![forbid(unsafe_code)]

pub mod header;
pub mod index;
pub mod keys;
pub mod registry;
pub mod retention;
pub mod slot;

use metastrudel_core::identity::{blake3, weak8, HashFn};
use metastrudel_core::store::durable::OpenError;
use metastrudel_core::{Applied, StoreError};

/// Key/value pairs read from a table.
pub type Rows = Vec<(Vec<u8>, Vec<u8>)>;

pub fn hash_name(h: HashFn) -> &'static str {
    let probe = b"metastrudel/hash-name";
    if h(probe) == weak8(probe) {
        "weak8"
    } else if h(probe) == blake3(probe) {
        "blake3"
    } else {
        "custom"
    }
}

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn read_err(op: &'static str, e: impl std::fmt::Display) -> StoreError {
    StoreError::Storage { op, cause: e.to_string(), applied: Applied::No }
}

pub fn io_err(e: impl std::fmt::Display) -> OpenError {
    OpenError::Io(e.to_string())
}
