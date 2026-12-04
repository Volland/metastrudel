//! The M3 query conformance suite on the SQLite store (add-persistent-stores 11.4):
//! every test opens a fresh database.
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_core::Clock;
use metastrudel_store_conformance::durable::Scratch;
use metastrudel_store_conformance::suite::default_hash;
use metastrudel_store_sqlite::SqliteStore;
use std::sync::Arc;

// @tg: verifies:: [[openspec:query#Query conformance across stores]] {level: integration}
#[test]
fn sqlite_store_passes_query_conformance() {
    let scratch = Scratch::new("sqlite-query");
    let make = |clock: Arc<dyn Clock>| {
        SqliteStore::open(&scratch.dir().join("metastrudel.sqlite"), clock, default_hash()).expect("a fresh database").0
    };
    metastrudel_query_conformance::run_all_with::<SqliteStore>(&make);
}
