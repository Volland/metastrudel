//! The M3 query conformance suite on the Redb store (add-persistent-stores 11.4):
//! every test opens a fresh database.
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_core::Clock;
use metastrudel_store_conformance::durable::Scratch;
use metastrudel_store_conformance::suite::default_hash;
use metastrudel_store_redb::RedbStore;
use std::sync::Arc;

// @tg: verifies:: [[openspec:query#Query conformance across stores]] {level: integration}
#[test]
fn redb_store_passes_query_conformance() {
    let scratch = Scratch::new("redb-query");
    let make = |clock: Arc<dyn Clock>| {
        RedbStore::open(&scratch.dir().join("metastrudel.redb"), clock, default_hash()).expect("a fresh database").0
    };
    metastrudel_query_conformance::run_all_with::<RedbStore>(&make);
}
