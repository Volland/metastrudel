//! The store contract and the durable tests on the redb store (task 7.1).
mod fixture;
use fixture::RedbFixture;
use metastrudel_store_conformance::run_all_durable;

// @tg: verifies:: [[openspec:persistence#Redb store]] {level: integration}
// @tg: verifies:: [[openspec:persistence#Redb store#Redb store passes conformance]] {level: integration}
#[test]
fn redb_store_passes_the_durable_suite() {
    let names = run_all_durable(RedbFixture::default());
    if std::env::var("METASTRUDEL_DURABLE_ONLY").is_err() {
        assert!(names.contains(&"reopen_keeps_the_store"), "{names:?}");
    }
}
