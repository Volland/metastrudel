//! The store contract and the durable tests on the SQLite store (task 8.1).
mod fixture;
use fixture::SqliteFixture;
use metastrudel_store_conformance::run_all_durable;

// @tg: verifies:: [[openspec:persistence#SQLite store]] {level: integration}
// @tg: verifies:: [[openspec:persistence#SQLite store#SQLite store passes conformance]] {level: integration}
#[test]
fn sqlite_store_passes_the_durable_suite() {
    let names = run_all_durable(SqliteFixture::default());
    if std::env::var("METASTRUDEL_DURABLE_ONLY").is_err() {
        assert!(names.contains(&"reopen_keeps_the_store"), "{names:?}");
    }
}
