//! The query conformance suite on the in-memory store (add-query-engine task 11.1).
use metastrudel_store_mem::MemStore;

// @tg: verifies:: [[openspec:query#Query conformance across stores#In-memory store passes query conformance]] {level: integration}
#[test]
fn in_memory_store_passes_query_conformance() {
    metastrudel_query_conformance::run_all::<MemStore>();
}
