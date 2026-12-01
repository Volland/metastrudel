//! The in-memory store against the whole conformance suite.
use metastrudel_core::identity::blake3;
use metastrudel_core::{OpenStore, Store};
use metastrudel_store_mem::MemStore;

// @tg: verifies:: [[openspec:store#In-memory store#In-memory store passes conformance]] {level: integration}
#[test]
fn in_memory_store_passes_conformance() {
    metastrudel_store_conformance::run_all(|clock| MemStore::open(clock, blake3));
}

// @tg: verifies:: [[openspec:store#Durability is declared#Durability is declared]] {level: unit}
#[test]
fn in_memory_store_is_not_durable() {
    let s = MemStore::new(metastrudel_store_conformance::ScriptedClock::new(0));
    assert!(!s.durable());
}
