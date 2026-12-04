//! Commit latency on the in-memory store (add-persistent-stores 9.4); it has no open.
use criterion::{criterion_group, criterion_main, Criterion};
use metastrudel_core::identity::blake3;
use metastrudel_core::OpenStore;
use metastrudel_store_conformance::bench;
use metastrudel_store_mem::MemStore;

fn benches(c: &mut Criterion) {
    bench::commit_latency(c, "mem", |clock| MemStore::open(clock, blake3));
}

criterion_group!(store, benches);
criterion_main!(store);
