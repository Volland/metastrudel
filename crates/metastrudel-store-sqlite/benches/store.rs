//! Commit latency and open time on the SQLite store (add-persistent-stores 9.4).
use criterion::{criterion_group, criterion_main, Criterion};
use metastrudel_core::identity::blake3;
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_store_conformance::bench;
use metastrudel_store_sqlite::SqliteStore;

fn benches(c: &mut Criterion) {
    let dir = tempfile::tempdir().expect("a scratch directory");
    let mut k = 0;
    bench::commit_latency(c, "sqlite", |clock| {
        k += 1;
        SqliteStore::open(&dir.path().join(format!("commit-{k}.sqlite")), clock, blake3).expect("open").0
    });
    bench::open_time::<SqliteStore>(c, "sqlite", |n| dir.path().join(format!("open-{n}.sqlite")));
}

criterion_group!(store, benches);
criterion_main!(store);
