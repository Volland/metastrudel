//! Benchmarks shared by the stores (add-persistent-stores 9.4): commit latency
//! and open time at 10,000 and 100,000 Elements, for the open question on
//! bounded commit cost. Each store's `benches/store.rs` calls these with its
//! own constructor; `cargo bench` writes the numbers to `target/criterion`.
use crate::child::commit_ops;
use crate::suite::{atom, ScriptedClock, PERSON};
use criterion::{BenchmarkId, Criterion};
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_core::*;
use std::cell::Cell;
use std::path::Path;
use std::sync::Arc;

/// The sizes measured.
pub const SIZES: [u64; 2] = [10_000, 100_000];

fn el(i: u64) -> Id {
    Id(10_000_000 + i as u128)
}

/// Commit the schema and `n` Atoms in commits of 10,000; returns the last commit time.
pub fn fill<S: Store>(s: &S, clock: &ScriptedClock, n: u64) -> Timestamp {
    let mut t = commit_ops(s, clock, &[atom(PERSON, p::ROOT, p::TYPE)], 10).expect("schema").tx;
    let mut i = 0;
    while i < n {
        let d: Vec<Op> = (i..(i + 10_000).min(n)).map(|k| atom(el(k), p::ROOT, PERSON)).collect();
        t = commit_ops(s, clock, &d, t + 1).expect("fill").tx;
        i += 10_000;
    }
    t
}

/// The latency of committing one Atom to a store that holds `n` Elements.
pub fn commit_latency<S: Store>(c: &mut Criterion, store: &str, mut fresh: impl FnMut(Arc<ScriptedClock>) -> S) {
    let mut g = c.benchmark_group(format!("{store}/commit"));
    g.sample_size(30);
    for n in SIZES {
        let clock = ScriptedClock::new(0);
        let s = fresh(clock.clone());
        let t = Cell::new(fill(&s, &clock, n));
        let next = Cell::new(n);
        g.bench_with_input(BenchmarkId::from_parameter(n), &n, |b, _| {
            b.iter(|| {
                let (k, at) = (next.get(), t.get() + 1);
                next.set(k + 1);
                t.set(commit_ops(&s, &clock, &[atom(el(k), p::ROOT, PERSON)], at).expect("commit").tx);
            })
        });
    }
    g.finish();
}

/// The time to open, and close, a durable database at `path_for(n)` that holds `n` Elements.
pub fn open_time<S: OpenDurable>(c: &mut Criterion, store: &str, path_for: impl Fn(u64) -> std::path::PathBuf) {
    let mut g = c.benchmark_group(format!("{store}/open"));
    g.sample_size(10);
    for n in SIZES {
        let path = path_for(n);
        build::<S>(&path, n);
        g.bench_with_input(BenchmarkId::from_parameter(n), &n, |b, _| {
            b.iter(|| {
                let (s, _) = S::open(&path, ScriptedClock::new(0), metastrudel_core::identity::blake3).expect("open");
                s.close().expect("close");
            })
        });
    }
    g.finish();
}

fn build<S: OpenDurable>(path: &Path, n: u64) {
    let clock = ScriptedClock::new(0);
    let (s, _) = S::open(path, clock.clone(), metastrudel_core::identity::blake3).expect("create");
    fill(&s, &clock, n);
    s.close().expect("close");
}
