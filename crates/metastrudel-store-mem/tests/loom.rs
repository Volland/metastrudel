//! Model-check one commit against two readers: every view shows all of the
//! commit or none of it. Run with `RUSTFLAGS="--cfg loom" cargo test -p
//! metastrudel-store-mem --test loom --release`.
#![cfg(loom)]

use loom::sync::Arc;
use loom::thread;
use metastrudel_core::identity::blake3;
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use metastrudel_store_conformance::ScriptedClock;
use metastrudel_store_mem::MemStore;

const A: Id = Id(80_001);
const B: Id = Id(80_002);

fn atom(id: Id) -> NewElement {
    NewElement {
        id,
        home: p::ROOT,
        ty: p::CONTEXT,
        link: None,
        valid: None,
    }
}

// @tg: verifies:: [[openspec:store#Atomic commit#Reader during a commit]] {level: integration}
#[test]
fn commit_is_all_or_nothing_for_readers() {
    let mut b = loom::model::Builder::new();
    b.preemption_bound = Some(3);
    b.check(|| {
        let store = Arc::new(MemStore::open(ScriptedClock::new(100), blake3));
        let readers: Vec<_> = (0..2)
            .map(|_| {
                let s = store.clone();
                thread::spawn(move || {
                    let v = s.view(AsOf::Tx(s.last_commit())).unwrap();
                    assert_eq!(
                        v.get(A).unwrap().is_some(),
                        v.get(B).unwrap().is_some(),
                        "a view saw half a commit"
                    );
                })
            })
            .collect();
        let mut tx = store.write().unwrap();
        tx.put(atom(A));
        tx.put(atom(B));
        kernel::commit(tx, &NoopChecker).unwrap();
        for r in readers {
            r.join().unwrap();
        }
        assert!(store.view(AsOf::Tx(100)).unwrap().get(A).unwrap().is_some());
    });
}

/// More atoms than one scan batch, so the scan takes its read lock twice.
const N: u128 = 70;

// a streaming scan with a commit between its batches
// @tg: verifies:: [[openspec:store#Streaming scans]] {level: integration}
#[test]
fn streaming_scan_interleaved_with_a_commit() {
    let mut b = loom::model::Builder::new();
    b.preemption_bound = Some(2);
    b.check(|| {
        let store = Arc::new(MemStore::open(ScriptedClock::new(100), blake3));
        let mut tx = store.write().unwrap();
        for i in 0..N {
            tx.put(atom(Id(81_000 + i)));
        }
        kernel::commit(tx, &NoopChecker).unwrap();
        let at = store.last_commit();
        let s = store.clone();
        let reader = thread::spawn(move || {
            let v = s.view(AsOf::Tx(at)).unwrap();
            let pat = ScanPattern { ty: Some(TyFilter::Exact(p::CONTEXT)), ..Default::default() };
            let ids: Vec<Id> = v.scan(&pat).map(|r| r.unwrap().id).filter(|i| i.0 >= 81_000).collect();
            assert_eq!(ids.len() as u128, N, "the scan saw the later commit or lost a version");
        });
        let mut tx = store.write().unwrap();
        for i in 0..N {
            tx.put(atom(Id(82_000 + i)));
        }
        kernel::commit(tx, &NoopChecker).unwrap();
        reader.join().unwrap();
    });
}

/* ---------- compaction (add-persistent-stores 5.2) ---------- */

const C: Id = Id(80_003);
const D: Id = Id(80_004);
const E: Id = Id(80_005);

/// t1: A and B; t2: A retracted; t3: C; t4: D; t5: E. Compaction to t4 removes A.
fn five_commits(store: &MemStore) -> [Timestamp; 5] {
    let mut ts = [0; 5];
    let steps: [Vec<Op>; 5] = [
        vec![Op::Assert(atom(A)), Op::Assert(atom(B))],
        vec![Op::Retract(A)],
        vec![Op::Assert(atom(C))],
        vec![Op::Assert(atom(D))],
        vec![Op::Assert(atom(E))],
    ];
    for (i, d) in steps.into_iter().enumerate() {
        let mut tx = store.write().unwrap();
        for o in d {
            match o {
                Op::Assert(n) => tx.put(n),
                Op::Retract(x) => tx.retract(x),
            }
        }
        ts[i] = kernel::commit(tx, &NoopChecker).unwrap().tx;
    }
    ts
}

fn reads(store: &MemStore, at: AsOf) -> Vec<Option<Element>> {
    let v = store.view(at).unwrap();
    [A, B, C, D, E].iter().map(|&x| v.get(x).unwrap()).collect()
}

// @tg: verifies:: [[openspec:store#Compaction is atomic#Readers during compaction]] {level: integration}
#[test]
fn readers_during_compaction() {
    let mut b = loom::model::Builder::new();
    b.preemption_bound = Some(2);
    b.check(|| {
        let store = Arc::new(MemStore::open(ScriptedClock::new(100), blake3));
        let ts = five_commits(&store);
        let h = ts[3];
        let want = (reads(&store, AsOf::Now), reads(&store, AsOf::Tx(h)));
        let readers: Vec<_> = (0..2)
            .map(|_| {
                let (s, want) = (store.clone(), want.clone());
                thread::spawn(move || {
                    assert_eq!(reads(&s, AsOf::Now), want.0, "a view as of now changed");
                    assert_eq!(reads(&s, AsOf::Tx(h)), want.1, "a view at the horizon changed");
                })
            })
            .collect();
        assert_eq!(store.compact(h), Ok(Compaction { horizon: h, removed: 1 }));
        for r in readers {
            r.join().unwrap();
        }
    });
}

// @tg: verifies:: [[openspec:store#Opening a view does not race with compaction#View opened while compaction reads the registry]] {level: integration}
#[test]
fn view_opened_while_compaction_reads_the_registry() {
    for above in [3, 4] {
        let mut b = loom::model::Builder::new();
        b.preemption_bound = Some(2);
        b.check(move || {
            let store = Arc::new(MemStore::open(ScriptedClock::new(100), blake3));
            let ts = five_commits(&store);
            let (t1, h, t_up) = (ts[0], ts[3], ts[above]);
            let s = store.clone();
            // a view below the target: it keeps every version it can see, or is refused
            let below = thread::spawn(move || match s.view(AsOf::Tx(t1)) {
                Ok(v) => {
                    let first = v.get(A).unwrap();
                    assert!(first.is_some());
                    thread::yield_now();
                    assert_eq!(v.get(A).unwrap(), first, "an open view lost a version");
                }
                Err(e) => assert_eq!(e, StoreError::CompactedView { asked: t1, horizon: h }),
            });
            let s = store.clone();
            // a view at or above the target always opens
            let up = thread::spawn(move || {
                let v = s.view(AsOf::Tx(t_up)).expect("a view at or above the target opens");
                assert!(v.get(B).unwrap().is_some());
            });
            let c = store.compact(h).unwrap();
            assert!(c.horizon == t1 || c.horizon == h, "{c:?}");
            below.join().unwrap();
            up.join().unwrap();
        });
    }
}
