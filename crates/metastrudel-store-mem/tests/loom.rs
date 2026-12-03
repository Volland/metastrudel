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

// @tg: verifies:: [[openspec:store#Streaming scans#A drained stream equals the scan]] {level: integration}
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
