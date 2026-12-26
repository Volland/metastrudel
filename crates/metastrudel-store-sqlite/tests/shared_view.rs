//! One view read from several threads, as the query engine and the parallel checker do.

use metastrudel_core::identity::blake3;
use metastrudel_core::prelude;
use metastrudel_core::store::{NoopChecker, OpenDurable, ReadView, Store, WriteTx};
use metastrudel_core::types::{Id, NewElement, ScanPattern, Term};
use metastrudel_store_sqlite::SqliteStore;
use std::sync::Arc;

struct Fixed;
impl metastrudel_core::Clock for Fixed {
    fn now(&self) -> i64 {
        1_000
    }
}

const CTX: Id = Id(90_000);
const N: u128 = 300;

#[test]
fn threads_share_one_view() {
    let dir = tempfile::tempdir().unwrap();
    let (store, _) = SqliteStore::open(&dir.path().join("db"), Arc::new(Fixed), blake3).unwrap();
    let atom = |id, ty| NewElement { id, home: prelude::ROOT, ty, link: None, valid: None };
    let mut tx = store.write().unwrap();
    tx.put(atom(CTX, prelude::CONTEXT));
    // members by a link, not by home: the scan then reads the view again for each candidate
    for i in 0..N {
        tx.put(atom(Id(91_000 + i), prelude::TYPE));
        tx.put(NewElement {
            link: Some((CTX, Term::Ref(Id(91_000 + i)))),
            ..atom(Id(95_000 + i), prelude::MEMBERSHIP)
        });
    }
    metastrudel_core::kernel::commit(tx, &NoopChecker).unwrap();
    let view = store.view(metastrudel_core::AsOf::Now).unwrap();
    let pat = ScanPattern { member_of: Some(CTX), ..Default::default() };
    let members = || {
        let mut ids: Vec<Id> = view.scan(&pat).map(|e| e.unwrap().id).collect();
        ids.sort();
        ids
    };
    let expected: Vec<Id> = (0..N).map(|i| Id(91_000 + i)).collect();
    std::thread::scope(|s| {
        for _ in 0..8 {
            s.spawn(|| {
                assert_eq!(members(), expected);
                // two scans open at once on one thread do not wait for each other
                let (a, b) = (view.scan(&pat), view.scan(&pat));
                assert!(a.zip(b).all(|(x, y)| x.unwrap() == y.unwrap()));
            });
        }
    });
}
