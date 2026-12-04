//! The store contract and the durable tests on the redb store (task 7.1).
use metastrudel_core::identity::HashFn;
use metastrudel_core::store::durable::{OpenDurable, OpenOptions};
use metastrudel_core::*;
use metastrudel_store_conformance::durable::NoFaults;
use metastrudel_store_conformance::{run_all_durable, DurableFixture, FaultPlan};
use metastrudel_store_redb::{keys, RedbStore};
use redb::{ReadableTable, TableDefinition};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const META: TableDefinition<&[u8], &[u8]> = TableDefinition::new("meta");
const VERSIONS: TableDefinition<&[u8], &[u8]> = TableDefinition::new("versions");

fn file(dir: &Path) -> PathBuf {
    dir.join("metastrudel.redb")
}

struct RedbFixture;

impl DurableFixture for RedbFixture {
    type S = RedbStore;
    fn open(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<(RedbStore, OpenReport), OpenError> {
        RedbStore::open_with(&file(dir), clock, hash, OpenOptions::default())
    }
    fn faults(&self) -> &dyn FaultPlan {
        &NoFaults
    }
    fn set_header(&self, dir: &Path, field: &str, value: &str) {
        let db = redb::Database::open(file(dir)).unwrap();
        let w = db.begin_write().unwrap();
        w.open_table(META).unwrap().insert(field.as_bytes(), value.as_bytes()).unwrap();
        w.commit().unwrap();
    }
    fn primary_records(&self, dir: &Path) -> Vec<(Id, Timestamp, Vec<u8>)> {
        let db = redb::Database::open(file(dir)).unwrap();
        let r = db.begin_read().unwrap();
        let t = r.open_table(VERSIONS).unwrap();
        t.iter()
            .unwrap()
            .map(|row| {
                let (k, v) = row.unwrap();
                let (id, start) = keys::tail(k.value());
                let v = v.value();
                (id, start, v[..v.len() - 4].to_vec())
            })
            .collect()
    }
}

// @tg: verifies:: [[openspec:persistence#Redb store]] {level: integration}
#[test]
fn redb_store_passes_the_durable_suite() {
    let names = run_all_durable(RedbFixture);
    assert!(names.contains(&"reopen_keeps_the_store"), "{names:?}");
}
