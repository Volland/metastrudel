//! The store contract and the durable tests on the redb store (task 7.1).
use metastrudel_core::identity::HashFn;
use metastrudel_core::store::durable::OpenOptions;
use metastrudel_core::*;
#[cfg(not(feature = "fault-injection"))]
use metastrudel_store_conformance::durable::NoFaults;
#[cfg(feature = "fault-injection")]
use metastrudel_store_conformance::{durable::SyncGate, FaultKind};
use metastrudel_store_conformance::{run_all_durable, DurableFixture, FaultPlan};
use metastrudel_store_redb::{keys, RedbStore};
use redb::{ReadableTable, TableDefinition};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

const META: TableDefinition<&[u8], &[u8]> = TableDefinition::new("meta");
const VERSIONS: TableDefinition<&[u8], &[u8]> = TableDefinition::new("versions");

fn file(dir: &Path) -> PathBuf {
    dir.join("metastrudel.redb")
}

/// The redb fixture: with `fault-injection`, every database it opens goes
/// through one fault layer.
#[derive(Default)]
struct RedbFixture {
    #[cfg(feature = "fault-injection")]
    faults: Plan,
}

#[cfg(feature = "fault-injection")]
#[derive(Default)]
struct Plan(Arc<metastrudel_store_redb::fault::Faults>);

#[cfg(feature = "fault-injection")]
impl FaultPlan for Plan {
    fn fail_write(&self, n: u64, kind: FaultKind) {
        self.0.fail_write(n, kind == FaultKind::DiskFull)
    }
    fn fail_read(&self, n: u64) {
        self.0.fail_read(n)
    }
    fn fail_sync(&self, n: u64) {
        self.0.fail_sync(n)
    }
    fn hold_sync(&self) -> SyncGate {
        self.0.hold_sync();
        let f = self.0.clone();
        SyncGate::new(move || f.release_sync())
    }
    fn drop_unsynced(&self) {
        self.0.drop_unsynced()
    }
    fn keep_unsynced_subset(&self, seed: u64) {
        self.0.keep_unsynced_subset(seed)
    }
    fn tear_last_unsynced(&self, sector: usize) {
        self.0.tear_last_unsynced(sector)
    }
    fn clear(&self) {
        self.0.clear()
    }
    fn writes(&self) -> u64 {
        self.0.writes()
    }
}

impl DurableFixture for RedbFixture {
    type S = RedbStore;
    fn open_with(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions) -> Result<(RedbStore, OpenReport), OpenError> {
        #[cfg(feature = "fault-injection")]
        let hook: Option<Arc<dyn metastrudel_store_redb::backend::FaultHook>> = Some(self.faults.0.clone());
        #[cfg(not(feature = "fault-injection"))]
        let hook = None;
        RedbStore::open_with_hook(&file(dir), clock, hash, opts, hook)
    }
    fn kind(&self) -> &'static str {
        "redb"
    }
    fn faults(&self) -> &dyn FaultPlan {
        #[cfg(feature = "fault-injection")]
        return &self.faults;
        #[cfg(not(feature = "fault-injection"))]
        &NoFaults
    }
    fn file(&self, dir: &Path) -> PathBuf {
        file(dir)
    }
    fn leftover_create(&self, dir: &Path) -> PathBuf {
        dir.join("metastrudel.redb.creating-1-1")
    }
    fn header(&self, dir: &Path) -> BTreeMap<String, String> {
        let db = redb::Database::open(file(dir)).unwrap();
        let r = db.begin_read().unwrap();
        let t = r.open_table(META).unwrap();
        t.iter()
            .unwrap()
            .map(|row| {
                let (k, v) = row.unwrap();
                (String::from_utf8_lossy(k.value()).into_owned(), String::from_utf8_lossy(v.value()).into_owned())
            })
            .collect()
    }
    fn set_header(&self, dir: &Path, field: &str, value: &str) {
        let db = redb::Database::open(file(dir)).unwrap();
        let w = db.begin_write().unwrap();
        w.open_table(META).unwrap().insert(field.as_bytes(), value.as_bytes()).unwrap();
        w.commit().unwrap();
    }
    fn clear_indexes(&self, dir: &Path) {
        let db = redb::Database::open(file(dir)).unwrap();
        let w = db.begin_write().unwrap();
        for name in ["spo", "ops", "by_home", "by_type", "members", "by_tx", "commits"] {
            let t: TableDefinition<&[u8], &[u8]> = TableDefinition::new(name);
            w.delete_table(t).unwrap();
        }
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
                (id, start, v.value().to_vec())
            })
            .collect()
    }
    fn set_record(&self, dir: &Path, id: Id, start: Timestamp, raw: &[u8]) {
        let db = redb::Database::open(file(dir)).unwrap();
        let w = db.begin_write().unwrap();
        w.open_table(VERSIONS).unwrap().insert(keys::version(id, start).as_slice(), raw).unwrap();
        w.commit().unwrap();
    }
    fn remove_records(&self, dir: &Path, ids: &[Id]) {
        let db = redb::Database::open(file(dir)).unwrap();
        let w = db.begin_write().unwrap();
        {
            let mut t = w.open_table(VERSIONS).unwrap();
            let doomed: Vec<Vec<u8>> = t
                .iter()
                .unwrap()
                .map(|row| row.unwrap().0.value().to_vec())
                .filter(|k| ids.contains(&keys::tail(k).0))
                .collect();
            for k in doomed {
                t.remove(k.as_slice()).unwrap();
            }
        }
        w.commit().unwrap();
    }
    fn add_stale_index_entry(&self, dir: &Path) {
        const OPS: TableDefinition<&[u8], &[u8]> = TableDefinition::new("ops");
        let db = redb::Database::open(file(dir)).unwrap();
        let w = db.begin_write().unwrap();
        let k = keys::ops(&Term::Val(Value::str("ghost")), Id(70_003), Id(70_001), Id(99_999), 20);
        w.open_table(OPS).unwrap().insert(k.as_slice(), &[][..]).unwrap();
        w.commit().unwrap();
    }
}

// @tg: verifies:: [[openspec:persistence#Redb store]] {level: integration}
// @tg: verifies:: [[openspec:persistence#Redb store#Redb store passes conformance]] {level: integration}
#[test]
fn redb_store_passes_the_durable_suite() {
    let names = run_all_durable(RedbFixture::default());
    if std::env::var("METASTRUDEL_DURABLE_ONLY").is_err() {
        assert!(names.contains(&"reopen_keeps_the_store"), "{names:?}");
    }
}
