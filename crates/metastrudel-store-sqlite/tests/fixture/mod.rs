//! The SQLite fixture of the durable suite, shared by the conformance and
//! differential tests.
#![allow(dead_code)]
use metastrudel_core::identity::HashFn;
use metastrudel_core::store::durable::OpenOptions;
use metastrudel_core::*;
#[cfg(not(feature = "fault-injection"))]
use metastrudel_store_conformance::durable::NoFaults;
#[cfg(feature = "fault-injection")]
use metastrudel_store_conformance::{durable::SyncGate, FaultKind};
use metastrudel_store_conformance::{DurableFixture, FaultPlan};
use metastrudel_store_sqlite::{keys, SqliteStore};
use rusqlite::Connection;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn file(dir: &Path) -> PathBuf {
    dir.join("metastrudel.sqlite")
}

/// A plain connection to the closed database in `dir`, for doctoring it.
fn db(dir: &Path) -> Connection {
    Connection::open(file(dir)).unwrap()
}

/// The SQLite fixture: with `fault-injection`, every database it opens goes
/// through one fault layer.
#[derive(Default)]
pub struct SqliteFixture {
    #[cfg(feature = "fault-injection")]
    faults: Plan,
}

#[cfg(feature = "fault-injection")]
struct Plan(Arc<metastrudel_store_sqlite::fault::Faults>);

#[cfg(feature = "fault-injection")]
impl Default for Plan {
    fn default() -> Plan {
        Plan(metastrudel_store_sqlite::fault::Faults::new())
    }
}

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

impl DurableFixture for SqliteFixture {
    type S = SqliteStore;
    fn open_with(&self, dir: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions) -> Result<(SqliteStore, OpenReport), OpenError> {
        #[cfg(feature = "fault-injection")]
        let hook: Option<Arc<dyn metastrudel_store_sqlite::backend::FaultHook>> = Some(self.faults.0.clone());
        #[cfg(not(feature = "fault-injection"))]
        let hook = None;
        SqliteStore::open_with_hook(&file(dir), clock, hash, opts, hook)
    }
    fn kind(&self) -> &'static str {
        "sqlite"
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
        dir.join("metastrudel.sqlite.creating-1-1")
    }
    fn header(&self, dir: &Path) -> BTreeMap<String, String> {
        let c = db(dir);
        let mut st = c.prepare("SELECT k, v FROM meta").unwrap();
        st.query_map([], |r| Ok((r.get(0)?, r.get(1)?))).unwrap().map(Result::unwrap).collect()
    }
    /// The change stays in the write-ahead log, not yet checkpointed, as a
    /// crash right after it would leave it: the store reads its header from
    /// the log too.
    fn set_header(&self, dir: &Path, field: &str, value: &str) {
        let c = db(dir);
        c.set_db_config(rusqlite::config::DbConfig::SQLITE_DBCONFIG_NO_CKPT_ON_CLOSE, true).unwrap();
        c.execute("INSERT OR REPLACE INTO meta (k, v) VALUES (?1, ?2)", [field, value]).unwrap();
    }
    fn clear_indexes(&self, dir: &Path) {
        let c = db(dir);
        for name in ["spo", "ops", "by_home", "by_type", "members", "by_tx", "commits"] {
            c.execute_batch(&format!("DROP TABLE {name}")).unwrap();
        }
    }
    fn primary_records(&self, dir: &Path) -> Vec<(Id, Timestamp, Vec<u8>)> {
        let c = db(dir);
        let mut st = c.prepare("SELECT k, v FROM versions ORDER BY k").unwrap();
        st.query_map([], |r| Ok((r.get::<_, Vec<u8>>(0)?, r.get::<_, Vec<u8>>(1)?)))
            .unwrap()
            .map(|row| {
                let (k, v) = row.unwrap();
                let (id, start) = keys::tail(&k);
                (id, start, v)
            })
            .collect()
    }
    fn set_record(&self, dir: &Path, id: Id, start: Timestamp, raw: &[u8]) {
        db(dir).execute("INSERT OR REPLACE INTO versions (k, v) VALUES (?1, ?2)", rusqlite::params![keys::version(id, start), raw]).unwrap();
    }
    fn remove_records(&self, dir: &Path, ids: &[Id]) {
        let c = db(dir);
        let doomed: Vec<Vec<u8>> = {
            let mut st = c.prepare("SELECT k FROM versions").unwrap();
            let all: Vec<Vec<u8>> = st.query_map([], |r| r.get(0)).unwrap().map(Result::unwrap).collect();
            all.into_iter().filter(|k| ids.contains(&keys::tail(k).0)).collect()
        };
        for k in doomed {
            c.execute("DELETE FROM versions WHERE k = ?1", [k]).unwrap();
        }
    }
    fn add_stale_index_entry(&self, dir: &Path) {
        let k = keys::ops(&Term::Val(Value::str("ghost")), Id(70_003), Id(70_001), Id(99_999), 20);
        db(dir).execute("INSERT INTO ops (k, v) VALUES (?1, x'')", [k]).unwrap();
    }
}
