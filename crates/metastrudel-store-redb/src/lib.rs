//! Durable Metastrudel store on redb (add-persistent-stores, task 7.1).
//!
//! One database file, locked by the store before redb reads it (design D7),
//! holding the tables of design D5: the primary `versions` records (canonical
//! bytes and a CRC32C), six logical indexes, `by_tx` for history scans,
//! `commits` for the retention policy, and `meta` with the header. Every
//! commit and compaction is one redb write transaction with
//! `Durability::Immediate` (design D6); the in-process last commit, horizon and
//! last checker advance only after it returns, so no view sees a commit that
//! is not durable. Views read one redb read transaction and follow the
//! register-then-recheck protocol of design D2.
#![forbid(unsafe_code)]

pub mod backend;
#[cfg(feature = "fault-injection")]
pub mod fault;

use backend::{network_fs, FaultHook, IoStats, LockedFile, Overlay};
use metastrudel_core::identity::{blake3, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::*;
use metastrudel_core::*;
use metastrudel_store_kv::header::*;
use metastrudel_store_kv::index::*;
use metastrudel_store_kv::registry::{Registration, Registry};
use metastrudel_store_kv::retention::{retention_run, BatchHorizon, Maintained, PolicyThread, Retention};
use metastrudel_store_kv::slot::SlotGuard;
use metastrudel_store_kv::{hash_name, hex, io_err, read_err, Rows};
use redb::{Database, Durability, ReadTransaction, ReadableTable, ReadableTableMetadata, TableDefinition, WriteTransaction};
use std::collections::{BTreeMap, HashSet};
use std::ops::Bound;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, RwLock};

// Shared with the other durable store.
pub use metastrudel_store_kv::header::{FORMAT, IDENTITY, INDEX_SET, MAGIC, STORAGE};
pub use metastrudel_store_kv::keys;

type Def = TableDefinition<'static, &'static [u8], &'static [u8]>;

const META: Def = TableDefinition::new("meta");
const VERSIONS: Def = TableDefinition::new("versions");
const SPO: Def = TableDefinition::new("spo");
const OPS: Def = TableDefinition::new("ops");
const BY_HOME: Def = TableDefinition::new("by_home");
const BY_TYPE: Def = TableDefinition::new("by_type");
const MEMBERS: Def = TableDefinition::new("members");
const BY_TX: Def = TableDefinition::new("by_tx");
const COMMITS: Def = TableDefinition::new("commits");

/// The derived tables: dropped and rebuilt for an older index set (design D5).
const DERIVED: [Def; 7] = [SPO, OPS, BY_HOME, BY_TYPE, MEMBERS, BY_TX, COMMITS];

/// The store kind in the header.
pub const KIND: &str = "redb";

/* ---------- the header ---------- */

fn read_header(txn: &ReadTransaction) -> Result<Option<Header>, String> {
    let t = match txn.open_table(META) {
        Ok(t) => t,
        Err(redb::TableError::TableDoesNotExist(_)) => return Ok(None),
        Err(e) => return Err(e.to_string()),
    };
    let mut fields = BTreeMap::new();
    for r in t.iter().map_err(|e| e.to_string())? {
        let (k, v) = r.map_err(|e| e.to_string())?;
        fields.insert(String::from_utf8_lossy(k.value()).into_owned(), String::from_utf8_lossy(v.value()).into_owned());
    }
    Ok(Some(Header { fields }))
}

/* ---------- the store ---------- */

struct Shared {
    last: Timestamp,
    last_checker: Option<String>,
}

/// The state a redb store shares with its policy thread.
#[doc(hidden)]
pub struct StoreInner {
    /// Written only by `Database::compact` and by a reopen after a storage
    /// failure, which need it alone.
    db: RwLock<Database>,
    /// A second handle on the locked file: the lock lives while either does,
    /// so redb can be reopened on it after a failure.
    lock: std::fs::File,
    hook: Option<Arc<dyn FaultHook>>,
    path: PathBuf,
    clock: Arc<dyn Clock>,
    hash: HashFn,
    id: StoreId,
    retention: Retention,
    shared: RwLock<Shared>,
    registry: Arc<Registry>,
    poisoned: AtomicBool,
    touched: AtomicU64,
    stats: Arc<IoStats>,
    opts: OpenOptions,
    readers: Arc<AtomicU32>,
}

impl std::fmt::Debug for StoreInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RedbStore").field("path", &self.path).field("id", &self.id).finish_non_exhaustive()
    }
}

/// Write-side table handles, opened once per write transaction.
struct Tabs<'t> {
    meta: redb::Table<'t, &'static [u8], &'static [u8]>,
    versions: redb::Table<'t, &'static [u8], &'static [u8]>,
    spo: redb::Table<'t, &'static [u8], &'static [u8]>,
    ops: redb::Table<'t, &'static [u8], &'static [u8]>,
    by_home: redb::Table<'t, &'static [u8], &'static [u8]>,
    by_type: redb::Table<'t, &'static [u8], &'static [u8]>,
    members: redb::Table<'t, &'static [u8], &'static [u8]>,
    by_tx: redb::Table<'t, &'static [u8], &'static [u8]>,
    commits: redb::Table<'t, &'static [u8], &'static [u8]>,
    /// The changes to the planner statistics this transaction made, added
    /// to `meta` before it commits.
    counts: Counts,
}

fn tabs(w: &WriteTransaction) -> Result<Tabs<'_>, redb::TableError> {
    Ok(Tabs {
        meta: w.open_table(META)?,
        versions: w.open_table(VERSIONS)?,
        spo: w.open_table(SPO)?,
        ops: w.open_table(OPS)?,
        by_home: w.open_table(BY_HOME)?,
        by_type: w.open_table(BY_TYPE)?,
        members: w.open_table(MEMBERS)?,
        by_tx: w.open_table(BY_TX)?,
        commits: w.open_table(COMMITS)?,
        counts: Counts::default(),
    })
}

const EMPTY: &[u8] = &[];

/// The keys (and values) of `t` with prefix `prefix`, after `after`, at most `limit`.
fn prefix_range<T: ReadableTable<&'static [u8], &'static [u8]>>(
    t: &T,
    prefix: &[u8],
    after: Option<&[u8]>,
    limit: usize,
) -> Result<Rows, StoreError> {
    let lo: Bound<&[u8]> = match after {
        Some(a) => Bound::Excluded(a),
        None => Bound::Included(prefix),
    };
    let end = keys::prefix_end(prefix);
    let hi: Bound<&[u8]> = match &end {
        Some(e) => Bound::Excluded(e.as_slice()),
        None => Bound::Unbounded,
    };
    let mut out = Vec::new();
    for r in t.range::<&[u8]>((lo, hi)).map_err(|e| read_err("scan", e))? {
        let (k, v) = r.map_err(|e| read_err("scan", e))?;
        out.push((k.value().to_vec(), v.value().to_vec()));
        if out.len() >= limit {
            break;
        }
    }
    Ok(out)
}

/// The number of keys of `t` with prefix `prefix`, counted up to `cap`.
fn count_up_to<T: ReadableTable<&'static [u8], &'static [u8]>>(t: &T, prefix: &[u8], cap: u64) -> Result<u64, StoreError> {
    let end = keys::prefix_end(prefix);
    let hi: Bound<&[u8]> = end.as_deref().map_or(Bound::Unbounded, Bound::Excluded);
    let mut n = 0;
    for r in t.range::<&[u8]>((Bound::Included(prefix), hi)).map_err(|e| read_err("scan", e))? {
        r.map_err(|e| read_err("scan", e))?;
        n += 1;
        if n >= cap {
            break;
        }
    }
    Ok(n)
}

fn get_version<T: ReadableTable<&'static [u8], &'static [u8]>>(t: &T, key: (Id, Timestamp)) -> Result<Element, StoreError> {
    let k = keys::version(key.0, key.1);
    let g = t.get(k.as_slice()).map_err(|e| read_err("get", e))?.ok_or(StoreError::Corrupt { id: key.0, tx_start: key.1 })?;
    keys::read_record(key, g.value())
}

/// Every stored version of `id`.
fn versions_of<T: ReadableTable<&'static [u8], &'static [u8]>>(t: &T, id: Id) -> Result<Vec<Element>, StoreError> {
    prefix_range(t, &keys::id(id), None, usize::MAX)?
        .into_iter()
        .map(|(k, v)| keys::read_record((keys::read_id(&k), keys::read_ts(&k[keys::ID..])), &v))
        .collect()
}

/// Whether `t` is in the Membership family among live `sub_of` links
/// (`member-type` keeps it fixed while the type has live links).
fn is_membership_type_live(spo: &impl ReadableTable<&'static [u8], &'static [u8]>, versions: &impl ReadableTable<&'static [u8], &'static [u8]>, t: Id)
    -> Result<bool, StoreError> {
    let mut seen: HashSet<Id> = [t].into();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        if x == p::MEMBERSHIP {
            return Ok(true);
        }
        let prefix = keys::K::new().id(x).id(p::SUB_OF).done();
        for (k, _) in prefix_range(spo, &prefix, None, usize::MAX)? {
            let v = get_version(versions, keys::tail(&k))?;
            if v.live() {
                if let Some(o) = v.object_ref() {
                    if seen.insert(o) {
                        stack.push(o);
                    }
                }
            }
        }
    }
    Ok(false)
}

/// Insert a new version and its index entries.
fn insert(t: &mut Tabs<'_>, e: &Element) -> Result<(), StoreError> {
    let w = |e: redb::StorageError| read_err("commit", e);
    let (i, s) = (e.id, e.tx.start);
    let c = &mut t.counts.0;
    c[0] += 1;
    put_counted(&mut t.versions, &keys::version(i, s), &keys::record(e), Some(keys::ID), &mut c[1])?;
    put_counted(&mut t.by_home, &keys::by_home(e.home, e.ty, i, s), EMPTY, Some(keys::ID), &mut c[4])?;
    put_counted(&mut t.by_type, &keys::by_type(e.ty, i, s), EMPTY, Some(keys::ID), &mut c[5])?;
    put_counted(&mut t.members, &keys::members(e.home, i, i, s), EMPTY, Some(keys::ID), &mut c[6])?;
    t.by_tx.insert(keys::by_tx(s, EventKind::Assert, i, s).as_slice(), EMPTY).map_err(w)?;
    if let Some((sub, o)) = &e.link {
        put_counted(&mut t.spo, &keys::spo(*sub, e.ty, i, s), EMPTY, Some(keys::ID), &mut c[2])?;
        put_counted(&mut t.ops, &keys::ops(o, e.ty, *sub, i, s), EMPTY, None, &mut c[3])?;
        if let Term::Ref(x) = o {
            if is_membership_type_live(&t.spo, &t.versions, e.ty)? {
                put_counted(&mut t.members, &keys::members(*sub, *x, i, s), EMPTY, Some(keys::ID), &mut c[6])?;
            }
        }
    }
    Ok(())
}

/// Remove a version and every index entry it may have.
fn remove(t: &mut Tabs<'_>, e: &Element) -> Result<(), StoreError> {
    let w = |e: redb::StorageError| read_err("compact", e);
    let (i, s) = (e.id, e.tx.start);
    let c = &mut t.counts.0;
    if del_counted(&mut t.versions, &keys::version(i, s), Some(keys::ID), &mut c[1])? {
        c[0] -= 1;
    }
    del_counted(&mut t.by_home, &keys::by_home(e.home, e.ty, i, s), Some(keys::ID), &mut c[4])?;
    del_counted(&mut t.by_type, &keys::by_type(e.ty, i, s), Some(keys::ID), &mut c[5])?;
    del_counted(&mut t.members, &keys::members(e.home, i, i, s), Some(keys::ID), &mut c[6])?;
    t.by_tx.remove(keys::by_tx(s, EventKind::Assert, i, s).as_slice()).map_err(w)?;
    if let Some(end) = e.tx.end {
        t.by_tx.remove(keys::by_tx(end, EventKind::Retract, i, s).as_slice()).map_err(w)?;
    }
    if let Some((sub, o)) = &e.link {
        del_counted(&mut t.spo, &keys::spo(*sub, e.ty, i, s), Some(keys::ID), &mut c[2])?;
        del_counted(&mut t.ops, &keys::ops(o, e.ty, *sub, i, s), None, &mut c[3])?;
        if let Term::Ref(x) = o {
            del_counted(&mut t.members, &keys::members(*sub, *x, i, s), Some(keys::ID), &mut c[6])?;
        }
    }
    Ok(())
}

fn put_meta(t: &mut Tabs<'_>, k: &str, v: &str) -> Result<(), StoreError> {
    t.meta.insert(k.as_bytes(), v.as_bytes()).map_err(|e| read_err("commit", e))?;
    Ok(())
}

/* ---------- planner statistics ---------- */

/// Insert an entry, counting a key value that had no entry before.
fn put_counted(t: &mut redb::Table<'_, &'static [u8], &'static [u8]>, k: &[u8], v: &[u8], width: Option<usize>, n: &mut i64)
    -> Result<(), StoreError> {
    if prefix_range(t, key_value(k, width), None, 1)?.is_empty() {
        *n += 1;
    }
    t.insert(k, v).map_err(|e| read_err("commit", e))?;
    Ok(())
}

/// Remove an entry, uncounting a key value that has no entry left; whether it was there.
fn del_counted(t: &mut redb::Table<'_, &'static [u8], &'static [u8]>, k: &[u8], width: Option<usize>, n: &mut i64) -> Result<bool, StoreError> {
    let had = t.remove(k).map_err(|e| read_err("compact", e))?.is_some();
    if had && prefix_range(t, key_value(k, width), None, 1)?.is_empty() {
        *n -= 1;
    }
    Ok(had)
}

/// A statistic as `meta` holds it.
fn read_count<T: ReadableTable<&'static [u8], &'static [u8]>>(meta: &T, slot: usize) -> Option<u64> {
    let g = meta.get(COUNT_KEYS[slot].as_bytes()).ok()??;
    std::str::from_utf8(g.value()).ok()?.parse().ok()
}

/// Add the transaction's changes to the statistics in `meta`.
fn flush_counts(t: &mut Tabs<'_>) -> Result<(), StoreError> {
    let deltas = std::mem::take(&mut t.counts).0;
    for (slot, (key, d)) in COUNT_KEYS.iter().zip(deltas).enumerate() {
        if d != 0 {
            let n = read_count(&t.meta, slot).unwrap_or(0) as i64 + d;
            put_meta(t, key, &n.max(0).to_string())?;
        }
    }
    Ok(())
}

/// The number of distinct key values of `t`: one seek per value.
fn distinct_values<T: ReadableTable<&'static [u8], &'static [u8]>>(t: &T, width: Option<usize>) -> Result<u64, StoreError> {
    let e = |e| read_err("rebuild", e);
    let mut n = 0;
    let mut lo: Vec<u8> = Vec::new();
    loop {
        let first = match t.range::<&[u8]>(lo.as_slice()..).map_err(e)?.next() {
            None => break,
            Some(r) => r.map_err(e)?.0.value().to_vec(),
        };
        n += 1;
        match keys::prefix_end(key_value(&first, width)) {
            Some(end) => lo = end,
            None => break,
        }
    }
    Ok(n)
}

/// Count the statistics from the tables and write them to `meta`: on a rebuild.
fn recount(t: &mut Tabs<'_>) -> Result<(), StoreError> {
    let n = [
        t.versions.len().map_err(|e| read_err("rebuild", e))?,
        distinct_values(&t.versions, Some(keys::ID))?,
        distinct_values(&t.spo, Some(keys::ID))?,
        distinct_values(&t.ops, None)?,
        distinct_values(&t.by_home, Some(keys::ID))?,
        distinct_values(&t.by_type, Some(keys::ID))?,
        distinct_values(&t.members, Some(keys::ID))?,
    ];
    t.counts = Counts::default();
    for (k, v) in COUNT_KEYS.iter().zip(n) {
        put_meta(t, k, &v.to_string())?;
    }
    Ok(())
}

fn table_of<'a, 't>(t: &'a mut Tabs<'t>, name: &str) -> &'a mut redb::Table<'t, &'static [u8], &'static [u8]> {
    match name {
        "spo" => &mut t.spo,
        "ops" => &mut t.ops,
        "by_home" => &mut t.by_home,
        "by_type" => &mut t.by_type,
        "members" => &mut t.members,
        "by_tx" => &mut t.by_tx,
        "commits" => &mut t.commits,
        other => unreachable!("no derived table {other}"),
    }
}

impl StoreInner {
    /// The transaction time of the last commit.
    pub fn last_commit(&self) -> Timestamp {
        self.shared.read().unwrap().last
    }

    /// The compaction horizon.
    pub fn horizon(&self) -> Timestamp {
        self.registry.horizon()
    }

    /// The database file.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// The writes and syncs the storage layer has seen.
    pub fn io_stats(&self) -> &IoStats {
        &self.stats
    }

    /// Reopen redb if a storage call failed since the last (re)open.
    fn heal(&self) {
        if self.stats.failed.load(Ordering::SeqCst) {
            self.reopen_db();
        }
    }

    fn read(&self) -> Result<ReadTransaction, StoreError> {
        self.heal();
        self.db.read().unwrap().begin_read().map_err(|e| read_err("begin read", e))
    }

    /// Classify a failed storage write (design D4): nothing synced since
    /// `syncs0` means nothing was applied; otherwise the store is poisoned.
    // @tg: implements:: [[openspec:store#Faults before the sync do not poison]]
    fn fail(&self, op: &'static str, cause: String, syncs0: u64) -> StoreError {
        let applied = if self.stats.syncs.load(Ordering::SeqCst) == syncs0 { Applied::No } else { Applied::Unknown };
        if applied == Applied::Unknown {
            self.poisoned.store(true, Ordering::SeqCst);
        }
        self.stats.failed.store(true, Ordering::SeqCst);
        self.reopen_db();
        StoreError::Storage { op, cause, applied }
    }

    /// After a failed write redb refuses every later transaction until it
    /// is opened again: reopen it on the same locked file, which repairs it
    /// to its last durable commit. Views already open keep their snapshot.
    fn reopen_db(&self) {
        let Ok(file) = self.lock.try_clone() else { return };
        let mut g = self.db.write().unwrap();
        if !self.stats.failed.swap(false, Ordering::SeqCst) {
            return; // another thread reopened it
        }
        // drop the failed database before the new one opens the file
        let Ok(placeholder) = redb::Builder::new().create_with_backend(redb::backends::InMemoryBackend::new()) else { return };
        drop(std::mem::replace(&mut *g, placeholder));
        let backend = LockedFile::new(file, &self.path, self.stats.clone(), self.hook.clone());
        match redb::Builder::new().create_with_backend(backend) {
            Ok(db) => *g = db,
            // nothing usable: refuse every later write
            Err(_) => self.poisoned.store(true, Ordering::SeqCst),
        }
    }

    /// Run one write transaction with `Durability::Immediate`.
    fn write_txn<R>(&self, op: &'static str, f: impl FnOnce(&mut Tabs<'_>) -> Result<R, StoreError>) -> Result<R, StoreError> {
        if self.poisoned.load(Ordering::SeqCst) {
            return Err(StoreError::Poisoned);
        }
        self.heal();
        let syncs0 = self.stats.syncs.load(Ordering::SeqCst);
        let mut w = self.db.read().unwrap().begin_write().map_err(|e| self.fail(op, e.to_string(), syncs0))?;
        w.set_durability(Durability::Immediate);
        let r = {
            let mut t = tabs(&w).map_err(|e| self.fail(op, e.to_string(), syncs0))?;
            f(&mut t).and_then(|v| flush_counts(&mut t).map(|()| v))
        };
        match r {
            Ok(v) => {
                w.commit().map_err(|e| self.fail(op, e.to_string(), syncs0))?;
                Ok(v)
            }
            Err(e) => {
                let _ = w.abort();
                match e {
                    StoreError::Storage { op, cause, .. } => Err(self.fail(op, cause, syncs0)),
                    e => Err(e),
                }
            }
        }
    }

    /// Drop and rebuild the derived tables from the primary records, then
    /// write the current index set (design D5).
    // @tg: implements:: [[openspec:persistence#Derived indexes are rebuilt]]
    pub fn rebuild_indexes_now(&self) -> Result<(), StoreError> {
        let _w = self.retention.slot.acquire()?;
        let mut w = self.db.read().unwrap().begin_write().map_err(|e| read_err("rebuild", e))?;
        w.set_durability(Durability::Immediate);
        for d in DERIVED {
            w.delete_table(d).map_err(|e| read_err("rebuild", e))?;
        }
        {
            let mut t = tabs(&w).map_err(|e| read_err("rebuild", e))?;
            let all: Vec<Element> = prefix_range(&t.versions, &[], None, usize::MAX)?
                .into_iter()
                .map(|(k, v)| keys::read_record(keys::tail(&k), &v))
                .collect::<Result<_, _>>()?;
            let w2 = |e: redb::StorageError| read_err("rebuild", e);
            for (d, k) in derived_entries(&all, self.registry.horizon()) {
                table_of(&mut t, d).insert(k.as_slice(), EMPTY).map_err(w2)?;
            }
            recount(&mut t)?;
            put_meta(&mut t, "index_set", &INDEX_SET.to_string())?;
        }
        w.commit().map_err(|e| read_err("rebuild", e))?;
        Ok(())
    }

    fn create(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(StoreInner, OpenReport), OpenError> {
        use fs4::fs_std::FileExt;
        let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let name = path.file_name().ok_or_else(|| io_err("database path has no file name"))?.to_string_lossy().into_owned();
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let tmp = dir.join(format!("{name}.creating-{}-{nanos}", std::process::id()));
        let file = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&tmp).map_err(io_err)?;
        if !file.try_lock_exclusive().map_err(io_err)? {
            return Err(OpenError::Locked { path: tmp });
        }
        let stats = Arc::new(IoStats::default());
        let db = redb::Builder::new()
            .create_with_backend(LockedFile::new(file.try_clone().map_err(io_err)?, &tmp, stats.clone(), hook.clone()))
            .map_err(io_err)?;
        let backing = (file, hook);
        let id = new_store_id();
        let base = metastrudel_core::vocab::base();
        let last = kernel::last_tx(&base);
        {
            let mut w = db.begin_write().map_err(io_err)?;
            w.set_durability(Durability::Immediate);
            {
                let mut t = tabs(&w).map_err(io_err)?;
                // sub_of links first, so membership rows see the type family
                for e in sub_of_first(&base) {
                    insert(&mut t, e).map_err(io_err)?;
                    t.commits.insert(keys::ts(e.tx.start).as_slice(), EMPTY).map_err(io_err)?;
                }
                let fields = [
                    ("magic", MAGIC.to_string()),
                    ("kind", KIND.to_string()),
                    ("format", FORMAT.to_string()),
                    ("storage", STORAGE.to_string()),
                    ("identity", IDENTITY.to_string()),
                    ("hash", hash_name(hash).to_string()),
                    ("index_set", INDEX_SET.to_string()),
                    ("base", hex(&metastrudel_core::vocab::base_version(hash))),
                    ("store_id", id.raw().to_string()),
                    ("last", last.to_string()),
                    ("horizon", MIN_TIMESTAMP.to_string()),
                ];
                for (k, v) in fields {
                    put_meta(&mut t, k, &v).map_err(io_err)?;
                }
                flush_counts(&mut t).map_err(io_err)?;
            }
            w.commit().map_err(io_err)?;
        }
        // Publish the finished file under its name: a hard link fails if
        // another create won the race, and the temporary name goes away.
        match std::fs::hard_link(&tmp, path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                drop(db);
                let _ = std::fs::remove_file(&tmp);
                return StoreInner::open_existing(path, clock, hash, opts, None);
            }
            Err(e) => return Err(io_err(e)),
        }
        std::fs::remove_file(&tmp).map_err(io_err)?;
        #[cfg(unix)]
        std::fs::File::open(dir).and_then(|d| d.sync_all()).map_err(io_err)?;
        // leftovers of creates that did not finish are never opened
        if let Ok(rd) = std::fs::read_dir(dir) {
            let prefix = format!("{name}.creating-");
            for ent in rd.flatten() {
                if ent.file_name().to_string_lossy().starts_with(&prefix) {
                    let _ = std::fs::remove_file(ent.path());
                }
            }
        }
        let store = StoreInner::assemble(db, backing, path, clock, hash, opts, stats, id, last, MIN_TIMESTAMP, None);
        Ok((store, OpenReport { created: true, ..OpenReport::default() }))
    }

    #[allow(clippy::too_many_arguments)]
    fn assemble(db: Database, backing: (std::fs::File, Option<Arc<dyn FaultHook>>), path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, stats: Arc<IoStats>, id: StoreId,
        last: Timestamp, horizon: Timestamp, last_checker: Option<String>) -> StoreInner {
        StoreInner {
            db: RwLock::new(db),
            lock: backing.0,
            hook: backing.1,
            path: path.to_path_buf(),
            clock,
            hash,
            id,
            retention: Retention::default(),
            shared: RwLock::new(Shared { last, last_checker }),
            registry: Arc::new(Registry::new(horizon)),
            poisoned: AtomicBool::new(false),
            touched: AtomicU64::new(0),
            stats,
            opts,
            readers: Arc::new(AtomicU32::new(0)),
        }
    }

    fn open_existing(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(StoreInner, OpenReport), OpenError> {
        StoreInner::open_existing_mode(path, clock, hash, opts, hook, false).map(|(s, r, _)| (s, r))
    }

    /// Open an existing database; with `upgrade`, an earlier base of this
    /// binary is accepted, and the number of base tables it has is returned.
    fn open_existing_mode(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>, upgrade: bool)
        -> Result<(StoreInner, OpenReport, usize), OpenError> {
        use fs4::fs_std::FileExt;
        use std::io::Read;
        let file = std::fs::OpenOptions::new().read(true).write(true).open(path).map_err(io_err)?;
        if !file.try_lock_exclusive().map_err(io_err)? {
            return Err(OpenError::Locked { path: path.to_path_buf() });
        }
        // the file signature, before any storage library touches the file
        let mut sig = [0u8; 16];
        let n = (&file).take(16).read(&mut sig).map_err(io_err)?;
        if n < REDB_MAGIC.len() {
            return Err(OpenError::IncompleteCreate { path: path.to_path_buf() });
        }
        if sig[..REDB_MAGIC.len()] != REDB_MAGIC {
            let found = if n == 16 && &sig == SQLITE_MAGIC { "sqlite" } else { "unknown" };
            return Err(OpenError::Incompatible { path: path.to_path_buf(), field: "kind".into(), found: found.into(), supported: KIND.into() });
        }
        // the header, read through an overlay so that a refusal writes nothing
        let header = {
            let probe = redb::Builder::new()
                .create_with_backend(Overlay::new(file.try_clone().map_err(io_err)?).map_err(io_err)?)
                .map_err(|_| OpenError::IncompleteCreate { path: path.to_path_buf() })?;
            let txn = probe.begin_read().map_err(|e| OpenError::Corrupt(e.to_string()))?;
            read_header(&txn).map_err(OpenError::Corrupt)?
        };
        let header = header.ok_or_else(|| OpenError::IncompleteCreate { path: path.to_path_buf() })?;
        let base_n = check_header(&header, path, KIND, hash, upgrade)?;
        let recovered = Arc::new(AtomicBool::new(false));
        let r2 = recovered.clone();
        let stats = Arc::new(IoStats::default());
        let db = redb::Builder::new()
            .set_repair_callback(move |_| r2.store(true, Ordering::SeqCst))
            .create_with_backend(LockedFile::new(file.try_clone().map_err(io_err)?, path, stats.clone(), hook.clone()))
            .map_err(|e| OpenError::Corrupt(e.to_string()))?;
        let backing = (file, hook);
        let id = StoreId::from_raw(header.int("store_id")? as u64);
        let store = StoreInner::assemble(
            db,
            backing,
            path,
            clock,
            hash,
            opts,
            stats,
            id,
            header.int("last")?,
            header.int("horizon")?,
            header.get("last_checker").map(str::to_string),
        );
        let set: u32 = header.get("index_set").and_then(|v| v.parse().ok()).unwrap_or(0);
        // a database without (readable) planner statistics gets them from a rebuild
        let rebuilt = set < INDEX_SET || COUNT_KEYS.iter().any(|k| header.get(k).and_then(|v| v.parse::<u64>().ok()).is_none());
        if rebuilt {
            store.rebuild_indexes_now().map_err(|e| OpenError::Io(e.to_string()))?;
        }
        Ok((store, OpenReport { created: false, rebuilt_indexes: rebuilt, recovered: recovered.load(Ordering::SeqCst) }, base_n))
    }

    fn open_inner(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(StoreInner, OpenReport), OpenError> {
        opts.retention.validate()?;
        let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        if !dir.is_dir() {
            return Err(OpenError::Io(format!("{}: the directory does not exist", path.display())));
        }
        if let Some(fs) = network_fs(dir) {
            return Err(OpenError::NetworkFileSystem { path: path.to_path_buf(), fs });
        }
        if path.exists() {
            StoreInner::open_existing(path, clock, hash, opts, hook)
        } else {
            StoreInner::create(path, clock, hash, opts, hook)
        }
    }

    fn view_at(&self, asked: AsOf) -> Result<RedbView<'_>, StoreError> {
        loop {
            let last = self.last_commit();
            let at = match asked {
                AsOf::Now => AsOf::Bitemporal { tx: last, valid: self.clock.now().max(last) },
                other => other,
            };
            let t = match at {
                AsOf::Tx(t) | AsOf::Bitemporal { tx: t, .. } => t,
                AsOf::Now => last,
            };
            if t > last {
                return Err(StoreError::FutureView { asked: t, last });
            }
            let max = self.opts.max_readers;
            if self.readers.fetch_add(1, Ordering::SeqCst) >= max {
                self.readers.fetch_sub(1, Ordering::SeqCst);
                return Err(StoreError::ReadersExhausted { max });
            }
            match self.registry.register(t) {
                Ok(()) => {
                    let reg = Registration { reg: self.registry.clone(), readers: self.readers.clone(), t };
                    let txn = self.read()?;
                    return Ok(RedbView { store: self, at, txn, _reg: reg });
                }
                Err(StoreError::CompactedView { .. }) if asked == AsOf::Now => {
                    self.readers.fetch_sub(1, Ordering::SeqCst);
                    continue;
                }
                Err(e) => {
                    self.readers.fetch_sub(1, Ordering::SeqCst);
                    return Err(e);
                }
            }
        }
    }
}

/* ---------- Store ---------- */

/// A view: one redb read transaction and a registration at its time.
/// redb keeps every page the transaction reads until it ends, so a long-lived
/// view defers reuse of freed space rather than seeing it overwritten.
// @tg: implements:: [[openspec:persistence#Long-lived views defer reuse]]
pub struct RedbView<'a> {
    store: &'a StoreInner,
    at: AsOf,
    txn: ReadTransaction,
    _reg: Registration,
}

/// The write transaction: the store's writer lock and the pending delta.
pub struct RedbTx<'a> {
    store: &'a StoreInner,
    _guard: SlotGuard<'a>,
    delta: Delta,
}

// @tg: implements:: [[openspec:persistence#Durable stores follow the store contract]]
impl Store for RedbStore {
    type View<'a> = RedbView<'a>;
    type Tx<'a> = RedbTx<'a>;

    // @tg: implements:: [[openspec:store#Views are bounded by the compaction horizon]]
    // @tg: implements:: [[openspec:persistence#Open views are bounded]]
    fn view(&self, at: AsOf) -> Result<RedbView<'_>, StoreError> {
        self.view_at(at)
    }

    fn write(&self) -> Result<RedbTx<'_>, StoreError> {
        if self.poisoned.load(Ordering::SeqCst) {
            return Err(StoreError::Poisoned);
        }
        let guard = self.retention.slot.acquire()?;
        Ok(RedbTx { store: self, _guard: guard, delta: Vec::new() })
    }

    // @tg: implements:: [[openspec:store#Durability is declared]]
    fn durable(&self) -> bool {
        true
    }

    fn last_commit(&self) -> Timestamp {
        self.shared.read().unwrap().last
    }

    fn counters(&self) -> Counters {
        let versions = self.read().ok().and_then(|t| t.open_table(META).ok()).and_then(|m| read_count(&m, 0)).unwrap_or(0);
        Counters { versions, versions_touched: self.touched.load(Ordering::SeqCst) }
    }

    // @tg: implements:: [[openspec:store#History scans]]
    // @tg: implements:: [[openspec:store#History scans below the horizon]]
    // @tg: implements:: [[openspec:store#Transaction-time index]]
    // @tg: implements:: [[openspec:store#History scan limits]]
    fn history(&self, lo: Timestamp, hi: Timestamp, pat: &HistoryPattern, opts: HistoryOptions) -> Result<History<'_>, StoreError> {
        check_history_range(hi, self.last_commit())?;
        self.registry.register(lo)?;
        let reg = self.registry.clone();
        let pin = ViewPin::new(Box::new(move || reg.deregister(lo)));
        let txn = self.read()?;
        let after = opts.after.as_ref().map(|c| {
            let (t, k, i, s) = c.key();
            keys::by_tx(t, k, i, s)
        });
        let iter = HistoryIter { store: self, txn, lo, hi, after, pattern: pat.clone(), buf: Vec::new(), done: false, failed: false };
        Ok(History::new(Box::new(iter), opts.limit, pin))
    }

    // @tg: implements:: [[openspec:store#Compaction horizon]]
    // @tg: implements:: [[openspec:store#Compaction removes closed history]]
    // @tg: implements:: [[openspec:store#Compaction is atomic]]
    // @tg: implements:: [[openspec:persistence#Durable compaction]]
    // @tg: implements:: [[openspec:persistence#Reclaimed space is reused]]
    fn compact(&self, h: Timestamp) -> Result<Compaction, StoreError> {
        if self.poisoned.load(Ordering::SeqCst) {
            return Err(StoreError::Poisoned);
        }
        let _w = self.retention.slot.acquire()?;
        self.compact_locked(h)
    }

    fn horizon(&self) -> Timestamp {
        self.registry.horizon()
    }
}

impl StoreInner {
    /// Move live pages down and truncate the file once no view or history
    /// scan is open: redb reuses freed pages but does not give back space
    /// freed in the middle of the file. A view that is open defers it to the
    /// next compaction (`openspec:persistence#Long-lived views defer reuse`).
    fn shrink(&self) {
        if !self.registry.idle() {
            return;
        }
        if let Ok(mut db) = self.db.try_write() {
            let _ = db.compact();
        }
    }

    /// Compaction with the writer held (by `compact` or a policy run).
    fn compact_locked(&self, h: Timestamp) -> Result<Compaction, StoreError> {
        let last = self.last_commit();
        if h > last {
            return Err(StoreError::FutureHorizon { asked: h, last });
        }
        let horizon = self.horizon();
        self.registry.publish(h);
        let reached = self.registry.clamp(h);
        let (from, to) = (keys::ts(horizon), keys::ts(reached));
        let r = self.write_txn("compact", |t| {
            // `by_tx` lists the ends; those before the old horizon are gone
            let range = (Bound::Included(from.as_slice()), Bound::Excluded(to.as_slice()));
            let mut ended = Vec::new();
            for r in t.by_tx.range::<&[u8]>(range).map_err(|e| read_err("compact", e))? {
                let (k, _) = r.map_err(|e| read_err("compact", e))?;
                let (_, kind, id, start) = keys::read_by_tx(k.value());
                if kind == EventKind::Retract {
                    ended.push((id, start));
                }
            }
            let dead = ended.into_iter().map(|k| get_version(&t.versions, k)).collect::<Result<Vec<_>, _>>()?;
            for e in &dead {
                remove(t, e)?;
            }
            let below: Vec<Vec<u8>> = prefix_range(&t.commits, &[], None, usize::MAX)?
                .into_iter()
                .map(|(k, _)| k)
                .filter(|k| keys::read_ts(k) < reached)
                .collect();
            for k in below {
                t.commits.remove(k.as_slice()).map_err(|e| read_err("compact", e))?;
            }
            put_meta(t, "horizon", &reached.to_string())?;
            Ok(dead.len() as u64)
        });
        match r {
            Ok(removed) => {
                self.registry.finish(Some(reached));
                if removed > 0 {
                    self.shrink();
                }
                Ok(Compaction { horizon: reached, removed })
            }
            Err(e) => {
                self.registry.finish(None);
                Err(e)
            }
        }
    }
}

/* ---------- history ---------- */

struct HistoryIter<'a> {
    store: &'a StoreInner,
    txn: ReadTransaction,
    lo: Timestamp,
    hi: Timestamp,
    after: Option<Vec<u8>>,
    pattern: HistoryPattern,
    buf: Vec<Event>,
    done: bool,
    failed: bool,
}

impl HistoryIter<'_> {
    fn fill(&mut self) -> Result<(), StoreError> {
        let by_tx = self.txn.open_table(BY_TX).map_err(|e| read_err("history", e))?;
        let versions = self.txn.open_table(VERSIONS).map_err(|e| read_err("history", e))?;
        let lo_key = keys::K::new().ts(self.lo).done();
        let lo: Bound<&[u8]> = match &self.after {
            Some(a) if a.as_slice() >= lo_key.as_slice() => Bound::Excluded(a.as_slice()),
            _ => Bound::Included(lo_key.as_slice()),
        };
        let hi_key = keys::K::new().ts(self.hi).done();
        let mut entries = Vec::new();
        for r in by_tx.range::<&[u8]>((lo, Bound::Excluded(hi_key.as_slice()))).map_err(|e| read_err("history", e))? {
            let (k, _) = r.map_err(|e| read_err("history", e))?;
            entries.push(k.value().to_vec());
            if entries.len() >= BATCH {
                break;
            }
        }
        self.store.touched.fetch_add(entries.len() as u64, Ordering::SeqCst);
        if entries.len() < BATCH {
            self.done = true;
        }
        if let Some(k) = entries.last() {
            self.after = Some(k.clone());
        }
        for k in entries {
            let (at, kind, id, start) = keys::read_by_tx(&k);
            let e = get_version(&versions, (id, start))?;
            if self.pattern.matches(&e) {
                self.buf.push(Event { at, kind, element: e });
            }
        }
        self.buf.reverse();
        Ok(())
    }
}

impl Iterator for HistoryIter<'_> {
    type Item = Result<Event, StoreError>;
    fn next(&mut self) -> Option<Self::Item> {
        if self.failed {
            return None;
        }
        while self.buf.is_empty() && !self.done {
            if let Err(e) = self.fill() {
                self.failed = true;
                return Some(Err(e));
            }
        }
        self.buf.pop().map(Ok)
    }
}

/* ---------- the write transaction ---------- */

impl WriteTx for RedbTx<'_> {
    fn put(&mut self, e: NewElement) {
        self.delta.push(Op::Assert(e));
    }
    fn retract(&mut self, id: Id) {
        self.delta.push(Op::Retract(id));
    }
    fn delta(&self) -> &Delta {
        &self.delta
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        let txn = self.store.read()?;
        let t = txn.open_table(VERSIONS).map_err(|e| read_err("get", e))?;
        Ok(versions_of(&t, id)?.into_iter().find(|e| e.live()))
    }
    /// Every stored version is retained: compaction removes what it does not retain.
    fn snapshot(&self) -> Result<Vec<Element>, StoreError> {
        let txn = self.store.read()?;
        let t = txn.open_table(VERSIONS).map_err(|e| read_err("snapshot", e))?;
        prefix_range(&t, &[], None, usize::MAX)?
            .into_iter()
            .map(|(k, v)| keys::read_record(keys::tail(&k), &v))
            .collect()
    }
    fn clock_now(&self) -> Timestamp {
        self.store.clock.now()
    }
    fn hash(&self) -> HashFn {
        self.store.hash
    }
    fn store_id(&self) -> StoreId {
        self.store.id
    }
    fn last_checker(&self) -> Option<String> {
        self.store.shared.read().unwrap().last_checker.clone()
    }

    // @tg: implements:: [[openspec:store#Retraction never deletes]]
    // @tg: implements:: [[openspec:persistence#Durable commit]]
    // @tg: implements:: [[openspec:persistence#No partial commit after a crash]]
    // @tg: implements:: [[openspec:persistence#Commits are visible only once durable]]
    // @tg: implements:: [[openspec:persistence#Abandoned and failed commits leave nothing on disk]]
    // @tg: implements:: [[openspec:persistence#Canonical version bytes on disk]]
    // @tg: implements:: [[openspec:persistence#Last checker survives reopen]]
    fn apply(self, d: CheckedDelta) -> Result<(), StoreError> {
        let s = self.store;
        let tx = d.tx();
        let checker = d.checker().to_string();
        s.write_txn("commit", |t| {
            for id in d.closes() {
                let live = prefix_range(&t.versions, &keys::id(*id), None, usize::MAX)?
                    .into_iter()
                    .map(|(k, v)| keys::read_record(keys::tail(&k), &v))
                    .collect::<Result<Vec<_>, _>>()?
                    .into_iter()
                    .find(|e| e.live());
                if let Some(mut e) = live {
                    e.tx.end = Some(tx);
                    let w = |e: redb::StorageError| read_err("commit", e);
                    t.versions.insert(keys::version(e.id, e.tx.start).as_slice(), keys::record(&e).as_slice()).map_err(w)?;
                    t.by_tx.insert(keys::by_tx(tx, EventKind::Retract, e.id, e.tx.start).as_slice(), EMPTY).map_err(w)?;
                }
            }
            for e in sub_of_first(d.versions()) {
                insert(t, e)?;
            }
            t.commits.insert(keys::ts(tx).as_slice(), EMPTY).map_err(|e| read_err("commit", e))?;
            put_meta(t, "last", &tx.to_string())?;
            put_meta(t, "last_checker", &checker)?;
            Ok(())
        })?;
        let mut sh = s.shared.write().unwrap();
        sh.last = tx;
        sh.last_checker = Some(checker);
        drop(sh);
        s.retention.signal_commit();
        Ok(())
    }
    fn index(&self) -> Option<&dyn VersionIndex> {
        Some(self)
    }
}

// @tg: implements:: [[decisions#A commit reads what its delta reaches]]
impl VersionIndex for RedbTx<'_> {
    fn versions_by(&self, key: VersionsBy, limit: usize) -> Result<Vec<Element>, StoreError> {
        let txn = self.store.read()?;
        let open = |d: Def| txn.open_table(d).map_err(|e| read_err("index", e));
        let versions = open(VERSIONS)?;
        if let VersionsBy::Id(x) = key {
            return versions_of(&versions, x);
        }
        let (table, prefix) = lookup(key);
        let ix = open(TableDefinition::new(table))?;
        prefix_range(&ix, &prefix, None, limit)?.iter().map(|(k, _)| get_version(&versions, keys::tail(k))).collect()
    }
    fn count(&self) -> u64 {
        let n = || -> Option<u64> { read_count(&self.store.read().ok()?.open_table(META).ok()?, 0) };
        n().unwrap_or(0)
    }
    fn last_tx(&self) -> Timestamp {
        self.store.last_commit()
    }
}

/* ---------- views and scans ---------- */

type RoTable = redb::ReadOnlyTable<&'static [u8], &'static [u8]>;

impl RedbView<'_> {
    fn touch(&self, n: usize) {
        self.store.touched.fetch_add(n as u64, Ordering::SeqCst);
    }
    fn table(&self, d: Def) -> Result<RoTable, StoreError> {
        self.txn.open_table(d).map_err(|e| read_err("view", e))
    }

    /// Types that are `t` or descend from it, among visible `sub_of` links.
    fn subtypes(&self, t: Id) -> Result<HashSet<Id>, StoreError> {
        let ops = self.table(OPS)?;
        let versions = self.table(VERSIONS)?;
        let mut seen: HashSet<Id> = [t].into();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            let prefix = keys::K::new().term(&Term::Ref(x)).id(p::SUB_OF).done();
            let rows = prefix_range(&ops, &prefix, None, usize::MAX)?;
            self.touch(rows.len());
            for (k, _) in rows {
                let n = k.len();
                let sub = keys::read_id(&k[n - 2 * keys::ID - keys::TS..]);
                let v = get_version(&versions, keys::tail(&k))?;
                if self.at.visible(&v) && seen.insert(sub) {
                    stack.push(sub);
                }
            }
        }
        Ok(seen)
    }

    /// Whether `e` is a member of `m` beyond its home: a visible Membership
    /// Link from `m` to it, found by the `members` rows of the two.
    // @tg: implements:: [[openspec:store#Member filters read the candidate's membership]]
    fn member_ok(&self, m: Id, e: &Element, memb: &HashSet<Id>) -> Result<bool, StoreError> {
        if e.home == m {
            return Ok(true);
        }
        let versions = self.table(VERSIONS)?;
        let rows = prefix_range(&self.table(MEMBERS)?, &keys::members_of(m, e.id), None, usize::MAX)?;
        self.touch(rows.len());
        for (k, _) in rows {
            let l = get_version(&versions, keys::tail(&k))?;
            if memb.contains(&l.ty) && self.at.visible(&l) && l.subject() == Some(m) && l.object_ref() == Some(e.id) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A planner statistic as of this view's snapshot (0 if it cannot be read).
    fn count_of(&self, slot: usize) -> u64 {
        self.table(META).ok().and_then(|m| read_count(&m, slot)).unwrap_or(0)
    }

    /// The entries of an offered source, counted up to `cap`.
    fn count(&self, o: &Offer<Def>, cap: u64) -> Result<u64, StoreError> {
        let t = self.table(o.source.table)?;
        let mut n = 0;
        for prefix in &o.counted {
            if n >= cap {
                break;
            }
            n += count_up_to(&t, prefix, cap - n)?;
        }
        Ok(n)
    }

    /// The index a scan reads: the least entry count among the pattern's indexed constraints.
    fn source(&self, pat: &ScanPattern, subs: &Option<Vec<Id>>) -> Result<(ScanSource<Def>, u64), StoreError> {
        let exact = match pat.ty {
            Some(TyFilter::Exact(t)) => Some(t),
            _ => None,
        };
        let with_ty = |k: keys::K| match exact {
            Some(t) => k.id(t).done(),
            None => k.done(),
        };
        let mut offers: Vec<Offer<Def>> = Vec::new();
        let mut offer = |def: Def, counted: Vec<Vec<u8>>, prefixes: Vec<Vec<u8>>, members: bool| {
            offers.push(Offer { counted, source: ScanSource { table: def, prefixes, members, primary: false } })
        };
        if let Some(s) = pat.subject {
            offer(SPO, vec![keys::id(s).to_vec()], vec![with_ty(keys::K::new().id(s))], false);
        }
        if let Some(o) = &pat.object {
            offer(OPS, vec![keys::K::new().term(o).done()], vec![with_ty(keys::K::new().term(o))], false);
        }
        if let Some(m) = pat.member_of {
            offer(MEMBERS, vec![keys::id(m).to_vec()], vec![keys::id(m).to_vec()], true);
        }
        if let Some(h) = pat.home {
            offer(BY_HOME, vec![keys::id(h).to_vec()], vec![with_ty(keys::K::new().id(h))], false);
        }
        if let Some(t) = exact {
            offer(BY_TYPE, vec![keys::id(t).to_vec()], vec![keys::id(t).to_vec()], false);
        }
        if let Some(ts) = subs {
            let ts: Vec<Vec<u8>> = ts.iter().map(|t| keys::id(*t).to_vec()).collect();
            offer(BY_TYPE, ts.clone(), ts, false);
        }
        let total = self.count_of(0);
        match least(offers, |o, cap| self.count(o, cap))? {
            Some(b) if b.1 < total => Ok(b),
            _ => Ok((ScanSource { table: VERSIONS, prefixes: vec![vec![]], members: false, primary: true }, total)),
        }
    }

    fn accepts(&self, pat: &ScanPattern, e: &Element, subs: &Option<Vec<Id>>, memb: &Option<HashSet<Id>>) -> Result<bool, StoreError> {
        let quick = self.at.visible(e)
            && pat.shape.is_none_or(|s| (s == Shape::Atom) == e.is_atom())
            && pat.home.is_none_or(|h| e.home == h)
            && match pat.ty {
                None => true,
                Some(TyFilter::Exact(t)) => e.ty == t,
                Some(TyFilter::WithSubtypes(_)) => subs.as_ref().unwrap().contains(&e.ty),
            }
            && pat.subject.is_none_or(|s| e.subject() == Some(s))
            && pat.object.as_ref().is_none_or(|o| e.object() == Some(o));
        if !quick {
            return Ok(false);
        }
        match pat.member_of {
            None => Ok(true),
            Some(m) => self.member_ok(m, e, memb.as_ref().unwrap()),
        }
    }
}

/// A streaming scan: batches of 64 index entries from the view's read transaction.
struct ScanIter<'a> {
    view: &'a RedbView<'a>,
    pat: ScanPattern,
    source: ScanSource<Def>,
    idx: usize,
    after: Option<Vec<u8>>,
    subs: Option<Vec<Id>>,
    memb: Option<HashSet<Id>>,
    seen: HashSet<Id>,
    buf: Vec<Element>,
    done: bool,
    failed: bool,
}

impl ScanIter<'_> {
    fn fill(&mut self) -> Result<(), StoreError> {
        let table = self.view.table(self.source.table)?;
        let versions = self.view.table(VERSIONS)?;
        let mut cands: Vec<Element> = Vec::new();
        let mut read = 0;
        while read < BATCH && self.idx < self.source.prefixes.len() {
            let want = BATCH - read;
            let rows = prefix_range(&table, &self.source.prefixes[self.idx], self.after.as_deref(), want)?;
            read += rows.len();
            if rows.len() < want {
                self.idx += 1;
                self.after = None;
            } else {
                self.after = rows.last().map(|r| r.0.clone());
            }
            for (k, v) in rows {
                if self.source.members {
                    let member = keys::read_id(&k[keys::ID..]);
                    let row = keys::tail(&k);
                    let counts = row.0 == member || {
                        let r = get_version(&versions, row)?;
                        self.view.at.visible(&r) && self.memb.as_ref().unwrap().contains(&r.ty)
                    };
                    if counts && self.seen.insert(member) {
                        let vs = versions_of(&versions, member)?;
                        self.view.touch(vs.len());
                        cands.extend(vs);
                    }
                } else if self.source.primary {
                    cands.push(keys::read_record(keys::tail(&k), &v)?);
                } else {
                    cands.push(get_version(&versions, keys::tail(&k))?);
                }
            }
        }
        self.view.touch(read);
        if self.idx >= self.source.prefixes.len() {
            self.done = true;
        }
        for e in cands {
            if self.view.accepts(&self.pat, &e, &self.subs, &self.memb)? {
                self.buf.push(e);
            }
        }
        self.buf.reverse();
        Ok(())
    }
}

// @tg: implements:: [[openspec:store#Streaming scans]]
// @tg: implements:: [[openspec:store#Scans end at the first fault]]
impl Iterator for ScanIter<'_> {
    type Item = Result<Element, StoreError>;
    fn next(&mut self) -> Option<Self::Item> {
        if self.failed {
            return None;
        }
        while self.buf.is_empty() && !self.done {
            if let Err(e) = self.fill() {
                self.failed = true;
                return Some(Err(e));
            }
        }
        self.buf.pop().map(Ok)
    }
}

// @tg: implements:: [[openspec:store#Planner statistics]]
// @tg: implements:: [[openspec:store#Estimates bound scans]]
impl Stats for RedbView<'_> {
    /// From `meta` in the view's read transaction: its own snapshot's count.
    fn versions(&self) -> u64 {
        self.count_of(0)
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        let subs = match p.ty {
            Some(TyFilter::WithSubtypes(t)) => self.subtypes(t).ok().map(|s| s.into_iter().collect()),
            _ => None,
        };
        self.source(p, &subs).map(|s| s.1).unwrap_or(u64::MAX)
    }
    fn distinct(&self, key: IndexKey) -> u64 {
        self.count_of(count_slot(key)).max(1)
    }
}

impl ReadView for RedbView<'_> {
    fn as_of(&self) -> AsOf {
        self.at
    }

    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        let vs = versions_of(&self.table(VERSIONS)?, id)?;
        self.touch(vs.len());
        Ok(vs.into_iter().find(|e| self.at.visible(e)))
    }

    // @tg: implements:: [[openspec:persistence#Durable stores meet the index bound]]
    fn scan<'a>(&'a self, pat: &ScanPattern) -> Scan<'a> {
        let prep = || -> Result<ScanIter<'a>, StoreError> {
            let memb = match pat.member_of {
                Some(_) => Some(self.subtypes(p::MEMBERSHIP)?),
                None => None,
            };
            let subs: Option<Vec<Id>> = match pat.ty {
                Some(TyFilter::WithSubtypes(t)) => {
                    let mut v: Vec<Id> = self.subtypes(t)?.into_iter().collect();
                    v.sort();
                    Some(v)
                }
                _ => None,
            };
            let (source, _) = self.source(pat, &subs)?;
            Ok(ScanIter {
                view: self,
                pat: pat.clone(),
                source,
                idx: 0,
                after: None,
                subs,
                memb,
                seen: HashSet::new(),
                buf: Vec::new(),
                done: false,
                failed: false,
            })
        };
        match prep() {
            Ok(it) => Box::new(it),
            Err(e) => Box::new(std::iter::once(Err(e))),
        }
    }
}

/* ---------- OpenDurable ---------- */

/* ---------- retention (design D11) ---------- */

impl Maintained for StoreInner {
    fn options(&self) -> &OpenOptions {
        &self.opts
    }
    fn retention(&self) -> &Retention {
        &self.retention
    }
    fn now(&self) -> Timestamp {
        self.clock.now()
    }
    fn last_commit(&self) -> Timestamp {
        StoreInner::last_commit(self)
    }
    fn horizon(&self) -> Timestamp {
        StoreInner::horizon(self)
    }
    fn is_poisoned(&self) -> bool {
        self.poisoned.load(Ordering::SeqCst)
    }
    fn compact_locked(&self, h: Timestamp) -> Result<Compaction, StoreError> {
        StoreInner::compact_locked(self, h)
    }

    fn commit_times(&self, n: usize) -> Result<Vec<Timestamp>, StoreError> {
        let txn = self.read()?;
        let t = txn.open_table(COMMITS).map_err(|e| read_err("retention", e))?;
        let h = self.horizon();
        let mut out = Vec::new();
        for r in t.iter().map_err(|e| read_err("retention", e))?.rev() {
            let (k, _) = r.map_err(|e| read_err("retention", e))?;
            let at = keys::read_ts(k.value());
            if at < h || out.len() >= n {
                break;
            }
            out.push(at);
        }
        Ok(out)
    }

    fn batch_horizon(&self, target: Timestamp, batch: u32) -> Result<Timestamp, StoreError> {
        let txn = self.read()?;
        let t = txn.open_table(BY_TX).map_err(|e| read_err("retention", e))?;
        let mut found = BatchHorizon::new(batch);
        for r in t.iter().map_err(|e| read_err("retention", e))? {
            let (k, _) = r.map_err(|e| read_err("retention", e))?;
            let (at, kind, _, _) = keys::read_by_tx(k.value());
            if at >= target {
                break;
            }
            if kind != EventKind::Retract {
                continue;
            }
            if let Some(h) = found.next(at) {
                return Ok(h);
            }
        }
        Ok(target)
    }
}

/* ---------- the store and its policy thread ---------- */

/// A durable store in one redb database file.
// @tg: implements:: [[openspec:persistence#Redb store]]
pub struct RedbStore {
    inner: Arc<StoreInner>,
    policy: Option<PolicyThread<StoreInner>>,
}

impl std::fmt::Debug for RedbStore {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner.fmt(f)
    }
}

impl std::ops::Deref for RedbStore {
    type Target = StoreInner;
    fn deref(&self) -> &StoreInner {
        &self.inner
    }
}

impl RedbStore {
    /// Open with a fault hook in the storage layer (the fault layer of task 7.2).
    pub fn open_with_hook(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(RedbStore, OpenReport), OpenError> {
        let (inner, report) = StoreInner::open_inner(path, clock, hash, opts, hook)?;
        let inner = Arc::new(inner);
        let policy = (!inner.opts.retention.keeps_all()).then(|| PolicyThread::start(&inner));
        Ok((RedbStore { inner, policy }, report))
    }
}

impl Drop for RedbStore {
    fn drop(&mut self) {
        drop(self.policy.take());
    }
}

impl OpenDurable for RedbStore {
    // @tg: implements:: [[openspec:persistence#Opening a database]]
    // @tg: implements:: [[openspec:persistence#Open cost does not grow with the database]]
    // @tg: implements:: [[openspec:persistence#One process per database]]
    // @tg: implements:: [[openspec:persistence#Creating a database is atomic]]
    // @tg: implements:: [[openspec:persistence#Refusal leaves the files unchanged]]
    // @tg: implements:: [[openspec:persistence#Close and reopen preserve the store]]
    fn open_with(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions) -> Result<(Self, OpenReport), OpenError> {
        RedbStore::open_with_hook(path, clock, hash, opts, None)
    }

    // @tg: implements:: [[openspec:persistence#Retention target]]
    fn apply_retention(&self) -> Result<RetentionRun, StoreError> {
        let run = retention_run(&*self.inner);
        match run.outcome {
            RetentionOutcome::Failed(e) => Err(e),
            _ => Ok(run),
        }
    }

    // @tg: implements:: [[openspec:persistence#Retention is reported]]
    fn retention_status(&self) -> RetentionStatus {
        self.retention.status(self.opts.retention.clone(), self.horizon())
    }

    fn last_checker(&self) -> Option<String> {
        self.shared.read().unwrap().last_checker.clone()
    }

    /// Stop the policy (a run in progress finishes first), then release the
    /// lock and close the file.
    fn close(mut self) -> Result<(), StoreError> {
        drop(self.policy.take());
        Ok(())
    }

    // @tg: implements:: [[openspec:persistence#Explicit base upgrade]]
    fn upgrade_base(path: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<OpenReport, OpenError> {
        let (s, report, base_n) = RedbStore::open_closed(path, clock, hash, true)?;
        let current = metastrudel_core::vocab::base_versions(hash).len();
        if base_n == current {
            return Ok(report);
        }
        let have: HashSet<Id> = s
            .view(AsOf::Tx(s.last_commit()))
            .and_then(|v| v.scan_all(&ScanPattern::default()))
            .map_err(|e| OpenError::Io(e.to_string()))?
            .into_iter()
            .map(|e| e.id)
            .collect();
        // the reserved ids are the kernel's to refuse in a user commit, so the
        // upgrade writes its one commit directly, as create seeds the base
        let tx = s.clock.now().max(s.last_commit() + 1);
        let mut missing: Vec<Element> = metastrudel_core::vocab::base().into_iter().filter(|e| !have.contains(&e.id)).collect();
        for e in &mut missing {
            e.tx.start = tx;
            e.tx.end = None;
        }
        missing.sort_by_key(|e| e.ty != p::SUB_OF);
        let base = hex(&metastrudel_core::vocab::base_version(hash));
        s.write_txn("upgrade", |t| {
            for e in &missing {
                insert(t, e)?;
            }
            t.commits.insert(keys::ts(tx).as_slice(), EMPTY).map_err(|e| read_err("upgrade", e))?;
            put_meta(t, "last", &tx.to_string())?;
            put_meta(t, "base", &base)
        })
        .map_err(|e| OpenError::Io(format!("the upgrade commit: {e}")))?;
        Ok(report)
    }

    // @tg: implements:: [[openspec:persistence#Offline verification]]
    fn verify(path: &Path, hash: HashFn) -> Result<VerifyReport, OpenError> {
        let (s, _, _) = RedbStore::open_closed(path, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, false)?;
        let io = |e: StoreError| OpenError::Io(e.to_string());
        let txn = s.read().map_err(io)?;
        let mut problems = Vec::new();
        let mut all = Vec::new();
        let versions = txn.open_table(VERSIONS).map_err(io_err)?;
        for (k, v) in prefix_range(&versions, &[], None, usize::MAX).map_err(io)? {
            match keys::read_record(keys::tail(&k), &v) {
                Ok(e) => all.push(e),
                Err(e) => problems.push(format!("record: {e}")),
            }
        }
        let want: HashSet<(&str, Vec<u8>)> = derived_entries(&all, s.horizon()).into_iter().collect();
        for (name, d) in [("spo", SPO), ("ops", OPS), ("by_home", BY_HOME), ("by_type", BY_TYPE), ("members", MEMBERS), ("by_tx", BY_TX), ("commits", COMMITS)] {
            let t = txn.open_table(d).map_err(io_err)?;
            let have: HashSet<Vec<u8>> = prefix_range(&t, &[], None, usize::MAX).map_err(io)?.into_iter().map(|(k, _)| k).collect();
            for k in &have {
                if !want.contains(&(name, k.clone())) {
                    problems.push(format!("{name}: an index entry that names no primary record ({})", hex(k)));
                }
            }
            for (n, k) in want.iter().filter(|(n, _)| *n == name) {
                if !have.contains(k) {
                    problems.push(format!("{n}: a primary record without its index entry ({})", hex(k)));
                }
            }
        }
        let retained: Vec<Element> = all.into_iter().filter(|e| kernel::retained(s.horizon(), e)).collect();
        if let Err(w) = kernel::wf_check(hash, &retained) {
            problems.push(format!("the retained versions are not well-formed: {w}"));
        }
        Ok(VerifyReport { problems })
    }

    // @tg: implements:: [[openspec:persistence#Offline recovery]]
    fn rebuild_indexes(path: &Path, hash: HashFn) -> Result<(), OpenError> {
        let (s, _, _) = RedbStore::open_closed(path, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, false)?;
        s.rebuild_indexes_now().map_err(|e| OpenError::Io(e.to_string()))
    }

    // @tg: implements:: [[openspec:persistence#Offline recovery]]
    fn export_retained(path: &Path, hash: HashFn, out: &Path) -> Result<ExportReport, OpenError> {
        if out.exists() {
            return Err(OpenError::Io(format!("{}: the export target exists", out.display())));
        }
        let (src, _, _) = RedbStore::open_closed(path, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, false)?;
        let io = |e: StoreError| OpenError::Io(e.to_string());
        let horizon = src.horizon();
        let txn = src.read().map_err(io)?;
        let mut keep = Vec::new();
        let mut report = ExportReport::default();
        for (k, v) in prefix_range(&txn.open_table(VERSIONS).map_err(io_err)?, &[], None, usize::MAX).map_err(io)? {
            let key = keys::tail(&k);
            match keys::read_record(key, &v) {
                Ok(e) if kernel::retained(horizon, &e) => keep.push((k, v)),
                Ok(_) => {}
                Err(_) => report.skipped.push(key),
            }
        }
        let header = read_header(&txn).map_err(OpenError::Corrupt)?.unwrap_or(Header { fields: BTreeMap::new() });
        drop(txn);
        // a new database, created atomically, then its contents replaced in one transaction
        let (dst, _) = StoreInner::create(out, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, OpenOptions::default(), None)?;
        {
            let mut w = dst.db.read().unwrap().begin_write().map_err(io_err)?;
            w.set_durability(Durability::Immediate);
            w.delete_table(VERSIONS).map_err(io_err)?;
            w.delete_table(META).map_err(io_err)?;
            {
                let mut t = tabs(&w).map_err(io_err)?;
                for (k, v) in &keep {
                    t.versions.insert(k.as_slice(), v.as_slice()).map_err(io_err)?;
                }
                for (k, v) in &header.fields {
                    put_meta(&mut t, k, v).map_err(io)?;
                }
            }
            w.commit().map_err(io_err)?;
        }
        // the derived tables follow the exported horizon
        dst.registry.finish(Some(horizon));
        dst.rebuild_indexes_now().map_err(io)?;
        report.copied = keep.len() as u64;
        Ok(report)
    }
}

impl RedbStore {
    /// Open a database that must exist, with no policy thread, for an offline operation.
    fn open_closed(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, upgrade: bool) -> Result<(RedbStore, OpenReport, usize), OpenError> {
        if !path.is_file() {
            return Err(OpenError::Io(format!("{}: no database", path.display())));
        }
        let (inner, report, n) = StoreInner::open_existing_mode(path, clock, hash, OpenOptions::default(), None, upgrade)?;
        Ok((RedbStore { inner: Arc::new(inner), policy: None }, report, n))
    }
}

/// The content hash of a database's header (`blake3` unless written otherwise).
pub fn default_hash() -> HashFn {
    blake3
}
