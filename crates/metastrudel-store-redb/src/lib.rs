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
pub mod keys;

use backend::{network_fs, FaultHook, IoStats, LockedFile, Overlay};
use metastrudel_core::identity::{blake3, weak8, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::prelude as p;
use metastrudel_core::store::compaction::{clock_ahead, commit_times, retention_target};
use metastrudel_core::store::durable::*;
use metastrudel_core::*;
use redb::{Database, Durability, ReadTransaction, ReadableTable, ReadableTableMetadata, TableDefinition, WriteTransaction};
use std::collections::{BTreeMap, HashSet};
use std::ops::Bound;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, RwLock};

/// Key/value pairs read from a table.
type Rows = Vec<(Vec<u8>, Vec<u8>)>;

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

/// Header fields this binary writes and supports (design D5, ADR 0059).
pub const MAGIC: &str = "metastrudel";
pub const KIND: &str = "redb";
pub const FORMAT: &str = "1";
pub const STORAGE: &str = "0x01";
pub const IDENTITY: &str = "metastrudel/v1";
pub const INDEX_SET: u32 = 1;

/// The redb file signature.
const REDB_MAGIC: [u8; 9] = [b'r', b'e', b'd', b'b', 0x1A, 0x0A, 0xA9, 0x0D, 0x0A];
const SQLITE_MAGIC: &[u8; 16] = b"SQLite format 3\0";

/// Index entries read per batch of a streaming scan.
const BATCH: usize = 64;

fn hash_name(h: HashFn) -> &'static str {
    let probe = b"metastrudel/hash-name";
    if h(probe) == weak8(probe) {
        "weak8"
    } else if h(probe) == blake3(probe) {
        "blake3"
    } else {
        "custom"
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn read_err(op: &'static str, e: impl std::fmt::Display) -> StoreError {
    StoreError::Storage { op, cause: e.to_string(), applied: Applied::No }
}

fn io_err(e: impl std::fmt::Display) -> OpenError {
    OpenError::Io(e.to_string())
}

/* ---------- the view registry (design D2), as in the in-memory store ---------- */

struct Reg {
    open: BTreeMap<Timestamp, usize>,
    horizon: Timestamp,
    pending: Option<Timestamp>,
}

/// Views and history scans register their time before they check the
/// horizon; compaction clamps its horizon by the least registered time.
// @tg: implements:: [[openspec:store#Compaction is clamped by open views]]
// @tg: implements:: [[openspec:store#Opening a view does not race with compaction]]
struct Registry {
    reg: Mutex<Reg>,
    done: Condvar,
}

impl Registry {
    fn new(horizon: Timestamp) -> Registry {
        Registry { reg: Mutex::new(Reg { open: BTreeMap::new(), horizon, pending: None }), done: Condvar::new() }
    }
    fn horizon(&self) -> Timestamp {
        self.reg.lock().unwrap().horizon
    }
    fn register(&self, t: Timestamp) -> Result<(), StoreError> {
        let mut g = self.reg.lock().unwrap();
        *g.open.entry(t).or_insert(0) += 1;
        loop {
            if t < g.horizon {
                let horizon = g.horizon;
                Self::remove(&mut g, t);
                return Err(StoreError::CompactedView { asked: t, horizon });
            }
            match g.pending {
                Some(p) if t < p => g = self.done.wait(g).unwrap(),
                _ => return Ok(()),
            }
        }
    }
    fn deregister(&self, t: Timestamp) {
        Self::remove(&mut self.reg.lock().unwrap(), t);
    }
    fn remove(g: &mut Reg, t: Timestamp) {
        if let Some(n) = g.open.get_mut(&t) {
            *n -= 1;
            if *n == 0 {
                g.open.remove(&t);
            }
        }
    }
    fn publish(&self, h: Timestamp) {
        let mut g = self.reg.lock().unwrap();
        g.pending = Some(g.horizon.max(h));
    }
    fn clamp(&self, h: Timestamp) -> Timestamp {
        let mut g = self.reg.lock().unwrap();
        let m = g.open.keys().next().copied().unwrap_or(h);
        let reached = g.horizon.max(h.min(m));
        g.pending = Some(reached);
        reached
    }
    fn finish(&self, reached: Option<Timestamp>) {
        let mut g = self.reg.lock().unwrap();
        if let Some(h) = reached {
            g.horizon = h;
        }
        g.pending = None;
        self.done.notify_all();
    }
}

/// A view's registration and reader slot, released on drop.
struct Registration {
    reg: Arc<Registry>,
    readers: Arc<AtomicU32>,
    t: Timestamp,
}

impl Drop for Registration {
    fn drop(&mut self) {
        self.reg.deregister(self.t);
        self.readers.fetch_sub(1, Ordering::SeqCst);
    }
}

/* ---------- the header ---------- */

/// The fields of `meta`.
#[derive(Clone, Debug)]
struct Header {
    fields: BTreeMap<String, String>,
}

impl Header {
    fn get(&self, k: &str) -> Option<&str> {
        self.fields.get(k).map(String::as_str)
    }
    fn int(&self, k: &str) -> Result<i64, OpenError> {
        self.get(k).and_then(|v| v.parse().ok()).ok_or_else(|| OpenError::Corrupt(format!("header field {k}")))
    }
}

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

/// Check a header field by field (design D5, D14); nothing is written before this passes.
// @tg: implements:: [[openspec:persistence#On-disk format header]]
// @tg: implements:: [[openspec:persistence#Incompatible databases are refused]]
// @tg: implements:: [[openspec:persistence#Base version is checked on open]]
fn check_header(h: &Header, path: &Path, hash: HashFn) -> Result<(), OpenError> {
    if h.get("magic").is_none() || h.get("store_id").is_none() {
        return Err(OpenError::IncompleteCreate { path: path.to_path_buf() });
    }
    let want = [
        ("magic", MAGIC.to_string()),
        ("kind", KIND.to_string()),
        ("format", FORMAT.to_string()),
        ("storage", STORAGE.to_string()),
        ("identity", IDENTITY.to_string()),
        ("hash", hash_name(hash).to_string()),
    ];
    for (k, v) in want {
        let found = h.get(k).unwrap_or("");
        if found != v {
            return Err(OpenError::Incompatible { path: path.to_path_buf(), field: k.to_string(), found: found.to_string(), supported: v });
        }
    }
    let set: u32 = h.get("index_set").and_then(|v| v.parse().ok()).unwrap_or(0);
    if set > INDEX_SET {
        return Err(OpenError::Incompatible {
            path: path.to_path_buf(),
            field: "index_set".into(),
            found: set.to_string(),
            supported: format!("at most {INDEX_SET}"),
        });
    }
    let base = hex(&metastrudel_core::vocab::base_version(hash));
    let found = h.get("base").unwrap_or("");
    if found != base {
        return Err(OpenError::IncompatibleBase { path: path.to_path_buf(), found: found.to_string(), supported: vec![base] });
    }
    Ok(())
}

/* ---------- the store ---------- */

struct Shared {
    last: Timestamp,
    last_checker: Option<String>,
}

/// A durable store in one redb database file.
// @tg: implements:: [[openspec:persistence#Redb store]]
pub struct RedbStore {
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
    writer: Mutex<()>,
    shared: RwLock<Shared>,
    registry: Arc<Registry>,
    poisoned: AtomicBool,
    touched: AtomicU64,
    stats: Arc<IoStats>,
    opts: OpenOptions,
    readers: Arc<AtomicU32>,
    last_run: Mutex<Option<RetentionRun>>,
}

impl std::fmt::Debug for RedbStore {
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
    t.versions.insert(keys::version(i, s).as_slice(), keys::record(e).as_slice()).map_err(w)?;
    t.by_home.insert(keys::by_home(e.home, e.ty, i, s).as_slice(), EMPTY).map_err(w)?;
    t.by_type.insert(keys::by_type(e.ty, i, s).as_slice(), EMPTY).map_err(w)?;
    t.members.insert(keys::members(e.home, i, i, s).as_slice(), EMPTY).map_err(w)?;
    t.by_tx.insert(keys::by_tx(s, EventKind::Assert, i, s).as_slice(), EMPTY).map_err(w)?;
    if let Some((sub, o)) = &e.link {
        t.spo.insert(keys::spo(*sub, e.ty, i, s).as_slice(), EMPTY).map_err(w)?;
        t.ops.insert(keys::ops(o, e.ty, *sub, i, s).as_slice(), EMPTY).map_err(w)?;
        if let Term::Ref(x) = o {
            if is_membership_type_live(&t.spo, &t.versions, e.ty)? {
                t.members.insert(keys::members(*sub, *x, i, s).as_slice(), EMPTY).map_err(w)?;
            }
        }
    }
    Ok(())
}

/// Remove a version and every index entry it may have.
fn remove(t: &mut Tabs<'_>, e: &Element) -> Result<(), StoreError> {
    let w = |e: redb::StorageError| read_err("compact", e);
    let (i, s) = (e.id, e.tx.start);
    t.versions.remove(keys::version(i, s).as_slice()).map_err(w)?;
    t.by_home.remove(keys::by_home(e.home, e.ty, i, s).as_slice()).map_err(w)?;
    t.by_type.remove(keys::by_type(e.ty, i, s).as_slice()).map_err(w)?;
    t.members.remove(keys::members(e.home, i, i, s).as_slice()).map_err(w)?;
    t.by_tx.remove(keys::by_tx(s, EventKind::Assert, i, s).as_slice()).map_err(w)?;
    if let Some(end) = e.tx.end {
        t.by_tx.remove(keys::by_tx(end, EventKind::Retract, i, s).as_slice()).map_err(w)?;
    }
    if let Some((sub, o)) = &e.link {
        t.spo.remove(keys::spo(*sub, e.ty, i, s).as_slice()).map_err(w)?;
        t.ops.remove(keys::ops(o, e.ty, *sub, i, s).as_slice()).map_err(w)?;
        if let Term::Ref(x) = o {
            t.members.remove(keys::members(*sub, *x, i, s).as_slice()).map_err(w)?;
        }
    }
    Ok(())
}

fn put_meta(t: &mut Tabs<'_>, k: &str, v: &str) -> Result<(), StoreError> {
    t.meta.insert(k.as_bytes(), v.as_bytes()).map_err(|e| read_err("commit", e))?;
    Ok(())
}

impl RedbStore {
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
            f(&mut t)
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
    pub fn rebuild_indexes(&self) -> Result<(), StoreError> {
        let _w = self.writer.lock().unwrap();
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
            // sub_of links first, so membership rows see the type family
            let (subs, rest): (Vec<&Element>, Vec<&Element>) = all.iter().partition(|e| e.ty == p::SUB_OF);
            let w2 = |e: redb::StorageError| read_err("rebuild", e);
            for e in subs.into_iter().chain(rest) {
                let (i, s) = (e.id, e.tx.start);
                t.by_home.insert(keys::by_home(e.home, e.ty, i, s).as_slice(), EMPTY).map_err(w2)?;
                t.by_type.insert(keys::by_type(e.ty, i, s).as_slice(), EMPTY).map_err(w2)?;
                t.members.insert(keys::members(e.home, i, i, s).as_slice(), EMPTY).map_err(w2)?;
                t.by_tx.insert(keys::by_tx(s, EventKind::Assert, i, s).as_slice(), EMPTY).map_err(w2)?;
                t.commits.insert(keys::ts(s).as_slice(), EMPTY).map_err(w2)?;
                if let Some(end) = e.tx.end {
                    t.by_tx.insert(keys::by_tx(end, EventKind::Retract, i, s).as_slice(), EMPTY).map_err(w2)?;
                    t.commits.insert(keys::ts(end).as_slice(), EMPTY).map_err(w2)?;
                }
                if let Some((sub, o)) = &e.link {
                    t.spo.insert(keys::spo(*sub, e.ty, i, s).as_slice(), EMPTY).map_err(w2)?;
                    t.ops.insert(keys::ops(o, e.ty, *sub, i, s).as_slice(), EMPTY).map_err(w2)?;
                }
            }
            for e in &all {
                if let Some((sub, Term::Ref(x))) = &e.link {
                    if is_membership_type_live(&t.spo, &t.versions, e.ty)? {
                        t.members.insert(keys::members(*sub, *x, e.id, e.tx.start).as_slice(), EMPTY).map_err(w2)?;
                    }
                }
            }
            let horizon = self.registry.horizon();
            let below: Vec<Vec<u8>> = prefix_range(&t.commits, &[], None, usize::MAX)?
                .into_iter()
                .map(|(k, _)| k)
                .filter(|k| keys::read_ts(k) < horizon)
                .collect();
            for k in below {
                t.commits.remove(k.as_slice()).map_err(w2)?;
            }
            put_meta(&mut t, "index_set", &INDEX_SET.to_string())?;
        }
        w.commit().map_err(|e| read_err("rebuild", e))?;
        Ok(())
    }

    fn create(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(RedbStore, OpenReport), OpenError> {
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
        let id = StoreId::fresh();
        let base = metastrudel_core::vocab::base();
        let last = kernel::last_tx(&base);
        {
            let mut w = db.begin_write().map_err(io_err)?;
            w.set_durability(Durability::Immediate);
            {
                let mut t = tabs(&w).map_err(io_err)?;
                // sub_of links first, so membership rows see the type family
                let (subs, rest): (Vec<&Element>, Vec<&Element>) = base.iter().partition(|e| e.ty == p::SUB_OF);
                for e in subs.into_iter().chain(rest) {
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
                return RedbStore::open_existing(path, clock, hash, opts, None);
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
        let store = RedbStore::assemble(db, backing, path, clock, hash, opts, stats, id, last, MIN_TIMESTAMP, None);
        Ok((store, OpenReport { created: true, ..OpenReport::default() }))
    }

    #[allow(clippy::too_many_arguments)]
    fn assemble(db: Database, backing: (std::fs::File, Option<Arc<dyn FaultHook>>), path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, stats: Arc<IoStats>, id: StoreId,
        last: Timestamp, horizon: Timestamp, last_checker: Option<String>) -> RedbStore {
        RedbStore {
            db: RwLock::new(db),
            lock: backing.0,
            hook: backing.1,
            path: path.to_path_buf(),
            clock,
            hash,
            id,
            writer: Mutex::new(()),
            shared: RwLock::new(Shared { last, last_checker }),
            registry: Arc::new(Registry::new(horizon)),
            poisoned: AtomicBool::new(false),
            touched: AtomicU64::new(0),
            stats,
            opts,
            readers: Arc::new(AtomicU32::new(0)),
            last_run: Mutex::new(None),
        }
    }

    fn open_existing(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(RedbStore, OpenReport), OpenError> {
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
        check_header(&header, path, hash)?;
        let recovered = Arc::new(AtomicBool::new(false));
        let r2 = recovered.clone();
        let stats = Arc::new(IoStats::default());
        let db = redb::Builder::new()
            .set_repair_callback(move |_| r2.store(true, Ordering::SeqCst))
            .create_with_backend(LockedFile::new(file.try_clone().map_err(io_err)?, path, stats.clone(), hook.clone()))
            .map_err(|e| OpenError::Corrupt(e.to_string()))?;
        let backing = (file, hook);
        let id = StoreId::from_raw(header.int("store_id")? as u64);
        let store = RedbStore::assemble(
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
        let rebuilt = set < INDEX_SET;
        if rebuilt {
            store.rebuild_indexes().map_err(|e| OpenError::Io(e.to_string()))?;
        }
        Ok((store, OpenReport { created: false, rebuilt_indexes: rebuilt, recovered: recovered.load(Ordering::SeqCst) }))
    }

    /// Open with a fault hook in the storage layer (the fault layer of task 7.2).
    pub fn open_with_hook(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(RedbStore, OpenReport), OpenError> {
        opts.retention.validate()?;
        let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        if !dir.is_dir() {
            return Err(OpenError::Io(format!("{}: the directory does not exist", path.display())));
        }
        if let Some(fs) = network_fs(dir) {
            return Err(OpenError::NetworkFileSystem { path: path.to_path_buf(), fs });
        }
        if path.exists() {
            RedbStore::open_existing(path, clock, hash, opts, hook)
        } else {
            RedbStore::create(path, clock, hash, opts, hook)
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
    store: &'a RedbStore,
    at: AsOf,
    txn: ReadTransaction,
    _reg: Registration,
}

/// The write transaction: the store's writer lock and the pending delta.
pub struct RedbTx<'a> {
    store: &'a RedbStore,
    _guard: std::sync::MutexGuard<'a, ()>,
    delta: Delta,
}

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
        let guard = self.writer.try_lock().map_err(|_| StoreError::WriteBusy)?;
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
        let versions = self
            .read()
            .ok()
            .and_then(|t| t.open_table(VERSIONS).ok())
            .and_then(|t| t.len().ok())
            .unwrap_or(0);
        Counters { versions, versions_touched: self.touched.load(Ordering::SeqCst) }
    }

    // @tg: implements:: [[openspec:store#History scans]]
    // @tg: implements:: [[openspec:store#History scans below the horizon]]
    // @tg: implements:: [[openspec:store#Transaction-time index]]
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
        let _w = self.writer.try_lock().map_err(|_| StoreError::WriteBusy)?;
        self.compact_locked(h)
    }

    fn horizon(&self) -> Timestamp {
        self.registry.horizon()
    }
}

impl RedbStore {
    /// Move live pages down and truncate the file once no view or history
    /// scan is open: redb reuses freed pages but does not give back space
    /// freed in the middle of the file. A view that is open defers it to the
    /// next compaction (`openspec:persistence#Long-lived views defer reuse`).
    fn shrink(&self) {
        if !self.registry.reg.lock().unwrap().open.is_empty() {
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
        self.registry.publish(h);
        let reached = self.registry.clamp(h);
        let r = self.write_txn("compact", |t| {
            let mut dead = Vec::new();
            for (k, v) in prefix_range(&t.versions, &[], None, usize::MAX)? {
                let e = keys::read_record(keys::tail(&k), &v)?;
                if !kernel::retained(reached, &e) {
                    dead.push(e);
                }
            }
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
    store: &'a RedbStore,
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
            for e in d.versions() {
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
        Ok(())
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

    fn member_ok(&self, m: Id, e: &Element, memb: &HashSet<Id>) -> Result<bool, StoreError> {
        if e.home == m {
            return Ok(true);
        }
        let spo = self.table(SPO)?;
        let versions = self.table(VERSIONS)?;
        let rows = prefix_range(&spo, &keys::id(m), None, usize::MAX)?;
        self.touch(rows.len());
        for (k, _) in rows {
            let ty = keys::read_id(&k[keys::ID..]);
            if memb.contains(&ty) {
                let l = get_version(&versions, keys::tail(&k))?;
                if self.at.visible(&l) && l.object_ref() == Some(e.id) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn count(&self, d: Def, prefix: &[u8]) -> Result<u64, StoreError> {
        Ok(prefix_range(&self.table(d)?, prefix, None, usize::MAX)?.len() as u64)
    }

    /// The index a scan reads: the least entry count among the pattern's indexed constraints.
    fn source(&self, pat: &ScanPattern, subs: &Option<Vec<Id>>) -> Result<(Source, u64), StoreError> {
        let exact = match pat.ty {
            Some(TyFilter::Exact(t)) => Some(t),
            _ => None,
        };
        let with_ty = |k: keys::K| match exact {
            Some(t) => k.id(t).done(),
            None => k.done(),
        };
        let total = self.table(VERSIONS)?.len().map_err(|e| read_err("view", e))?;
        let mut best = (Source { def: VERSIONS, prefixes: vec![vec![]], members: false, primary: true }, total);
        let mut offer = |src: Source, n: u64| {
            if n < best.1 {
                best = (src, n);
            }
        };
        if let Some(s) = pat.subject {
            let n = self.count(SPO, &keys::id(s))?;
            offer(Source { def: SPO, prefixes: vec![with_ty(keys::K::new().id(s))], members: false, primary: false }, n);
        }
        if let Some(o) = &pat.object {
            let n = self.count(OPS, &keys::K::new().term(o).done())?;
            offer(Source { def: OPS, prefixes: vec![with_ty(keys::K::new().term(o))], members: false, primary: false }, n);
        }
        if let Some(m) = pat.member_of {
            let n = self.count(MEMBERS, &keys::id(m))?;
            offer(Source { def: MEMBERS, prefixes: vec![keys::id(m).to_vec()], members: true, primary: false }, n);
        }
        if let Some(h) = pat.home {
            let n = self.count(BY_HOME, &keys::id(h))?;
            offer(Source { def: BY_HOME, prefixes: vec![with_ty(keys::K::new().id(h))], members: false, primary: false }, n);
        }
        if let Some(t) = exact {
            let n = self.count(BY_TYPE, &keys::id(t))?;
            offer(Source { def: BY_TYPE, prefixes: vec![keys::id(t).to_vec()], members: false, primary: false }, n);
        }
        if let Some(ts) = subs {
            let mut n = 0;
            for t in ts {
                n += self.count(BY_TYPE, &keys::id(*t))?;
            }
            offer(Source { def: BY_TYPE, prefixes: ts.iter().map(|t| keys::id(*t).to_vec()).collect(), members: false, primary: false }, n);
        }
        Ok(best)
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

/// The index a streaming scan reads: one or more key prefixes of a table.
#[derive(Clone)]
struct Source {
    def: Def,
    prefixes: Vec<Vec<u8>>,
    /// A `members` scan: rows name members, whose versions are the candidates.
    members: bool,
    /// The primary `versions` table: rows are the records themselves.
    primary: bool,
}

/// A streaming scan: batches of 64 index entries from the view's read transaction.
struct ScanIter<'a> {
    view: &'a RedbView<'a>,
    pat: ScanPattern,
    source: Source,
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
        let table = self.view.table(self.source.def)?;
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
impl Stats for RedbView<'_> {
    fn versions(&self) -> u64 {
        self.table(VERSIONS).ok().and_then(|t| t.len().ok()).unwrap_or(0)
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        let subs = match p.ty {
            Some(TyFilter::WithSubtypes(t)) => self.subtypes(t).ok().map(|s| s.into_iter().collect()),
            _ => None,
        };
        self.source(p, &subs).map(|s| s.1).unwrap_or(u64::MAX)
    }
    fn distinct(&self, key: IndexKey) -> u64 {
        let (d, width): (Def, Option<usize>) = match key {
            IndexKey::Id => (VERSIONS, Some(keys::ID)),
            IndexKey::Subject => (SPO, Some(keys::ID)),
            IndexKey::Object => (OPS, None),
            IndexKey::Home => (BY_HOME, Some(keys::ID)),
            IndexKey::Type => (BY_TYPE, Some(keys::ID)),
            IndexKey::Member => (MEMBERS, Some(keys::ID)),
        };
        let Ok(t) = self.table(d) else { return 1 };
        let Ok(rows) = prefix_range(&t, &[], None, usize::MAX) else { return 1 };
        let mut keys_: HashSet<Vec<u8>> = HashSet::new();
        for (k, _) in rows {
            let w = width.unwrap_or_else(|| 4 + u32::from_be_bytes(k[..4].try_into().unwrap()) as usize);
            keys_.insert(k[..w].to_vec());
        }
        (keys_.len() as u64).max(1)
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

    fn apply_retention(&self) -> Result<RetentionRun, StoreError> {
        let policy = self.opts.retention.clone();
        let now = self.clock.now();
        let last = self.last_commit();
        let horizon = self.horizon();
        let run = if policy.keeps_all() {
            RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome: RetentionOutcome::Compacted }
        } else if clock_ahead(&policy, now, last) {
            RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome: RetentionOutcome::ClockAhead }
        } else {
            let Ok(_w) = self.writer.try_lock() else {
                let run = RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome: RetentionOutcome::SkippedWriterOpen };
                *self.last_run.lock().unwrap() = Some(run.clone());
                return Ok(run);
            };
            if self.poisoned.load(Ordering::SeqCst) {
                return Err(StoreError::Poisoned);
            }
            let txn = self.read()?;
            let all: Vec<Element> = prefix_range(&txn.open_table(VERSIONS).map_err(|e| read_err("retention", e))?, &[], None, usize::MAX)?
                .into_iter()
                .map(|(k, v)| keys::read_record(keys::tail(&k), &v))
                .collect::<Result<_, _>>()?;
            drop(txn);
            let target = retention_target(&policy, now, last, &commit_times(horizon, &all));
            let c = self.compact_locked(target)?;
            RetentionRun { clock: now, target, horizon: c.horizon, removed: c.removed, outcome: RetentionOutcome::Compacted }
        };
        *self.last_run.lock().unwrap() = Some(run.clone());
        Ok(run)
    }

    fn retention_status(&self) -> RetentionStatus {
        RetentionStatus { policy: self.opts.retention.clone(), horizon: self.horizon(), last_run: self.last_run.lock().unwrap().clone() }
    }

    fn last_checker(&self) -> Option<String> {
        self.shared.read().unwrap().last_checker.clone()
    }

    /// Release the lock and close the file: dropping the database closes the
    /// locked file descriptor.
    fn close(self) -> Result<(), StoreError> {
        drop(self);
        Ok(())
    }
}

/// The content hash of a database's header (`blake3` unless written otherwise).
pub fn default_hash() -> HashFn {
    blake3
}
