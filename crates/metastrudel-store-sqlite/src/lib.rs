//! Durable Metastrudel store on SQLite (add-persistent-stores, task 8.1).
//!
//! One database file in WAL mode, locked by the store before SQLite opens it
//! (design D7), holding the tables of design D5 as `WITHOUT ROWID` tables with
//! the same keys as the redb store: the primary `versions` records (canonical
//! bytes and a CRC32C), six logical indexes, `by_tx` for history scans,
//! `commits` for the retention policy, and `meta` with the header. Every
//! commit and compaction is one `BEGIN IMMEDIATE … COMMIT` on the writer
//! connection with `synchronous = FULL` and `fullfsync` (design D6); the
//! in-process last commit, horizon and last checker advance only after it
//! returns, so no view sees a commit that is not durable. Views read through
//! reader connections, each in its own read transaction, opened on demand up
//! to `max_readers`, and follow the register-then-recheck protocol of design D2.
// The SQLite VFS shim of the fault-injection feature is the only unsafe code (design risks).
#![cfg_attr(not(feature = "fault-injection"), forbid(unsafe_code))]

pub mod backend;
#[cfg(feature = "fault-injection")]
pub mod fault;
pub mod keys;

use backend::{network_fs, DbLock, FaultHook};
use metastrudel_core::identity::{blake3, weak8, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::prelude as p;
use metastrudel_core::store::compaction::{clock_ahead, retention_target};
use metastrudel_core::store::durable::*;
use metastrudel_core::*;
use rusqlite::{Connection, OpenFlags, OptionalExtension};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, RwLock};
use std::time::Duration;

/// Key/value pairs read from a table.
type Rows = Vec<(Vec<u8>, Vec<u8>)>;

const VERSIONS: &str = "versions";
const SPO: &str = "spo";
const OPS: &str = "ops";
const BY_HOME: &str = "by_home";
const BY_TYPE: &str = "by_type";
const MEMBERS: &str = "members";
const BY_TX: &str = "by_tx";
const COMMITS: &str = "commits";

/// The derived tables: dropped and rebuilt for an older index set (design D5).
const DERIVED: [&str; 7] = [SPO, OPS, BY_HOME, BY_TYPE, MEMBERS, BY_TX, COMMITS];

/// The tables of design D5.
const SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS versions (k BLOB PRIMARY KEY, v BLOB NOT NULL) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS spo (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS ops (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS by_home (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS by_type (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS members (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS by_tx (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID;
CREATE TABLE IF NOT EXISTS commits (k BLOB PRIMARY KEY, v BLOB) WITHOUT ROWID;
";

/// Header fields this binary writes and supports (design D5, ADR 0059).
pub const MAGIC: &str = "metastrudel";
pub const KIND: &str = "sqlite";
pub const FORMAT: &str = "1";
pub const STORAGE: &str = "0x01";
pub const IDENTITY: &str = "metastrudel/v1";
/// 2: `members` holds the Links of a Membership subtype made in the same
/// commit as its `sub_of` Link; a database of set 1 may miss them.
pub const INDEX_SET: u32 = 2;

/// The redb file signature.
const REDB_MAGIC: [u8; 9] = [b'r', b'e', b'd', b'b', 0x1A, 0x0A, 0xA9, 0x0D, 0x0A];
const SQLITE_MAGIC: &[u8; 16] = b"SQLite format 3\0";

/// Index entries read per batch of a streaming scan.
const BATCH: usize = 64;

/// A `PASSIVE` checkpoint runs after a commit once the log is larger (design D6).
const WAL_LIMIT: u64 = 64 << 20;

/// How long a connection waits for SQLite's own locks between this store's
/// connections (a reader starting while the writer checkpoints).
const BUSY: Duration = Duration::from_secs(5);

const EMPTY: &[u8] = &[];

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

/// Whether a failed storage call may have applied (design D4): a commit's
/// only sync is the sync of its log frames, and everything before it is
/// rolled back by SQLite; a failed sync may have made the frames durable.
fn applied_of(e: &rusqlite::Error) -> Applied {
    use rusqlite::ffi;
    match e {
        rusqlite::Error::SqliteFailure(f, _) if f.extended_code == ffi::SQLITE_IOERR_FSYNC || f.extended_code == ffi::SQLITE_IOERR_DIR_FSYNC => {
            Applied::Unknown
        }
        _ => Applied::No,
    }
}

/// The write-ahead log of the database at `path`.
fn wal_path(path: &Path) -> PathBuf {
    let mut s = path.as_os_str().to_os_string();
    s.push("-wal");
    PathBuf::from(s)
}

/// A connection to the database at `path` with the durability settings of
/// design D6, through the fault layer's VFS when there is one.
fn connect_to(path: &Path, hook: &Option<Arc<dyn FaultHook>>) -> rusqlite::Result<Connection> {
    let flags = OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    let c = match hook {
        Some(h) => Connection::open_with_flags_and_vfs(path, flags, h.vfs().as_str())?,
        None => Connection::open_with_flags(path, flags)?,
    };
    c.busy_timeout(BUSY)?;
    // automatic checkpoints are off: the writer checkpoints after its commits
    c.execute_batch("PRAGMA synchronous = FULL; PRAGMA fullfsync = ON; PRAGMA checkpoint_fullfsync = ON; PRAGMA wal_autocheckpoint = 0;")?;
    c.set_prepared_statement_cache_capacity(64);
    Ok(c)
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
    /// No view or history scan is open.
    fn idle(&self) -> bool {
        self.reg.lock().unwrap().open.is_empty()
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

/// The header of the database `c` reads, or `None` when it has no `meta`.
fn read_header(c: &Connection, path: &Path) -> Result<Option<Header>, OpenError> {
    let n: i64 = c
        .query_row("SELECT count(*) FROM sqlite_schema WHERE type = 'table' AND name = 'meta'", [], |r| r.get(0))
        .map_err(|_| OpenError::IncompleteCreate { path: path.to_path_buf() })?;
    if n == 0 {
        return Ok(None);
    }
    let corrupt = |e: rusqlite::Error| OpenError::Corrupt(e.to_string());
    let mut st = c.prepare("SELECT k, v FROM meta").map_err(corrupt)?;
    let fields = st
        .query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)))
        .map_err(corrupt)?
        .collect::<Result<BTreeMap<_, _>, _>>()
        .map_err(corrupt)?;
    Ok(Some(Header { fields }))
}

/// A path as the file name of an SQLite URI.
fn uri_path(path: &Path) -> String {
    let s = path.to_string_lossy().replace('\\', "/");
    let mut out = String::new();
    if s.as_bytes().get(1) == Some(&b':') {
        out.push('/'); // a Windows drive
    }
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b"-._~/".contains(&b) || (b == b':' && !out.is_empty()) {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// Read the header without changing any file of the database (design D5):
/// through a read-only `immutable` connection when the log holds no frames,
/// so SQLite reads the main file only and creates no `-wal` or `-shm`; when
/// the log holds frames, from a copy of the main file and the log, so that
/// SQLite's log replay cannot touch the originals.
// @tg: implements:: [[openspec:persistence#Refusal leaves the files unchanged]]
fn read_header_at(path: &Path, wal_frames: bool) -> Result<Option<Header>, OpenError> {
    let incomplete = || OpenError::IncompleteCreate { path: path.to_path_buf() };
    if !wal_frames {
        let uri = format!("file:{}?immutable=1", uri_path(path));
        let flags = OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_URI | OpenFlags::SQLITE_OPEN_NO_MUTEX;
        let c = Connection::open_with_flags(&uri, flags).map_err(|_| incomplete())?;
        return read_header(&c, path);
    }
    static N: AtomicU64 = AtomicU64::new(0);
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
    let tmp = std::env::temp_dir().join(format!("metastrudel-header-{}-{nanos}-{}", std::process::id(), N.fetch_add(1, Ordering::SeqCst)));
    let r = (|| {
        std::fs::create_dir_all(&tmp).map_err(io_err)?;
        let copy = tmp.join("db");
        std::fs::copy(path, &copy).map_err(io_err)?;
        std::fs::copy(wal_path(path), wal_path(&copy)).map_err(io_err)?;
        let flags = OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_NO_MUTEX;
        let c = Connection::open_with_flags(&copy, flags).map_err(|_| incomplete())?;
        read_header(&c, path)
    })();
    let _ = std::fs::remove_dir_all(&tmp);
    r
}

/// The file signature and the first page, before the lock and before SQLite
/// touches the file: another store kind, or a file shorter than one page, is
/// refused here.
fn check_signature(path: &Path) -> Result<(), OpenError> {
    use std::io::Read;
    let incomplete = || OpenError::IncompleteCreate { path: path.to_path_buf() };
    let f = std::fs::File::open(path).map_err(io_err)?;
    let len = f.metadata().map_err(io_err)?.len();
    let mut head = Vec::with_capacity(100);
    f.take(100).read_to_end(&mut head).map_err(io_err)?;
    let kind = |found: &str| OpenError::Incompatible { path: path.to_path_buf(), field: "kind".into(), found: found.into(), supported: KIND.into() };
    if head.len() >= REDB_MAGIC.len() && head[..REDB_MAGIC.len()] == REDB_MAGIC {
        return Err(kind("redb"));
    }
    if head.len() < SQLITE_MAGIC.len() {
        return Err(incomplete());
    }
    if &head[..16] != SQLITE_MAGIC {
        return Err(kind("unknown"));
    }
    if head.len() < 18 {
        return Err(incomplete());
    }
    // a complete database holds at least its first page
    let page = match u16::from_be_bytes([head[16], head[17]]) {
        1 => 65_536,
        n => n as u64,
    };
    if len < page.max(512) {
        return Err(incomplete());
    }
    Ok(())
}

/// Check a header field by field (design D5, D14); nothing is written before this passes.
// @tg: implements:: [[openspec:persistence#On-disk format header]]
// @tg: implements:: [[openspec:persistence#Incompatible databases are refused]]
// @tg: implements:: [[openspec:persistence#Base version is checked on open]]
fn check_header(h: &Header, path: &Path, hash: HashFn, upgrade: bool) -> Result<usize, OpenError> {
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
    let bases: Vec<String> = metastrudel_core::vocab::base_versions(hash).iter().map(|b| hex(b)).collect();
    let found = h.get("base").unwrap_or("");
    let current = bases.len();
    match bases.iter().position(|b| b == found) {
        Some(i) if i + 1 == current => Ok(current),
        // an earlier base: only `upgrade_base` opens it
        Some(i) if upgrade => Ok(i + 1),
        _ => Err(OpenError::IncompatibleBase {
            path: path.to_path_buf(),
            found: found.to_string(),
            supported: if upgrade { bases } else { vec![bases[current - 1].clone()] },
        }),
    }
}

/* ---------- tables ---------- */

/// The keys (and values) of `table` with prefix `prefix`, after `after`, at most `limit`.
fn rows(c: &Connection, table: &str, prefix: &[u8], after: Option<&[u8]>, limit: usize) -> Result<Rows, StoreError> {
    let end = keys::prefix_end(prefix);
    let lo = if after.is_some() { ">" } else { ">=" };
    let sql = match &end {
        Some(_) => format!("SELECT k, v FROM {table} WHERE k {lo} ?1 AND k < ?2 ORDER BY k LIMIT ?3"),
        None => format!("SELECT k, v FROM {table} WHERE k {lo} ?1 AND ?2 IS NOT NULL ORDER BY k LIMIT ?3"),
    };
    let limit = limit.min(i64::MAX as usize) as i64;
    let e = |e| read_err("scan", e);
    let mut st = c.prepare_cached(&sql).map_err(e)?;
    let out = st
        .query_map(rusqlite::params![after.unwrap_or(prefix), end.unwrap_or_default(), limit], |r| {
            Ok((r.get::<_, Vec<u8>>(0)?, r.get::<_, Option<Vec<u8>>>(1)?.unwrap_or_default()))
        })
        .map_err(e)?
        .collect::<Result<Rows, _>>()
        .map_err(e)?;
    Ok(out)
}

/// The number of keys of `table` with prefix `prefix`.
fn count(c: &Connection, table: &str, prefix: &[u8]) -> Result<u64, StoreError> {
    let end = keys::prefix_end(prefix);
    let sql = match &end {
        Some(_) => format!("SELECT count(*) FROM {table} WHERE k >= ?1 AND k < ?2"),
        None => format!("SELECT count(*) FROM {table} WHERE k >= ?1 AND ?2 IS NOT NULL"),
    };
    let e = |e| read_err("scan", e);
    let mut st = c.prepare_cached(&sql).map_err(e)?;
    let n: i64 = st.query_row(rusqlite::params![prefix, end.unwrap_or_default()], |r| r.get(0)).map_err(e)?;
    Ok(n as u64)
}

/// The number of keys of `table` with prefix `prefix`, counted up to `cap`.
fn count_up_to(c: &Connection, table: &str, prefix: &[u8], cap: u64) -> Result<u64, StoreError> {
    let end = keys::prefix_end(prefix);
    let sql = match &end {
        Some(_) => format!("SELECT count(*) FROM (SELECT 1 FROM {table} WHERE k >= ?1 AND k < ?2 LIMIT ?3)"),
        None => format!("SELECT count(*) FROM (SELECT 1 FROM {table} WHERE k >= ?1 AND ?2 IS NOT NULL LIMIT ?3)"),
    };
    let e = |e| read_err("scan", e);
    let mut st = c.prepare_cached(&sql).map_err(e)?;
    let cap = cap.min(i64::MAX as u64) as i64;
    let n: i64 = st.query_row(rusqlite::params![prefix, end.unwrap_or_default(), cap], |r| r.get(0)).map_err(e)?;
    Ok(n as u64)
}

/// Every key of `table`.
fn all_keys(c: &Connection, table: &str) -> Result<Vec<Vec<u8>>, StoreError> {
    let e = |e| read_err("scan", e);
    let mut st = c.prepare_cached(&format!("SELECT k FROM {table} ORDER BY k")).map_err(e)?;
    let out = st.query_map([], |r| r.get::<_, Vec<u8>>(0)).map_err(e)?.collect::<Result<_, _>>().map_err(e)?;
    Ok(out)
}

fn get_version(c: &Connection, key: (Id, Timestamp)) -> Result<Element, StoreError> {
    let k = keys::version(key.0, key.1);
    let mut st = c.prepare_cached("SELECT v FROM versions WHERE k = ?1").map_err(|e| read_err("get", e))?;
    let v: Vec<u8> = st
        .query_row([k], |r| r.get(0))
        .optional()
        .map_err(|e| read_err("get", e))?
        .ok_or(StoreError::Corrupt { id: key.0, tx_start: key.1 })?;
    keys::read_record(key, &v)
}

/// Every stored version of `id`.
fn versions_of(c: &Connection, id: Id) -> Result<Vec<Element>, StoreError> {
    rows(c, VERSIONS, &keys::id(id), None, usize::MAX)?
        .into_iter()
        .map(|(k, v)| keys::read_record((keys::read_id(&k), keys::read_ts(&k[keys::ID..])), &v))
        .collect()
}

/// Every stored version.
fn all_versions(c: &Connection) -> Result<Vec<Element>, StoreError> {
    rows(c, VERSIONS, &[], None, usize::MAX)?.into_iter().map(|(k, v)| keys::read_record(keys::tail(&k), &v)).collect()
}

fn put(c: &Connection, table: &str, k: &[u8], v: &[u8], op: &'static str) -> Result<(), StoreError> {
    let mut st = c.prepare_cached(&format!("INSERT OR REPLACE INTO {table} (k, v) VALUES (?1, ?2)")).map_err(|e| read_err(op, e))?;
    st.execute(rusqlite::params![k, v]).map_err(|e| read_err(op, e))?;
    Ok(())
}

/// Delete a key; whether it was there.
fn del(c: &Connection, table: &str, k: &[u8], op: &'static str) -> Result<bool, StoreError> {
    let mut st = c.prepare_cached(&format!("DELETE FROM {table} WHERE k = ?1")).map_err(|e| read_err(op, e))?;
    Ok(st.execute([k]).map_err(|e| read_err(op, e))? > 0)
}

fn put_meta(c: &Connection, k: &str, v: &str) -> Result<(), StoreError> {
    let mut st = c.prepare_cached("INSERT OR REPLACE INTO meta (k, v) VALUES (?1, ?2)").map_err(|e| read_err("commit", e))?;
    st.execute([k, v]).map_err(|e| read_err("commit", e))?;
    Ok(())
}

/// Whether `t` is in the Membership family among live `sub_of` links
/// (`member-type` keeps it fixed while the type has live links).
fn is_membership_type_live(c: &Connection, t: Id) -> Result<bool, StoreError> {
    let mut seen: HashSet<Id> = [t].into();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        if x == p::MEMBERSHIP {
            return Ok(true);
        }
        let prefix = keys::K::new().id(x).id(p::SUB_OF).done();
        for (k, _) in rows(c, SPO, &prefix, None, usize::MAX)? {
            let v = get_version(c, keys::tail(&k))?;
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

/// The versions of a commit in the order their index entries are made:
/// `sub_of` Links first, so that a Link of a Membership subtype made in the
/// same commit finds its type in the family and gets its `members` row.
// @tg: implements:: [[decisions#The member index sees types made in the same commit]]
fn sub_of_first(vs: &[Element]) -> impl Iterator<Item = &Element> {
    let (subs, rest): (Vec<&Element>, Vec<&Element>) = vs.iter().partition(|e| e.ty == p::SUB_OF);
    subs.into_iter().chain(rest)
}

/// Insert a new version and its index entries, counting them in `n`.
fn insert(c: &Connection, e: &Element, n: &mut Counts) -> Result<(), StoreError> {
    let (i, s) = (e.id, e.tx.start);
    let n = &mut n.0;
    n[0] += 1;
    put_counted(c, VERSIONS, &keys::version(i, s), &keys::record(e), Some(keys::ID), &mut n[1])?;
    put_counted(c, BY_HOME, &keys::by_home(e.home, e.ty, i, s), EMPTY, Some(keys::ID), &mut n[4])?;
    put_counted(c, BY_TYPE, &keys::by_type(e.ty, i, s), EMPTY, Some(keys::ID), &mut n[5])?;
    put_counted(c, MEMBERS, &keys::members(e.home, i, i, s), EMPTY, Some(keys::ID), &mut n[6])?;
    put(c, BY_TX, &keys::by_tx(s, EventKind::Assert, i, s), EMPTY, "commit")?;
    if let Some((sub, o)) = &e.link {
        put_counted(c, SPO, &keys::spo(*sub, e.ty, i, s), EMPTY, Some(keys::ID), &mut n[2])?;
        put_counted(c, OPS, &keys::ops(o, e.ty, *sub, i, s), EMPTY, None, &mut n[3])?;
        if let Term::Ref(x) = o {
            if is_membership_type_live(c, e.ty)? {
                put_counted(c, MEMBERS, &keys::members(*sub, *x, i, s), EMPTY, Some(keys::ID), &mut n[6])?;
            }
        }
    }
    Ok(())
}

/// Remove a version and every index entry it may have, counting them in `n`.
fn remove(c: &Connection, e: &Element, n: &mut Counts) -> Result<(), StoreError> {
    let (i, s) = (e.id, e.tx.start);
    let n = &mut n.0;
    if del_counted(c, VERSIONS, &keys::version(i, s), Some(keys::ID), &mut n[1])? {
        n[0] -= 1;
    }
    del_counted(c, BY_HOME, &keys::by_home(e.home, e.ty, i, s), Some(keys::ID), &mut n[4])?;
    del_counted(c, BY_TYPE, &keys::by_type(e.ty, i, s), Some(keys::ID), &mut n[5])?;
    del_counted(c, MEMBERS, &keys::members(e.home, i, i, s), Some(keys::ID), &mut n[6])?;
    del(c, BY_TX, &keys::by_tx(s, EventKind::Assert, i, s), "compact")?;
    if let Some(end) = e.tx.end {
        del(c, BY_TX, &keys::by_tx(end, EventKind::Retract, i, s), "compact")?;
    }
    if let Some((sub, o)) = &e.link {
        del_counted(c, SPO, &keys::spo(*sub, e.ty, i, s), Some(keys::ID), &mut n[2])?;
        del_counted(c, OPS, &keys::ops(o, e.ty, *sub, i, s), None, &mut n[3])?;
        if let Term::Ref(x) = o {
            del_counted(c, MEMBERS, &keys::members(*sub, *x, i, s), Some(keys::ID), &mut n[6])?;
        }
    }
    Ok(())
}

/* ---------- planner statistics ---------- */

/// The `meta` fields holding the planner statistics: the number of stored
/// versions, then the number of distinct values of each index key, in
/// `IndexKey` order (id, subject, object, home, type, member).
const COUNT_KEYS: [&str; 7] = ["count.versions", "count.id", "count.subject", "count.object", "count.home", "count.type", "count.member"];

/// The slot of `COUNT_KEYS` that holds the distinct values of `k`.
fn count_slot(k: IndexKey) -> usize {
    match k {
        IndexKey::Id => 1,
        IndexKey::Subject => 2,
        IndexKey::Object => 3,
        IndexKey::Home => 4,
        IndexKey::Type => 5,
        IndexKey::Member => 6,
    }
}

/// The changes one write transaction makes to the statistics, by `COUNT_KEYS` slot.
#[derive(Default)]
struct Counts([i64; 7]);

/// The prefix of an index key that is its key value: an id of `width`
/// bytes, or (`None`, in `ops`) a term with a u32 length prefix.
fn key_value(k: &[u8], width: Option<usize>) -> &[u8] {
    let w = width.unwrap_or_else(|| 4 + u32::from_be_bytes(k[..4].try_into().unwrap()) as usize);
    &k[..w]
}

/// Insert an entry, counting a key value that had no entry before.
fn put_counted(c: &Connection, table: &str, k: &[u8], v: &[u8], width: Option<usize>, n: &mut i64) -> Result<(), StoreError> {
    if rows(c, table, key_value(k, width), None, 1)?.is_empty() {
        *n += 1;
    }
    put(c, table, k, v, "commit")
}

/// Remove an entry, uncounting a key value that has no entry left; whether it was there.
fn del_counted(c: &Connection, table: &str, k: &[u8], width: Option<usize>, n: &mut i64) -> Result<bool, StoreError> {
    let had = del(c, table, k, "compact")?;
    if had && rows(c, table, key_value(k, width), None, 1)?.is_empty() {
        *n -= 1;
    }
    Ok(had)
}

/// A statistic as `meta` holds it, read on `c` (in its transaction, if any).
fn read_count(c: &Connection, slot: usize) -> Option<u64> {
    let mut st = c.prepare_cached("SELECT v FROM meta WHERE k = ?1").ok()?;
    let v: String = st.query_row([COUNT_KEYS[slot]], |r| r.get(0)).optional().ok()??;
    v.parse().ok()
}

/// Add a transaction's changes to the statistics in `meta`.
fn flush_counts(c: &Connection, n: Counts) -> Result<(), StoreError> {
    for (slot, d) in n.0.into_iter().enumerate() {
        if d != 0 {
            let v = read_count(c, slot).unwrap_or(0) as i64 + d;
            put_meta(c, COUNT_KEYS[slot], &v.max(0).to_string())?;
        }
    }
    Ok(())
}

/// The number of distinct key values of `table`: one seek per value.
fn distinct_values(c: &Connection, table: &str, width: Option<usize>) -> Result<u64, StoreError> {
    let e = |e| read_err("rebuild", e);
    let mut st = c.prepare_cached(&format!("SELECT k FROM {table} WHERE k >= ?1 ORDER BY k LIMIT 1")).map_err(e)?;
    let mut n = 0;
    let mut lo: Vec<u8> = Vec::new();
    while let Some(first) = st.query_row([&lo], |r| r.get::<_, Vec<u8>>(0)).optional().map_err(e)? {
        n += 1;
        match keys::prefix_end(key_value(&first, width)) {
            Some(end) => lo = end,
            None => break,
        }
    }
    Ok(n)
}

/// Count the statistics from the tables and write them to `meta`: on a rebuild.
fn recount(c: &Connection) -> Result<(), StoreError> {
    let n = [
        count(c, VERSIONS, &[])?,
        distinct_values(c, VERSIONS, Some(keys::ID))?,
        distinct_values(c, SPO, Some(keys::ID))?,
        distinct_values(c, OPS, None)?,
        distinct_values(c, BY_HOME, Some(keys::ID))?,
        distinct_values(c, BY_TYPE, Some(keys::ID))?,
        distinct_values(c, MEMBERS, Some(keys::ID))?,
    ];
    for (k, v) in COUNT_KEYS.iter().zip(n) {
        put_meta(c, k, &v.to_string())?;
    }
    Ok(())
}

/// Every entry of the derived tables (design D5) that the primary records
/// `all` call for, with horizon `h`: the single source of `rebuild` and `verify`.
fn derived_entries(all: &[Element], h: Timestamp) -> Vec<(&'static str, Vec<u8>)> {
    // types in the Membership family, along live sub_of links
    let mut up: std::collections::HashMap<Id, Vec<Id>> = Default::default();
    for e in all.iter().filter(|e| e.live() && e.ty == p::SUB_OF) {
        if let (Some(s), Some(o)) = (e.subject(), e.object_ref()) {
            up.entry(s).or_default().push(o);
        }
    }
    let membership = |t: Id| {
        let mut seen: HashSet<Id> = [t].into();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            if x == p::MEMBERSHIP {
                return true;
            }
            for o in up.get(&x).into_iter().flatten() {
                if seen.insert(*o) {
                    stack.push(*o);
                }
            }
        }
        false
    };
    let mut out = Vec::new();
    for e in all {
        let (i, s) = (e.id, e.tx.start);
        out.push((BY_HOME, keys::by_home(e.home, e.ty, i, s)));
        out.push((BY_TYPE, keys::by_type(e.ty, i, s)));
        out.push((MEMBERS, keys::members(e.home, i, i, s)));
        out.push((BY_TX, keys::by_tx(s, EventKind::Assert, i, s)));
        if s >= h {
            out.push((COMMITS, keys::ts(s).to_vec()));
        }
        if let Some(end) = e.tx.end {
            out.push((BY_TX, keys::by_tx(end, EventKind::Retract, i, s)));
            if end >= h {
                out.push((COMMITS, keys::ts(end).to_vec()));
            }
        }
        if let Some((sub, o)) = &e.link {
            out.push((SPO, keys::spo(*sub, e.ty, i, s)));
            out.push((OPS, keys::ops(o, e.ty, *sub, i, s)));
            if let Term::Ref(x) = o {
                if membership(e.ty) {
                    out.push((MEMBERS, keys::members(*sub, *x, i, s)));
                }
            }
        }
    }
    out
}

/// A clock for the offline operations, which commit nothing at a chosen time.
struct FixedClock(Timestamp);

impl Clock for FixedClock {
    fn now(&self) -> Timestamp {
        self.0
    }
}

/* ---------- the store ---------- */

struct Shared {
    last: Timestamp,
    last_checker: Option<String>,
}

/// The state a SQLite store shares with its policy thread.
#[doc(hidden)]
pub struct StoreInner {
    /// The writer connection: commits, compactions and the write
    /// transaction's reads, with the writer slot held.
    writer: Mutex<Connection>,
    /// Reader connections not in use.
    pool: Mutex<Vec<Connection>>,
    hook: Option<Arc<dyn FaultHook>>,
    path: PathBuf,
    clock: Arc<dyn Clock>,
    hash: HashFn,
    id: StoreId,
    slot: Slot,
    /// Wakes the policy thread after a commit; `None` under the default policy.
    signal: Mutex<Option<std::sync::mpsc::SyncSender<()>>>,
    runs: AtomicU64,
    shared: RwLock<Shared>,
    registry: Arc<Registry>,
    poisoned: AtomicBool,
    touched: AtomicU64,
    opts: OpenOptions,
    readers: Arc<AtomicU32>,
    last_run: Mutex<Option<RetentionRun>>,
    /// Declared last: the lock is released after the connections close.
    _lock: DbLock,
}

impl std::fmt::Debug for StoreInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SqliteStore").field("path", &self.path).field("id", &self.id).finish_non_exhaustive()
    }
}

/// The identity of a new database: 62 random bits, above any value of the
/// per-process counter of `StoreId::fresh`, so that databases made by
/// different processes, and in-memory stores, differ (ADR 0080). It fits the
/// header's signed integer.
// @tg: implements:: [[openspec:persistence#Store identities are drawn at random]]
// @tg: implements:: [[decisions#A database draws its identity at random]]
fn new_store_id() -> StoreId {
    use std::hash::{BuildHasher, Hasher};
    // `RandomState` is keyed from the operating system's random source
    let mut h = std::collections::hash_map::RandomState::new().build_hasher();
    h.write_u32(std::process::id());
    h.write_u128(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos()));
    StoreId::from_raw((h.finish() >> 2) | (1 << 62))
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

    fn connect(&self) -> rusqlite::Result<Connection> {
        connect_to(&self.path, &self.hook)
    }

    /// A reader connection, from the pool or new, in a read transaction.
    fn reader(&self) -> Result<Connection, StoreError> {
        let pooled = self.pool.lock().unwrap().pop();
        let c = match pooled {
            Some(c) => c,
            None => self.connect().map_err(|e| read_err("view", e))?,
        };
        // the snapshot starts at the first read
        c.execute_batch("BEGIN")
            .and_then(|()| c.query_row("SELECT count(*) FROM meta", [], |r| r.get::<_, i64>(0)))
            .map_err(|e| read_err("view", e))?;
        Ok(c)
    }

    /// End a reader's read transaction and return it to the pool; a
    /// connection that saw a storage error is closed instead.
    fn release(&self, c: Connection, broken: bool) {
        if !broken && (c.is_autocommit() || c.execute_batch("COMMIT").is_ok()) {
            self.pool.lock().unwrap().push(c);
        }
    }

    /// Classify a failed storage write (design D4) and replace the writer
    /// connection, which SQLite may have left in its error state; a failure
    /// that may have applied poisons the store.
    // @tg: implements:: [[openspec:store#Faults before the sync do not poison]]
    fn fail(&self, g: &mut Connection, op: &'static str, cause: String, applied: Applied) -> StoreError {
        if applied == Applied::Unknown {
            self.poisoned.store(true, Ordering::SeqCst);
        }
        match self.connect() {
            Ok(c) => drop(std::mem::replace(g, c)),
            // nothing usable: refuse every later write
            Err(_) => self.poisoned.store(true, Ordering::SeqCst),
        }
        StoreError::Storage { op, cause, applied }
    }

    /// Run one `BEGIN IMMEDIATE … COMMIT` on the writer connection, then the
    /// checkpoint policy of design D6.
    fn write_txn<R>(&self, op: &'static str, f: impl FnOnce(&Connection) -> Result<R, StoreError>) -> Result<R, StoreError> {
        if self.poisoned.load(Ordering::SeqCst) {
            return Err(StoreError::Poisoned);
        }
        let mut g = self.writer.lock().unwrap();
        if let Err(e) = g.execute_batch("BEGIN IMMEDIATE") {
            let applied = applied_of(&e);
            return Err(self.fail(&mut g, op, e.to_string(), applied));
        }
        match f(&g) {
            Ok(v) => match g.execute_batch("COMMIT") {
                Ok(()) => {
                    self.checkpoint(&g);
                    Ok(v)
                }
                Err(e) => {
                    let applied = applied_of(&e);
                    if !g.is_autocommit() {
                        let _ = g.execute_batch("ROLLBACK");
                    }
                    Err(self.fail(&mut g, op, e.to_string(), applied))
                }
            },
            Err(e) => {
                let _ = g.execute_batch("ROLLBACK");
                match e {
                    StoreError::Storage { op, cause, .. } => Err(self.fail(&mut g, op, cause, Applied::No)),
                    e => Err(e),
                }
            }
        }
    }

    /// The checkpoint policy (design D6): `TRUNCATE` when no view is open,
    /// else `PASSIVE` once the log exceeds 64 MiB. Automatic checkpoints are
    /// off. A failed checkpoint leaves the log as it was and is not an error
    /// of the commit, which is durable in the log.
    // @tg: implements:: [[openspec:persistence#Long-lived views defer reuse]]
    // @tg: implements:: [[openspec:persistence#Reclaimed space is reused]]
    fn checkpoint(&self, c: &Connection) {
        if self.registry.idle() {
            // a view opening meanwhile makes it busy at once, not wait
            let _ = c.busy_timeout(Duration::ZERO);
            let _ = c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(()));
            let _ = c.busy_timeout(BUSY);
        } else if std::fs::metadata(wal_path(&self.path)).map(|m| m.len()).unwrap_or(0) > WAL_LIMIT {
            let _ = c.query_row("PRAGMA wal_checkpoint(PASSIVE)", [], |_| Ok(()));
        }
    }

    /// Drop and rebuild the derived tables from the primary records, then
    /// write the current index set (design D5).
    // @tg: implements:: [[openspec:persistence#Derived indexes are rebuilt]]
    pub fn rebuild_indexes_now(&self) -> Result<(), StoreError> {
        let _w = self.slot.acquire()?;
        let h = self.registry.horizon();
        self.write_txn("rebuild", |c| {
            for d in DERIVED {
                c.execute_batch(&format!("DROP TABLE IF EXISTS {d}")).map_err(|e| read_err("rebuild", e))?;
            }
            c.execute_batch(SCHEMA).map_err(|e| read_err("rebuild", e))?;
            let all = all_versions(c)?;
            for (d, k) in derived_entries(&all, h) {
                put(c, d, &k, EMPTY, "rebuild")?;
            }
            recount(c)?;
            put_meta(c, "index_set", &INDEX_SET.to_string())
        })
    }

    /// Create a database atomically (design D6): build it under a temporary
    /// name, checkpoint and close it so no log remains, sync it, publish it
    /// under its name with a hard link, and sync the directory.
    fn create(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(StoreInner, OpenReport), OpenError> {
        let dir = path.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let name = path.file_name().ok_or_else(|| io_err("database path has no file name"))?.to_string_lossy().into_owned();
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let tmp = dir.join(format!("{name}.creating-{}-{nanos}", std::process::id()));
        std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&tmp).map_err(io_err)?;
        let lock = backend::lock(&tmp).map_err(io_err)?.ok_or_else(|| OpenError::Locked { path: tmp.clone() })?;
        let id = new_store_id();
        let base = metastrudel_core::vocab::base();
        let last = kernel::last_tx(&base);
        {
            let c = connect_to(&tmp, &hook).map_err(io_err)?;
            // before the first table: compaction gives freed pages back to the file
            c.execute_batch("PRAGMA auto_vacuum = INCREMENTAL").map_err(io_err)?;
            let mode: String = c.query_row("PRAGMA journal_mode = WAL", [], |r| r.get(0)).map_err(io_err)?;
            if !mode.eq_ignore_ascii_case("wal") {
                return Err(io_err(format!("SQLite refused WAL mode ({mode})")));
            }
            c.execute_batch(SCHEMA).map_err(io_err)?;
            c.execute_batch("BEGIN IMMEDIATE").map_err(io_err)?;
            // sub_of links first, so membership rows see the type family
            let mut n = Counts::default();
            for e in sub_of_first(&base) {
                insert(&c, e, &mut n).map_err(io_err)?;
                put(&c, COMMITS, &keys::ts(e.tx.start), EMPTY, "create").map_err(io_err)?;
            }
            flush_counts(&c, n).map_err(io_err)?;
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
                put_meta(&c, k, &v).map_err(io_err)?;
            }
            c.execute_batch("COMMIT").map_err(io_err)?;
            c.query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |_| Ok(())).map_err(io_err)?;
            // the last connection: closing checkpoints the log and removes it
            c.close().map_err(|(_, e)| io_err(e))?;
        }
        std::fs::File::open(&tmp).and_then(|f| f.sync_all()).map_err(io_err)?;
        // Publish the finished file under its name: a hard link fails if
        // another create won the race, and the temporary name goes away.
        match std::fs::hard_link(&tmp, path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                drop(lock);
                let _ = std::fs::remove_file(&tmp);
                return StoreInner::open_existing(path, clock, hash, opts, None);
            }
            Err(e) => return Err(io_err(e)),
        }
        // Where the lock is named by the path (`backend::lock_file`), the
        // temporary name's lock is not the database's.
        #[cfg(not(unix))]
        let lock = {
            let own = backend::lock(path).map_err(io_err)?.ok_or_else(|| OpenError::Locked { path: path.to_path_buf() })?;
            drop(lock);
            own
        };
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
        let (store, report, _) = StoreInner::open_locked(path, lock, clock, hash, opts, hook, false, true)?;
        Ok((store, report))
    }

    fn open_existing(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(StoreInner, OpenReport), OpenError> {
        StoreInner::open_existing_mode(path, clock, hash, opts, hook, false).map(|(s, r, _)| (s, r))
    }

    /// Open an existing database; with `upgrade`, an earlier base of this
    /// binary is accepted, and the number of base tables it has is returned.
    fn open_existing_mode(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>, upgrade: bool)
        -> Result<(StoreInner, OpenReport, usize), OpenError> {
        // the file signature, before the lock and before SQLite touches the file
        check_signature(path)?;
        let lock = backend::lock(path).map_err(io_err)?.ok_or_else(|| OpenError::Locked { path: path.to_path_buf() })?;
        StoreInner::open_locked(path, lock, clock, hash, opts, hook, upgrade, false)
    }

    /// With the lock held: read and check the header without writing, then
    /// open the writer connection. A `-wal` found at open (a clean close
    /// removes it) is a crash that SQLite recovers: the report says so.
    #[allow(clippy::too_many_arguments)]
    fn open_locked(path: &Path, lock: DbLock, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>, upgrade: bool,
        created: bool) -> Result<(StoreInner, OpenReport, usize), OpenError> {
        let wal = std::fs::metadata(wal_path(path)).ok().map(|m| m.len());
        let header = read_header_at(path, wal.unwrap_or(0) > 0)?.ok_or_else(|| OpenError::IncompleteCreate { path: path.to_path_buf() })?;
        let base_n = check_header(&header, path, hash, upgrade)?;
        let writer = connect_to(path, &hook).map_err(|e| OpenError::Corrupt(e.to_string()))?;
        let mode: String = writer.query_row("PRAGMA journal_mode = WAL", [], |r| r.get(0)).map_err(|e| OpenError::Corrupt(e.to_string()))?;
        if !mode.eq_ignore_ascii_case("wal") {
            return Err(io_err(format!("SQLite refused WAL mode ({mode})")));
        }
        let id = StoreId::from_raw(header.int("store_id")? as u64);
        let store = StoreInner {
            writer: Mutex::new(writer),
            pool: Mutex::new(Vec::new()),
            hook,
            path: path.to_path_buf(),
            clock,
            hash,
            id,
            slot: Slot::default(),
            signal: Mutex::new(None),
            runs: AtomicU64::new(0),
            shared: RwLock::new(Shared { last: header.int("last")?, last_checker: header.get("last_checker").map(str::to_string) }),
            registry: Arc::new(Registry::new(header.int("horizon")?)),
            poisoned: AtomicBool::new(false),
            touched: AtomicU64::new(0),
            opts,
            readers: Arc::new(AtomicU32::new(0)),
            last_run: Mutex::new(None),
            _lock: lock,
        };
        let set: u32 = header.get("index_set").and_then(|v| v.parse().ok()).unwrap_or(0);
        // a database without (readable) planner statistics gets them from a rebuild
        let rebuilt = set < INDEX_SET || COUNT_KEYS.iter().any(|k| header.get(k).and_then(|v| v.parse::<u64>().ok()).is_none());
        if rebuilt {
            store.rebuild_indexes_now().map_err(|e| OpenError::Io(e.to_string()))?;
        }
        Ok((store, OpenReport { created, rebuilt_indexes: rebuilt, recovered: !created && wal.is_some() }, base_n))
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
        if let Some(h) = &hook {
            h.opened();
        }
        if path.exists() {
            StoreInner::open_existing(path, clock, hash, opts, hook)
        } else {
            StoreInner::create(path, clock, hash, opts, hook)
        }
    }

    fn view_at(&self, asked: AsOf) -> Result<SqliteView<'_>, StoreError> {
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
                    let conn = self.reader()?;
                    return Ok(SqliteView { store: self, at, conn: Some(Mutex::new(conn)), broken: AtomicBool::new(false), _reg: reg });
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

/// A view: one reader connection in its own read transaction, and a
/// registration at its time. The read transaction pins the log from its read
/// mark, so a long-lived view defers the checkpoint, and with it the reuse
/// of freed space, rather than seeing it overwritten.
// @tg: implements:: [[openspec:persistence#Long-lived views defer reuse]]
pub struct SqliteView<'a> {
    store: &'a StoreInner,
    at: AsOf,
    /// Behind a lock, so that threads can share the view: the engine asks for a `Sync` one.
    /// Held for one read at a time, never while calling another method of the view.
    conn: Option<Mutex<Connection>>,
    /// A storage error was seen: the connection is closed, not pooled.
    broken: AtomicBool,
    _reg: Registration,
}

impl Drop for SqliteView<'_> {
    fn drop(&mut self) {
        if let Some(c) = self.conn.take() {
            let broken = self.broken.load(Ordering::SeqCst) || c.is_poisoned();
            self.store.release(c.into_inner().unwrap_or_else(|e| e.into_inner()), broken);
        }
    }
}

/// The write transaction: the store's writer slot and the pending delta.
pub struct SqliteTx<'a> {
    store: &'a StoreInner,
    _guard: SlotGuard<'a>,
    delta: Delta,
}

// @tg: implements:: [[openspec:persistence#Durable stores follow the store contract]]
impl Store for SqliteStore {
    type View<'a> = SqliteView<'a>;
    type Tx<'a> = SqliteTx<'a>;

    // @tg: implements:: [[openspec:store#Views are bounded by the compaction horizon]]
    // @tg: implements:: [[openspec:persistence#Open views are bounded]]
    fn view(&self, at: AsOf) -> Result<SqliteView<'_>, StoreError> {
        self.view_at(at)
    }

    fn write(&self) -> Result<SqliteTx<'_>, StoreError> {
        if self.poisoned.load(Ordering::SeqCst) {
            return Err(StoreError::Poisoned);
        }
        let guard = self.slot.acquire()?;
        Ok(SqliteTx { store: self, _guard: guard, delta: Vec::new() })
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
            .reader()
            .ok()
            .and_then(|c| {
                let n = read_count(&c, 0);
                self.release(c, false);
                n
            })
            .unwrap_or(0);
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
        let conn = self.reader()?;
        let after = opts.after.as_ref().map(|c| {
            let (t, k, i, s) = c.key();
            keys::by_tx(t, k, i, s)
        });
        let iter =
            HistoryIter { store: self, conn: Some(conn), broken: false, lo, hi, after, pattern: pat.clone(), buf: Vec::new(), done: false, failed: false };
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
        let _w = self.slot.acquire()?;
        self.compact_locked(h)
    }

    fn horizon(&self) -> Timestamp {
        self.registry.horizon()
    }
}

/// Move the free pages to the end of the file and cut them off
/// (`auto_vacuum = INCREMENTAL`); the pragma frees one page per row it yields.
fn vacuum(c: &Connection) -> Result<(), StoreError> {
    let e = |e| read_err("compact", e);
    let mut st = c.prepare_cached("PRAGMA incremental_vacuum").map_err(e)?;
    let mut rows = st.query([]).map_err(e)?;
    while rows.next().map_err(e)?.is_some() {}
    Ok(())
}

impl StoreInner {
    /// Compaction with the writer held (by `compact` or a policy run). The
    /// pages it frees go to SQLite's freelist, which later writes reuse; when
    /// no view or history scan is open, the same transaction also gives them
    /// back to the file, as redb's store compacts its file. A view that is
    /// open defers that to the next compaction
    /// (`openspec:persistence#Long-lived views defer reuse`).
    fn compact_locked(&self, h: Timestamp) -> Result<Compaction, StoreError> {
        let last = self.last_commit();
        if h > last {
            return Err(StoreError::FutureHorizon { asked: h, last });
        }
        self.registry.publish(h);
        let reached = self.registry.clamp(h);
        let r = self.write_txn("compact", |c| {
            let dead: Vec<Element> = all_versions(c)?.into_iter().filter(|e| !kernel::retained(reached, e)).collect();
            let mut n = Counts::default();
            for e in &dead {
                remove(c, e, &mut n)?;
            }
            flush_counts(c, n)?;
            c.execute("DELETE FROM commits WHERE k < ?1", [keys::ts(reached)]).map_err(|e| read_err("compact", e))?;
            put_meta(c, "horizon", &reached.to_string())?;
            if !dead.is_empty() && self.registry.idle() {
                vacuum(c)?;
            }
            Ok(dead.len() as u64)
        });
        match r {
            Ok(removed) => {
                self.registry.finish(Some(reached));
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
    conn: Option<Connection>,
    broken: bool,
    lo: Timestamp,
    hi: Timestamp,
    after: Option<Vec<u8>>,
    pattern: HistoryPattern,
    buf: Vec<Event>,
    done: bool,
    failed: bool,
}

impl Drop for HistoryIter<'_> {
    fn drop(&mut self) {
        if let Some(c) = self.conn.take() {
            self.store.release(c, self.broken);
        }
    }
}

impl HistoryIter<'_> {
    fn fill(&mut self) -> Result<(), StoreError> {
        let c = self.conn.as_ref().expect("the history scan's connection");
        let lo_key = keys::K::new().ts(self.lo).done();
        let (lo, strict) = match &self.after {
            Some(a) if a.as_slice() >= lo_key.as_slice() => (a.clone(), true),
            _ => (lo_key, false),
        };
        let hi_key = keys::K::new().ts(self.hi).done();
        let sql = if strict {
            "SELECT k FROM by_tx WHERE k > ?1 AND k < ?2 ORDER BY k LIMIT ?3"
        } else {
            "SELECT k FROM by_tx WHERE k >= ?1 AND k < ?2 ORDER BY k LIMIT ?3"
        };
        let e = |e| read_err("history", e);
        let entries: Vec<Vec<u8>> = {
            let mut st = c.prepare_cached(sql).map_err(e)?;
            let got = st.query_map(rusqlite::params![lo, hi_key, BATCH as i64], |r| r.get(0)).map_err(e)?.collect::<Result<_, _>>().map_err(e)?;
            got
        };
        self.store.touched.fetch_add(entries.len() as u64, Ordering::SeqCst);
        if entries.len() < BATCH {
            self.done = true;
        }
        if let Some(k) = entries.last() {
            self.after = Some(k.clone());
        }
        for k in entries {
            let (at, kind, id, start) = keys::read_by_tx(&k);
            let e = get_version(c, (id, start))?;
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
                self.broken = matches!(e, StoreError::Storage { .. });
                return Some(Err(e));
            }
        }
        self.buf.pop().map(Ok)
    }
}

/* ---------- the write transaction ---------- */

impl WriteTx for SqliteTx<'_> {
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
        let c = self.store.writer.lock().unwrap();
        Ok(versions_of(&c, id)?.into_iter().find(|e| e.live()))
    }
    /// Every stored version is retained: compaction removes what it does not retain.
    fn snapshot(&self) -> Result<Vec<Element>, StoreError> {
        let c = self.store.writer.lock().unwrap();
        all_versions(&c)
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
        s.write_txn("commit", |c| {
            for id in d.closes() {
                if let Some(mut e) = versions_of(c, *id)?.into_iter().find(|e| e.live()) {
                    e.tx.end = Some(tx);
                    put(c, VERSIONS, &keys::version(e.id, e.tx.start), &keys::record(&e), "commit")?;
                    put(c, BY_TX, &keys::by_tx(tx, EventKind::Retract, e.id, e.tx.start), EMPTY, "commit")?;
                }
            }
            let mut n = Counts::default();
            for e in sub_of_first(d.versions()) {
                insert(c, e, &mut n)?;
            }
            flush_counts(c, n)?;
            put(c, COMMITS, &keys::ts(tx), EMPTY, "commit")?;
            put_meta(c, "last", &tx.to_string())?;
            put_meta(c, "last_checker", &checker)?;
            Ok(())
        })?;
        let mut sh = s.shared.write().unwrap();
        sh.last = tx;
        sh.last_checker = Some(checker);
        drop(sh);
        s.signal_commit();
        Ok(())
    }
}

/* ---------- views and scans ---------- */

impl SqliteView<'_> {
    fn touch(&self, n: usize) {
        self.store.touched.fetch_add(n as u64, Ordering::SeqCst);
    }
    fn c(&self) -> MutexGuard<'_, Connection> {
        self.conn.as_ref().expect("the view's connection").lock().unwrap()
    }
    /// Note a storage error: the connection is not pooled again.
    fn mark<T>(&self, r: Result<T, StoreError>) -> Result<T, StoreError> {
        if let Err(StoreError::Storage { .. }) = &r {
            self.broken.store(true, Ordering::SeqCst);
        }
        r
    }

    /// Types that are `t` or descend from it, among visible `sub_of` links.
    fn subtypes(&self, t: Id) -> Result<HashSet<Id>, StoreError> {
        let mut seen: HashSet<Id> = [t].into();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            let prefix = keys::K::new().term(&Term::Ref(x)).id(p::SUB_OF).done();
            let rows = self.mark(rows(&self.c(), OPS, &prefix, None, usize::MAX))?;
            self.touch(rows.len());
            for (k, _) in rows {
                let n = k.len();
                let sub = keys::read_id(&k[n - 2 * keys::ID - keys::TS..]);
                let v = self.mark(get_version(&self.c(), keys::tail(&k)))?;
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
        let rows = self.mark(rows(&self.c(), MEMBERS, &keys::members_of(m, e.id), None, usize::MAX))?;
        self.touch(rows.len());
        for (k, _) in rows {
            let l = self.mark(get_version(&self.c(), keys::tail(&k)))?;
            if memb.contains(&l.ty) && self.at.visible(&l) && l.subject() == Some(m) && l.object_ref() == Some(e.id) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A planner statistic as of this view's snapshot (0 if it cannot be read).
    fn count_of(&self, slot: usize) -> u64 {
        read_count(&self.c(), slot).unwrap_or(0)
    }

    /// The entries of an offered source, counted up to `cap`.
    fn count(&self, o: &Offer, cap: u64) -> Result<u64, StoreError> {
        let mut n = 0;
        for prefix in &o.counted {
            if n >= cap {
                break;
            }
            n += self.mark(count_up_to(&self.c(), o.source.table, prefix, cap - n))?;
        }
        Ok(n)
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
        let mut offers: Vec<Offer> = Vec::new();
        let mut offer = |table: &'static str, counted: Vec<Vec<u8>>, prefixes: Vec<Vec<u8>>, members: bool| {
            offers.push(Offer { counted, source: Source { table, prefixes, members, primary: false } })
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
        // An index never holds more entries than there are versions, so the
        // primary table is needed only when the pattern constrains no index.
        match least(offers, |o, cap| self.count(o, cap))? {
            Some(b) => Ok(b),
            None => Ok((Source { table: VERSIONS, prefixes: vec![vec![]], members: false, primary: true }, self.count_of(0))),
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

/// The index a streaming scan reads: one or more key prefixes of a table.
#[derive(Clone)]
struct Source {
    table: &'static str,
    prefixes: Vec<Vec<u8>>,
    /// A `members` scan: rows name members, whose versions are the candidates.
    members: bool,
    /// The primary `versions` table: rows are the records themselves.
    primary: bool,
}

/// An index a scan could read, and the prefixes whose entries count for it.
struct Offer {
    counted: Vec<Vec<u8>>,
    source: Source,
}

/// The cap a count starts with when a scan chooses its index.
const FIRST_CAP: u64 = 64;

/// The first source with the fewest entries, and that number. The sources are
/// counted under a cap that grows until one of them is below it, so choosing
/// costs in proportion to the smallest source, not to the largest.
// @tg: implements:: [[decisions#A scan counts its indexes under a growing cap]]
fn least(mut offers: Vec<Offer>, count: impl Fn(&Offer, u64) -> Result<u64, StoreError>) -> Result<Option<(Source, u64)>, StoreError> {
    if offers.is_empty() {
        return Ok(None);
    }
    let mut cap = FIRST_CAP;
    loop {
        let mut best: Option<(usize, u64)> = None;
        for (i, o) in offers.iter().enumerate() {
            let n = count(o, cap)?;
            if n < cap && best.is_none_or(|b| n < b.1) {
                best = Some((i, n));
            }
        }
        if let Some((i, n)) = best {
            return Ok(Some((offers.swap_remove(i).source, n)));
        }
        cap = cap.saturating_mul(8);
    }
}

/// A streaming scan: batches of 64 index entries from the view's read transaction.
struct ScanIter<'a> {
    view: &'a SqliteView<'a>,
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
        let c = self.view.c();
        let mut cands: Vec<Element> = Vec::new();
        let mut read = 0;
        while read < BATCH && self.idx < self.source.prefixes.len() {
            let want = BATCH - read;
            let rows = rows(&c, self.source.table, &self.source.prefixes[self.idx], self.after.as_deref(), want)?;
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
                        let r = get_version(&c, row)?;
                        self.view.at.visible(&r) && self.memb.as_ref().unwrap().contains(&r.ty)
                    };
                    if counts && self.seen.insert(member) {
                        let vs = versions_of(&c, member)?;
                        self.view.touch(vs.len());
                        cands.extend(vs);
                    }
                } else if self.source.primary {
                    cands.push(keys::read_record(keys::tail(&k), &v)?);
                } else {
                    cands.push(get_version(&c, keys::tail(&k))?);
                }
            }
        }
        // `accepts` reads through the view, which takes the lock again
        drop(c);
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
                return Some(self.view.mark(Err(e)));
            }
        }
        self.buf.pop().map(Ok)
    }
}

// @tg: implements:: [[openspec:store#Planner statistics]]
// @tg: implements:: [[openspec:store#Estimates bound scans]]
impl Stats for SqliteView<'_> {
    /// From `meta` on the view's connection: its own snapshot's count.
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

impl ReadView for SqliteView<'_> {
    fn as_of(&self) -> AsOf {
        self.at
    }

    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        let vs = self.mark(versions_of(&self.c(), id))?;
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

/* ---------- the writer slot (ADR 0026, design D11) ---------- */

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum SlotState {
    #[default]
    Free,
    /// A write transaction or an explicit compaction.
    Held,
    /// A policy run's batch.
    Policy,
}

/// The one writer slot: free, held by a write transaction or explicit
/// compaction, or held by a policy run. A request meets `WriteBusy` only
/// while a user holds it; while a policy batch holds it, it waits.
#[derive(Default)]
struct Slot {
    state: Mutex<SlotState>,
    freed: Condvar,
    waiting: AtomicU32,
}

/// The slot, held until dropped.
pub struct SlotGuard<'a>(&'a Slot);

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        *self.0.state.lock().unwrap() = SlotState::Free;
        self.0.freed.notify_all();
    }
}

impl Slot {
    /// For a write transaction or an explicit compaction.
    // @tg: implements:: [[openspec:persistence#Policy compaction yields to the writer]]
    fn acquire(&self) -> Result<SlotGuard<'_>, StoreError> {
        let mut g = self.state.lock().unwrap();
        if *g == SlotState::Policy {
            self.waiting.fetch_add(1, Ordering::SeqCst);
            while *g == SlotState::Policy {
                g = self.freed.wait(g).unwrap();
            }
            self.waiting.fetch_sub(1, Ordering::SeqCst);
        }
        if *g != SlotState::Free {
            return Err(StoreError::WriteBusy);
        }
        *g = SlotState::Held;
        Ok(SlotGuard(self))
    }
    /// For a policy run: only if free, so a run never makes a writer wait at its start.
    fn try_policy(&self) -> Option<SlotGuard<'_>> {
        let mut g = self.state.lock().unwrap();
        if *g != SlotState::Free {
            return None;
        }
        *g = SlotState::Policy;
        Some(SlotGuard(self))
    }
    /// Between batches: hand the slot to waiting writers, then take it back
    /// once they are done.
    fn hand_over<'a>(&'a self, held: SlotGuard<'a>) -> SlotGuard<'a> {
        if self.waiting.load(Ordering::SeqCst) == 0 {
            return held;
        }
        drop(held);
        let mut g = self.state.lock().unwrap();
        while *g != SlotState::Free || self.waiting.load(Ordering::SeqCst) > 0 {
            g = self.freed.wait_timeout(g, std::time::Duration::from_millis(5)).unwrap().0;
        }
        *g = SlotState::Policy;
        SlotGuard(self)
    }
}

/* ---------- retention (design D11) ---------- */

impl StoreInner {
    /// The newest `n` commit times at or after the horizon, newest first.
    fn commit_times(&self, n: usize) -> Result<Vec<Timestamp>, StoreError> {
        let c = self.writer.lock().unwrap();
        let h = self.horizon();
        let e = |e| read_err("retention", e);
        let mut st = c.prepare_cached("SELECT k FROM commits ORDER BY k DESC").map_err(e)?;
        let mut rows = st.query([]).map_err(e)?;
        let mut out = Vec::new();
        while let Some(r) = rows.next().map_err(e)? {
            let k: Vec<u8> = r.get(0).map_err(e)?;
            let at = keys::read_ts(&k);
            if at < h || out.len() >= n {
                break;
            }
            out.push(at);
        }
        Ok(out)
    }

    /// The greatest horizon at most `target` whose compaction removes at most
    /// `batch` versions: the retract entries of `by_tx` are exactly the
    /// transaction ends of the closed versions still stored.
    fn batch_horizon(&self, target: Timestamp, batch: u32) -> Result<Timestamp, StoreError> {
        let c = self.writer.lock().unwrap();
        let e = |e| read_err("retention", e);
        let mut st = c.prepare_cached("SELECT k FROM by_tx WHERE k < ?1 ORDER BY k").map_err(e)?;
        let mut rows = st.query([keys::ts(target)]).map_err(e)?;
        let batch = batch.max(1) as usize;
        let mut ends: Vec<Timestamp> = Vec::new();
        while let Some(r) = rows.next().map_err(e)? {
            let k: Vec<u8> = r.get(0).map_err(e)?;
            let (at, kind, _, _) = keys::read_by_tx(&k);
            if at >= target {
                break;
            }
            if kind != EventKind::Retract {
                continue;
            }
            if ends.len() <= batch {
                ends.push(at);
                // the (batch+1)-th end: compaction to it removes the ends before it
                if ends.len() == batch + 1 && ends[0] < at {
                    return Ok(at);
                }
            } else if at > ends[batch] {
                // the first batch+1 ends share one time: the next later time is the least step
                return Ok(at);
            }
        }
        Ok(target)
    }

    /// One policy run (design D11): skipped when the clock is far ahead or a
    /// writer holds the slot; else batches of compaction to rising horizons
    /// up to the target, handing the slot to waiting writers between them.
    // @tg: implements:: [[openspec:persistence#Retention policy]]
    // @tg: implements:: [[openspec:persistence#Policy runs are batched]]
    // @tg: implements:: [[openspec:persistence#Policy runs are idempotent and survive crashes]]
    // @tg: implements:: [[openspec:persistence#Clock far ahead skips the run]]
    fn retention_run(&self) -> RetentionRun {
        let policy = self.opts.retention.clone();
        let now = self.clock.now();
        let last = self.last_commit();
        let horizon = self.horizon();
        let skip = |outcome| RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome };
        // the clock check comes first, for every policy (`Db.retain`)
        let run = if clock_ahead(&policy, now, last) {
            skip(RetentionOutcome::ClockAhead)
        } else if policy.keeps_all() {
            skip(RetentionOutcome::Compacted)
        } else if let Some(mut slot) = self.slot.try_policy() {
            let n = policy.keep_commits.map(|n| n as usize).unwrap_or(0);
            match self.commit_times(n).map(|ts| retention_target(&policy, now, last, &ts)) {
                Err(e) => RetentionRun { clock: now, target: horizon, horizon, removed: 0, outcome: RetentionOutcome::Failed(e) },
                Ok(target) => {
                    let mut run = RetentionRun { clock: now, target, horizon, removed: 0, outcome: RetentionOutcome::Compacted };
                    loop {
                        let step = match self.batch_horizon(target, policy.batch_versions) {
                            Ok(h) => h.max(self.horizon()).min(target),
                            Err(e) => {
                                run.outcome = RetentionOutcome::Failed(e);
                                break;
                            }
                        };
                        let r = if self.poisoned.load(Ordering::SeqCst) { Err(StoreError::Poisoned) } else { self.compact_locked(step) };
                        match r {
                            Err(e) => {
                                run.outcome = RetentionOutcome::Failed(e);
                                break;
                            }
                            Ok(c) => {
                                run.removed += c.removed;
                                run.horizon = c.horizon;
                                if c.horizon < step {
                                    run.outcome = RetentionOutcome::HeldBackByView;
                                    break;
                                }
                                if c.horizon >= target {
                                    break;
                                }
                            }
                        }
                        slot = self.slot.hand_over(slot);
                    }
                    run
                }
            }
        } else {
            skip(RetentionOutcome::SkippedWriterOpen)
        };
        *self.last_run.lock().unwrap() = Some(run.clone());
        self.runs.fetch_add(1, Ordering::SeqCst);
        run
    }

    /// Wake the policy thread after a durable commit; a burst coalesces.
    fn signal_commit(&self) {
        if let Some(tx) = self.signal.lock().unwrap().as_ref() {
            let _ = tx.try_send(());
        }
    }
}

/* ---------- the store and its policy thread ---------- */

/// A durable store in one SQLite database file.
// @tg: implements:: [[openspec:persistence#SQLite store]]
pub struct SqliteStore {
    inner: Arc<StoreInner>,
    policy: Option<(Arc<AtomicBool>, std::thread::JoinHandle<()>)>,
}

impl std::fmt::Debug for SqliteStore {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner.fmt(f)
    }
}

impl std::ops::Deref for SqliteStore {
    type Target = StoreInner;
    fn deref(&self) -> &StoreInner {
        &self.inner
    }
}

impl SqliteStore {
    /// Open with a fault hook in the storage layer (the fault layer of task 8.2).
    pub fn open_with_hook(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions, hook: Option<Arc<dyn FaultHook>>)
        -> Result<(SqliteStore, OpenReport), OpenError> {
        let (inner, report) = StoreInner::open_inner(path, clock, hash, opts, hook)?;
        let inner = Arc::new(inner);
        let policy = (!inner.opts.retention.keeps_all()).then(|| SqliteStore::start_policy(&inner));
        Ok((SqliteStore { inner, policy }, report))
    }

    /// The policy thread: a run after each commit's signal, and one every
    /// `check_every` of the store's `Timer`, never of its clock.
    // @tg: implements:: [[openspec:persistence#Policy compaction runs in the background]]
    fn start_policy(inner: &Arc<StoreInner>) -> (Arc<AtomicBool>, std::thread::JoinHandle<()>) {
        let (tx, rx) = std::sync::mpsc::sync_channel::<()>(1);
        *inner.signal.lock().unwrap() = Some(tx);
        let stop = Arc::new(AtomicBool::new(false));
        let (s2, i2) = (stop.clone(), inner.clone());
        // the interval counts from open, not from when the thread gets to run
        let opened = inner.opts.timer.now();
        let h = std::thread::Builder::new()
            .name("metastrudel-retention".into())
            .spawn(move || {
                let every = i2.opts.retention.check_every;
                let mut last_check = opened;
                while !s2.load(Ordering::SeqCst) {
                    let woke = rx.recv_timeout(std::time::Duration::from_millis(5)).is_ok();
                    let due = i2.opts.timer.now().saturating_duration_since(last_check) >= every;
                    if !(woke || due) {
                        continue;
                    }
                    if due {
                        last_check = i2.opts.timer.now();
                    }
                    let run = i2.retention_run();
                    let stop_now = matches!(
                        run.outcome,
                        RetentionOutcome::Failed(StoreError::Poisoned)
                            | RetentionOutcome::Failed(StoreError::Storage { applied: Applied::Unknown, .. })
                    );
                    if stop_now {
                        break;
                    }
                }
            })
            .expect("the retention thread starts");
        (stop, h)
    }

    fn stop_policy(&mut self) {
        if let Some((stop, h)) = self.policy.take() {
            stop.store(true, Ordering::SeqCst);
            *self.inner.signal.lock().unwrap() = None;
            let _ = h.join();
        }
    }
}

impl Drop for SqliteStore {
    fn drop(&mut self) {
        self.stop_policy();
    }
}

impl OpenDurable for SqliteStore {
    // @tg: implements:: [[openspec:persistence#Opening a database]]
    // @tg: implements:: [[openspec:persistence#Open cost does not grow with the database]]
    // @tg: implements:: [[openspec:persistence#One process per database]]
    // @tg: implements:: [[openspec:persistence#Creating a database is atomic]]
    // @tg: implements:: [[openspec:persistence#Refusal leaves the files unchanged]]
    // @tg: implements:: [[openspec:persistence#Close and reopen preserve the store]]
    fn open_with(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions) -> Result<(Self, OpenReport), OpenError> {
        SqliteStore::open_with_hook(path, clock, hash, opts, None)
    }

    // @tg: implements:: [[openspec:persistence#Retention target]]
    fn apply_retention(&self) -> Result<RetentionRun, StoreError> {
        let run = self.inner.retention_run();
        match run.outcome {
            RetentionOutcome::Failed(e) => Err(e),
            _ => Ok(run),
        }
    }

    // @tg: implements:: [[openspec:persistence#Retention is reported]]
    fn retention_status(&self) -> RetentionStatus {
        RetentionStatus {
            policy: self.opts.retention.clone(),
            horizon: self.horizon(),
            last_run: self.last_run.lock().unwrap().clone(),
            runs: self.runs.load(Ordering::SeqCst),
        }
    }

    fn last_checker(&self) -> Option<String> {
        self.shared.read().unwrap().last_checker.clone()
    }

    /// Stop the policy (a run in progress finishes first), then close the
    /// connections, the last of which checkpoints and removes the log, and
    /// release the lock.
    fn close(mut self) -> Result<(), StoreError> {
        self.stop_policy();
        Ok(())
    }

    // @tg: implements:: [[openspec:persistence#Explicit base upgrade]]
    fn upgrade_base(path: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<OpenReport, OpenError> {
        let (s, report, base_n) = SqliteStore::open_closed(path, clock, hash, true)?;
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
        s.write_txn("upgrade", |c| {
            let mut n = Counts::default();
            for e in &missing {
                insert(c, e, &mut n)?;
            }
            flush_counts(c, n)?;
            put(c, COMMITS, &keys::ts(tx), EMPTY, "upgrade")?;
            put_meta(c, "last", &tx.to_string())?;
            put_meta(c, "base", &base)
        })
        .map_err(|e| OpenError::Io(format!("the upgrade commit: {e}")))?;
        Ok(report)
    }

    // @tg: implements:: [[openspec:persistence#Offline verification]]
    fn verify(path: &Path, hash: HashFn) -> Result<VerifyReport, OpenError> {
        let (s, _, _) = SqliteStore::open_closed(path, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, false)?;
        let io = |e: StoreError| OpenError::Io(e.to_string());
        let c = s.writer.lock().unwrap();
        let mut problems = Vec::new();
        let mut all = Vec::new();
        for (k, v) in rows(&c, VERSIONS, &[], None, usize::MAX).map_err(io)? {
            match keys::read_record(keys::tail(&k), &v) {
                Ok(e) => all.push(e),
                Err(e) => problems.push(format!("record: {e}")),
            }
        }
        let want: HashSet<(&str, Vec<u8>)> = derived_entries(&all, s.horizon()).into_iter().collect();
        for name in DERIVED {
            let have: HashSet<Vec<u8>> = all_keys(&c, name).map_err(io)?.into_iter().collect();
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
        let (s, _, _) = SqliteStore::open_closed(path, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, false)?;
        s.rebuild_indexes_now().map_err(|e| OpenError::Io(e.to_string()))
    }

    // @tg: implements:: [[openspec:persistence#Offline recovery]]
    fn export_retained(path: &Path, hash: HashFn, out: &Path) -> Result<ExportReport, OpenError> {
        if out.exists() {
            return Err(OpenError::Io(format!("{}: the export target exists", out.display())));
        }
        let (src, _, _) = SqliteStore::open_closed(path, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, false)?;
        let io = |e: StoreError| OpenError::Io(e.to_string());
        let horizon = src.horizon();
        let mut keep = Vec::new();
        let mut report = ExportReport::default();
        let header = {
            let c = src.writer.lock().unwrap();
            for (k, v) in rows(&c, VERSIONS, &[], None, usize::MAX).map_err(io)? {
                let key = keys::tail(&k);
                match keys::read_record(key, &v) {
                    Ok(e) if kernel::retained(horizon, &e) => keep.push((k, v)),
                    Ok(_) => {}
                    Err(_) => report.skipped.push(key),
                }
            }
            read_header(&c, path)?.unwrap_or(Header { fields: BTreeMap::new() })
        };
        // a new database, created atomically, then its contents replaced in one transaction
        let (dst, _) = StoreInner::create(out, Arc::new(FixedClock(MIN_TIMESTAMP)), hash, OpenOptions::default(), None)?;
        dst.write_txn("export", |c| {
            c.execute_batch("DELETE FROM versions; DELETE FROM meta;").map_err(|e| read_err("export", e))?;
            for (k, v) in &keep {
                put(c, VERSIONS, k, v, "export")?;
            }
            for (k, v) in &header.fields {
                put_meta(c, k, v)?;
            }
            Ok(())
        })
        .map_err(io)?;
        // the derived tables follow the exported horizon
        dst.registry.finish(Some(horizon));
        dst.rebuild_indexes_now().map_err(io)?;
        report.copied = keep.len() as u64;
        Ok(report)
    }
}

impl SqliteStore {
    /// Open a database that must exist, with no policy thread, for an offline operation.
    fn open_closed(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, upgrade: bool) -> Result<(SqliteStore, OpenReport, usize), OpenError> {
        if !path.is_file() {
            return Err(OpenError::Io(format!("{}: no database", path.display())));
        }
        let (inner, report, n) = StoreInner::open_existing_mode(path, clock, hash, OpenOptions::default(), None, upgrade)?;
        Ok((SqliteStore { inner: Arc::new(inner), policy: None }, report, n))
    }
}

/// The content hash of a database's header (`blake3` unless written otherwise).
pub fn default_hash() -> HashFn {
    blake3
}
