//! The header of a durable database (design D5, ADR 0059): what a binary writes
//! and supports, and the check that comes before any write.

use crate::{hash_name, hex};
use metastrudel_core::identity::HashFn;
use metastrudel_core::store::durable::OpenError;
use metastrudel_core::{Clock, StoreId, Timestamp};
use std::collections::BTreeMap;
use std::path::Path;

/// Header fields this binary writes and supports (design D5, ADR 0059).
pub const MAGIC: &str = "metastrudel";
pub const FORMAT: &str = "1";
pub const STORAGE: &str = "0x01";
pub const IDENTITY: &str = "metastrudel/v1";
/// 2: `members` holds the Links of a Membership subtype made in the same
/// commit as its `sub_of` Link; a database of set 1 may miss them.
pub const INDEX_SET: u32 = 2;

/// The redb file signature.
pub const REDB_MAGIC: [u8; 9] = [b'r', b'e', b'd', b'b', 0x1A, 0x0A, 0xA9, 0x0D, 0x0A];
pub const SQLITE_MAGIC: &[u8; 16] = b"SQLite format 3\0";

/// The fields of `meta`.
#[derive(Clone, Debug)]
pub struct Header {
    pub fields: BTreeMap<String, String>,
}

impl Header {
    pub fn get(&self, k: &str) -> Option<&str> {
        self.fields.get(k).map(String::as_str)
    }
    pub fn int(&self, k: &str) -> Result<i64, OpenError> {
        self.get(k).and_then(|v| v.parse().ok()).ok_or_else(|| OpenError::Corrupt(format!("header field {k}")))
    }
}

/// Check a header field by field (design D5, D14); nothing is written before this passes.
// @tg: implements:: [[openspec:persistence#On-disk format header]]
// @tg: implements:: [[openspec:persistence#Incompatible databases are refused]]
// @tg: implements:: [[openspec:persistence#Base version is checked on open]]
pub fn check_header(h: &Header, path: &Path, kind: &str, hash: HashFn, upgrade: bool) -> Result<usize, OpenError> {
    if h.get("magic").is_none() || h.get("store_id").is_none() {
        return Err(OpenError::IncompleteCreate { path: path.to_path_buf() });
    }
    let want = [
        ("magic", MAGIC.to_string()),
        ("kind", kind.to_string()),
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

/// The identity of a new database: 62 random bits, above any value of the
/// per-process counter of `StoreId::fresh`, so that databases made by
/// different processes, and in-memory stores, differ (ADR 0080). It fits the
/// header's signed integer.
// @tg: implements:: [[openspec:persistence#Store identities are drawn at random]]
// @tg: implements:: [[decisions#A database draws its identity at random]]
pub fn new_store_id() -> StoreId {
    use std::hash::{BuildHasher, Hasher};
    // `RandomState` is keyed from the operating system's random source
    let mut h = std::collections::hash_map::RandomState::new().build_hasher();
    h.write_u32(std::process::id());
    h.write_u128(std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos()));
    StoreId::from_raw((h.finish() >> 2) | (1 << 62))
}

/// A clock for the offline operations, which commit nothing at a chosen time.
pub struct FixedClock(pub Timestamp);

impl Clock for FixedClock {
    fn now(&self) -> Timestamp {
        self.0
    }
}
