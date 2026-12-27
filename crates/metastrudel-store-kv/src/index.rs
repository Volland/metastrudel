//! The derived tables (design D5): the entries the primary records call for,
//! the planner's counts, and how a scan chooses its index.

use crate::keys;
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use std::collections::HashSet;

/// The table a [`VersionsBy`] is looked up in, and the prefix of its keys.
pub fn lookup(key: VersionsBy) -> (&'static str, Vec<u8>) {
    match key {
        VersionsBy::Id(x) => ("versions", keys::id(x).to_vec()),
        VersionsBy::Subject(x) => ("spo", keys::id(x).to_vec()),
        VersionsBy::Object(x) => ("ops", keys::K::new().term(&Term::Ref(x)).done()),
        VersionsBy::Type(x) => ("by_type", keys::id(x).to_vec()),
        VersionsBy::Home(x) => ("by_home", keys::id(x).to_vec()),
    }
}

/// Index entries read per batch of a streaming scan.
pub const BATCH: usize = 64;

/// The versions of a commit in the order their index entries are made:
/// `sub_of` Links first, so that a Link of a Membership subtype made in the
/// same commit finds its type in the family and gets its `members` row.
// @tg: implements:: [[decisions#The member index sees types made in the same commit]]
pub fn sub_of_first(vs: &[Element]) -> impl Iterator<Item = &Element> {
    let (subs, rest): (Vec<&Element>, Vec<&Element>) = vs.iter().partition(|e| e.ty == p::SUB_OF);
    subs.into_iter().chain(rest)
}

/// The `meta` fields holding the planner statistics: the number of stored
/// versions, then the number of distinct values of each index key, in
/// `IndexKey` order (id, subject, object, home, type, member).
pub const COUNT_KEYS: [&str; 7] = ["count.versions", "count.id", "count.subject", "count.object", "count.home", "count.type", "count.member"];

/// The slot of `COUNT_KEYS` that holds the distinct values of `k`.
pub fn count_slot(k: IndexKey) -> usize {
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
pub struct Counts(pub [i64; 7]);

/// The prefix of an index key that is its key value: an id of `width`
/// bytes, or (`None`, in `ops`) a term with a u32 length prefix.
pub fn key_value(k: &[u8], width: Option<usize>) -> &[u8] {
    let w = width.unwrap_or_else(|| 4 + u32::from_be_bytes(k[..4].try_into().unwrap()) as usize);
    &k[..w]
}

/// Every entry of the derived tables (design D5) that the primary records
/// `all` call for, with horizon `h`: the single source of `rebuild` and `verify`.
pub fn derived_entries(all: &[Element], h: Timestamp) -> Vec<(&'static str, Vec<u8>)> {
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
        out.push(("by_home", keys::by_home(e.home, e.ty, i, s)));
        out.push(("by_type", keys::by_type(e.ty, i, s)));
        out.push(("members", keys::members(e.home, i, i, s)));
        out.push(("by_tx", keys::by_tx(s, EventKind::Assert, i, s)));
        if s >= h {
            out.push(("commits", keys::ts(s).to_vec()));
        }
        if let Some(end) = e.tx.end {
            out.push(("by_tx", keys::by_tx(end, EventKind::Retract, i, s)));
            if end >= h {
                out.push(("commits", keys::ts(end).to_vec()));
            }
        }
        if let Some((sub, o)) = &e.link {
            out.push(("spo", keys::spo(*sub, e.ty, i, s)));
            out.push(("ops", keys::ops(o, e.ty, *sub, i, s)));
            if let Term::Ref(x) = o {
                if membership(e.ty) {
                    out.push(("members", keys::members(*sub, *x, i, s)));
                }
            }
        }
    }
    out
}

/// The index a streaming scan reads: one or more key prefixes of a table.
#[derive(Clone)]
pub struct ScanSource<T> {
    pub table: T,
    pub prefixes: Vec<Vec<u8>>,
    /// A `members` scan: rows name members, whose versions are the candidates.
    pub members: bool,
    /// The primary `versions` table: rows are the records themselves.
    pub primary: bool,
}

/// An index a scan could read, and the prefixes whose entries count for it.
pub struct Offer<T> {
    pub counted: Vec<Vec<u8>>,
    pub source: ScanSource<T>,
}

/// The cap a count starts with when a scan chooses its index.
const FIRST_CAP: u64 = 64;

/// The first source with the fewest entries, and that number. The sources are
/// counted under a cap that grows until one of them is below it, so choosing
/// costs in proportion to the smallest source, not to the largest.
// @tg: implements:: [[decisions#A scan counts its indexes under a growing cap]]
pub fn least<T>(mut offers: Vec<Offer<T>>, count: impl Fn(&Offer<T>, u64) -> Result<u64, StoreError>) -> Result<Option<(ScanSource<T>, u64)>, StoreError> {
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
