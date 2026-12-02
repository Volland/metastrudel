//! The rule-table cache of the FastChecker (add-typing design D9,
//! [[tg.md/adr/0080-checker-lifetime-per-store]]).
//!
//! The cache holds decoded Signatures by Signature, rule tables by closed
//! Context and the `≤` reach sets of the type order, all as of the commit its
//! tag `(store, t)` names. It records the pending check, `(store, base,
//! affected)` of the last `check_delta`.
//!
//! - On `check_delta`, a view whose `(store_id, last_commit)` differs from the
//!   tag clears the cache and retags it; a view whose last commit was not made
//!   by `fast` is fully checked and clears it too. Entries of the affected
//!   Signatures and Contexts are computed from the post-delta view and not
//!   stored ([`crate::sig::Policy`]).
//! - On `committed(notice)`, a notice that matches the pending check (same
//!   store, same base, equal to the tag) evicts the pending affected entries,
//!   and the type order if a `sub_of` or `refines` Link was touched; any other
//!   notice clears the cache. Either way the tag becomes `(notice.store,
//!   notice.result.tx)` and the pending check is dropped.

use crate::sig::{Sig, Table};
use metastrudel_core::store::{CommitNotice, StoreId};
use metastrudel_core::{Id, Timestamp};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// The tag of a cache: the store and the transaction time of the last commit
/// it reflects (`None` on a fresh store).
pub type Tag = (StoreId, Option<Timestamp>);

/// The last check the cache took part in.
#[derive(Clone, Debug)]
pub(crate) struct Pending {
    pub store: StoreId,
    pub base: Option<Timestamp>,
    /// The affected set, or `None` after a full check.
    pub affected: Option<Vec<Id>>,
    pub order_touched: bool,
}

/// The rule-table cache (design D9).
#[derive(Default)]
pub struct RuleCache {
    tag: Option<Tag>,
    pub(crate) sigs: HashMap<Id, Arc<Sig>>,
    pub(crate) tables: HashMap<Id, Arc<Table>>,
    pub(crate) order: HashMap<Id, Arc<HashSet<Id>>>,
    pub(crate) pending: Option<Pending>,
    clears: u64,
    evictions: u64,
}

/// What a cache holds, for tests.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CacheInfo {
    pub tag: Option<Tag>,
    /// Signatures with a cached view, sorted.
    pub sigs: Vec<Id>,
    /// Closed Contexts with a cached rule table, sorted.
    pub tables: Vec<Id>,
    /// Types with a cached `≤` reach set.
    pub order: usize,
    /// How many times the cache was cleared.
    pub clears: u64,
    /// How many notices evicted only the affected entries.
    pub evictions: u64,
}

// @tg: implements:: [[openspec:typing#Rule table cache]]
// @tg: implements:: [[decisions#Rule-table cache]]
impl RuleCache {
    /// The tag, if the cache has one.
    pub fn tag(&self) -> Option<Tag> {
        self.tag
    }

    /// Start a check on a view of `store` whose last commit is `base`: a
    /// different tag means a commit the cache was not told about.
    pub fn begin(&mut self, store: StoreId, base: Option<Timestamp>) {
        if self.tag != Some((store, base)) {
            self.clear();
            self.tag = Some((store, base));
        }
    }

    /// Drop every entry (the tag is kept).
    pub fn clear(&mut self) {
        self.sigs.clear();
        self.tables.clear();
        self.order.clear();
        self.clears += 1;
    }

    /// A commit was applied: evict what the pending check affected if the
    /// notice matches it, clear otherwise, and retag.
    pub fn committed(&mut self, notice: &CommitNotice) {
        match self.pending.take() {
            Some(Pending {
                store,
                base,
                affected: Some(aff),
                order_touched,
            }) if store == notice.store
                && base == notice.base
                && self.tag == Some((store, base)) =>
            {
                for x in &aff {
                    self.sigs.remove(x);
                    self.tables.remove(x);
                }
                if order_touched {
                    self.order.clear();
                }
                self.evictions += 1;
            }
            _ => self.clear(),
        }
        self.tag = Some((notice.store, Some(notice.result.tx)));
    }

    pub fn info(&self) -> CacheInfo {
        let mut sigs: Vec<Id> = self.sigs.keys().copied().collect();
        sigs.sort();
        let mut tables: Vec<Id> = self.tables.keys().copied().collect();
        tables.sort();
        CacheInfo {
            tag: self.tag,
            sigs,
            tables,
            order: self.order.len(),
            clears: self.clears,
            evictions: self.evictions,
        }
    }
}
