//! The in-memory store with a FastChecker registered, as a vector replay
//! [`Target`] that also answers the format 2 typing queries, shared by the
//! typing vector replay and the typing differential tests.
//!
//! The typing answers follow `lean/Metastrudel/Json.lean`: `affected` is
//! `Typing.affected` of the candidate of committing the delta now (or `null`
//! when the kernel rejects it), and a `typed` query is `typedAnswer` (the
//! carrier is the Ref's id, or the Context for a Value) on the live set.
#![allow(dead_code)]

use metastrudel_core::kernel::{self, live_set, Delta, Present};
use metastrudel_core::*;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::*;
use metastrudel_store_mem::MemStore;
use metastrudel_types::{affected, holds_all, typed, Cv, FastChecker, Ps};

/// The in-memory store with the FastChecker, answering the typing queries.
pub struct Typing {
    pub h: Harness<MemStore>,
}

impl Typing {
    pub fn new(hash: metastrudel_core::identity::HashFn) -> Typing {
        Typing::with(hash, FastChecker::new())
    }
    /// With the given FastChecker (cached or uncached).
    pub fn with(hash: metastrudel_core::identity::HashFn, f: FastChecker) -> Typing {
        Typing {
            h: Harness::new(&|clock| MemStore::open(clock, hash)).with_checker(Box::new(f)),
        }
    }
    fn graph(&self) -> Vec<Element> {
        self.h.store.write().expect("writer free").snapshot().unwrap()
    }
}

impl Target for Typing {
    fn commit(
        &mut self,
        d: &Delta,
        clock: Timestamp,
        checker: &str,
    ) -> Result<CommitResult, Vec<Violation>> {
        self.h.commit_named(d, clock, checker)
    }
    fn last(&self) -> Timestamp {
        self.h.store.last_commit()
    }
    fn scan(&self, at: AsOf, p: &ScanPattern) -> Option<Vec<Element>> {
        self.h.store.view(at).ok().map(|v| v.scan_all(p).unwrap())
    }
    fn lookup(&self, at: AsOf, id: Id) -> Option<Option<Element>> {
        self.h.store.view(at).ok().map(|v| v.get(id).unwrap())
    }
    fn history(&self, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions)
        -> Option<Result<metastrudel_store_conformance::vectors::HistoryPage, StoreError>> {
        Target::history(&self.h, lo, hi, p, opts)
    }
    fn typed(&self, q: &TypedQ) -> Option<bool> {
        let s = Present::new(live_set(&self.graph()));
        let k = match q.term {
            Term::Ref(x) => x,
            Term::Val(_) => q.context,
        };
        Some(typed(&holds_all, &Ps::new(&s), q.context, k, &q.term, q.ty))
    }
    fn affected(&self, d: &Delta, clock: Timestamp) -> Option<Option<Vec<Id>>> {
        let g = self.graph();
        let hash = self.h.store.write().expect("writer free").hash();
        let c = kernel::mk_cand(hash, &g, d, kernel::tx_time(&g, clock));
        Some(c.violations().is_empty().then(|| affected(&Cv::of(&c))))
    }
}
