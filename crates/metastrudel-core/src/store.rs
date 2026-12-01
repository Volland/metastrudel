//! The storage contract: `Store`, `ReadView`, `WriteTx`, `Checker`, `IdGen`,
//! `Clock` (design D6, D7, ADR 0026, ADR 0033). Stores only store and index;
//! the kernel orders every commit (`kernel::commit`).

use crate::identity::HashFn;
use crate::kernel::{self, Cand, CheckedDelta, Delta, Present, Violation};
use crate::types::*;
use std::sync::Arc;

/// A source of time for transaction timestamps. Supplied to a store when it is opened.
// @tg: implements:: [[openspec:store#Transaction time]]
pub trait Clock: Send + Sync {
    fn now(&self) -> Timestamp;
}

/// A source of fresh ids for client elements (`kernel-invariants#^id-kind`:
/// above the reserved range, bit 127 clear).
pub trait IdGen {
    fn next_id(&mut self) -> Id;
}

/// A successful commit (`openspec:store#Commit result`).
// @tg: implements:: [[openspec:store#Commit result]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CommitResult {
    pub tx: Timestamp,
    pub asserted: Vec<Id>,
    /// Retracted ids, cascade included.
    pub retracted: Vec<Id>,
    pub noops: Vec<Id>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum StoreError {
    /// A view was asked for a transaction time after the last commit.
    FutureView { asked: Timestamp, last: Timestamp },
    /// Another write transaction is open.
    WriteBusy,
}

impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StoreError::FutureView { asked, last } => {
                write!(f, "future view: asked {asked}, last commit {last}")
            }
            StoreError::WriteBusy => write!(f, "a write transaction is already open"),
        }
    }
}
impl std::error::Error for StoreError {}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CommitError {
    /// The kernel or the checker rejected the delta; nothing was written.
    Violations(Vec<Violation>),
}

/// Store statistics (design open question: the planner's needs arrive at M3).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Stats {
    /// Versions stored (live or not).
    pub versions: u64,
    /// Versions read by scans and lookups since the store opened.
    pub versions_touched: u64,
}

/// A read-only view as of a fixed time (`openspec:store#Read views as of a time`).
pub trait ReadView {
    /// The resolved as-of of this view (never `AsOf::Now`).
    fn as_of(&self) -> AsOf;
    /// The version of `id` visible in the view.
    fn get(&self, id: Id) -> Option<Element>;
    /// Every visible version matching `pattern`, in no particular order.
    fn scan(&self, pattern: &ScanPattern) -> Vec<Element>;
}

/// A write transaction. Reads see the last commit, never the pending delta.
/// Dropping it without commit releases the store and writes nothing.
pub trait WriteTx {
    fn put(&mut self, e: NewElement);
    fn retract(&mut self, id: Id);
    /// The pending operations, in the order given.
    fn delta(&self) -> &Delta;
    /// Lookup as of the last commit (pending writes are not visible).
    fn get(&self, id: Id) -> Option<Element>;
    /// Every version as of the last commit, in insertion order (the kernel's input).
    fn snapshot(&self) -> Vec<Element>;
    fn clock_now(&self) -> Timestamp;
    fn hash(&self) -> HashFn;
    /// Apply a delta the kernel has checked. Only `kernel::commit` calls this.
    fn apply(self, d: CheckedDelta);
}

/// A storage engine (`openspec:store#Store conformance suite`).
pub trait Store: Send + Sync {
    type View<'a>: ReadView
    where
        Self: 'a;
    type Tx<'a>: WriteTx
    where
        Self: 'a;
    /// Open a view. A transaction time after the last commit is refused.
    fn view(&self, at: AsOf) -> Result<Self::View<'_>, StoreError>;
    /// Open the one write transaction, or fail with `WriteBusy`.
    fn write(&self) -> Result<Self::Tx<'_>, StoreError>;
    /// Whether a successful commit survives a crash.
    fn durable(&self) -> bool;
    fn last_commit(&self) -> Timestamp;
    fn stats(&self) -> Stats;
}

/// Construct a store with a clock and a content hash.
pub trait OpenStore: Store + Sized {
    fn open(clock: Arc<dyn Clock>, hash: HashFn) -> Self;
}

/// A checker that runs after the kernel checks, over the post-delta view.
pub trait Checker {
    fn name(&self) -> &str;
    /// The violations of `delta` (normalised, cascade included); empty accepts.
    fn check_delta(&self, view: &PostDeltaView<'_>, delta: &Delta) -> Vec<Violation>;
}

/// The M0 checker: accepts everything.
pub struct NoopChecker;

impl Checker for NoopChecker {
    fn name(&self) -> &str {
        "noop"
    }
    fn check_delta(&self, _: &PostDeltaView<'_>, _: &Delta) -> Vec<Violation> {
        Vec::new()
    }
}

/// The one read-only view checks see: the last commit overlaid with the
/// normalised delta and its cascade (ADR 0033).
// @tg: implements:: [[openspec:store#Isolation]]
pub struct PostDeltaView<'a> {
    cand: &'a Cand,
}

impl<'a> PostDeltaView<'a> {
    pub(crate) fn new(cand: &'a Cand) -> Self {
        PostDeltaView { cand }
    }
    /// Live elements after the delta.
    pub fn live(&self) -> &Present {
        &self.cand.pp
    }
    pub fn tx(&self) -> Timestamp {
        self.cand.t
    }
}

impl ReadView for PostDeltaView<'_> {
    fn as_of(&self) -> AsOf {
        AsOf::Tx(self.cand.t)
    }
    fn get(&self, id: Id) -> Option<Element> {
        self.cand.pp.find(id).cloned()
    }
    fn scan(&self, pattern: &ScanPattern) -> Vec<Element> {
        let v = &self.cand.pp;
        v.elems
            .iter()
            .filter(|e| kernel::matches(v, pattern, e))
            .cloned()
            .collect()
    }
}
