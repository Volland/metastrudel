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

/// The name the no-op Checker reports and commits record for it (`none`).
pub const NONE_CHECKER: &str = "none";

/// A successful commit (`openspec:store#Commit result`).
// @tg: implements:: [[openspec:store#Commit result]]
// @tg: implements:: [[openspec:store#Commits record their checker]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CommitResult {
    pub tx: Timestamp,
    pub asserted: Vec<Id>,
    /// Retracted ids, cascade included.
    pub retracted: Vec<Id>,
    pub noops: Vec<Id>,
    /// The name of the Checker that judged the commit (`none` for the no-op Checker).
    pub checker: String,
}

/// The identity of a store: fixed when the store is created, and different
/// for any two stores a process creates (ADR 0080). A durable store (M5)
/// records it in its header and restores it with [`StoreId::from_raw`].
// @tg: implements:: [[openspec:store#Checker sees the commits it builds on]]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct StoreId(u64);

impl StoreId {
    /// A new identity, unique in this process.
    pub fn fresh() -> StoreId {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(1);
        StoreId(NEXT.fetch_add(1, Ordering::Relaxed))
    }
    /// An identity read back from storage.
    pub const fn from_raw(raw: u64) -> StoreId {
        StoreId(raw)
    }
    pub const fn raw(self) -> u64 {
        self.0
    }
}

/// What the kernel tells a Checker after applying a commit that changed a
/// version (ADR 0080): the store, the transaction time of the last commit the
/// commit built on (`None` on a fresh store), and the commit result.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CommitNotice {
    pub store: StoreId,
    pub base: Option<Timestamp>,
    pub result: CommitResult,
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
    /// The identity of the store this transaction writes to.
    fn store_id(&self) -> StoreId;
    /// The checker name of the last commit that changed a version, or `None`
    /// when the store does not know it (a fresh store).
    fn last_checker(&self) -> Option<String>;
    /// Apply a delta the kernel has checked, and record `d.checker()` as the
    /// last checker. Only `kernel::commit` calls this.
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
    /// Called by `kernel::commit` after it applied a commit that changed a
    /// version; never for a rejected or unchanged commit (ADR 0080).
    // @tg: implements:: [[openspec:store#Checker sees the commits it builds on]]
    fn committed(&self, _notice: &CommitNotice) {}
}

/// The M0 checker: accepts everything. Commits record it as `none`.
pub struct NoopChecker;

impl Checker for NoopChecker {
    fn name(&self) -> &str {
        NONE_CHECKER
    }
    fn check_delta(&self, _: &PostDeltaView<'_>, _: &Delta) -> Vec<Violation> {
        Vec::new()
    }
}

/// The one read-only view checks see: the last commit overlaid with the
/// normalised delta and its cascade (ADR 0033).
// @tg: implements:: [[openspec:store#Isolation]]
// @tg: implements:: [[openspec:store#Checker sees the commits it builds on]]
// @tg: implements:: [[openspec:store#Commits record their checker]]
pub struct PostDeltaView<'a> {
    cand: &'a Cand,
    store: StoreId,
    last_commit: Option<Timestamp>,
    last_checker: Option<String>,
}

impl<'a> PostDeltaView<'a> {
    pub(crate) fn new(
        cand: &'a Cand,
        store: StoreId,
        last_commit: Option<Timestamp>,
        last_checker: Option<String>,
    ) -> Self {
        PostDeltaView {
            cand,
            store,
            last_commit,
            last_checker,
        }
    }
    /// The identity of the store the commit writes to.
    pub fn store_id(&self) -> StoreId {
        self.store
    }
    /// The transaction time of the last commit this view builds on (`None` on a fresh store).
    pub fn last_commit(&self) -> Option<Timestamp> {
        self.last_commit
    }
    /// The checker name of the last commit this view builds on, or `None` when unknown.
    pub fn last_checker(&self) -> Option<&str> {
        self.last_checker.as_deref()
    }
    /// Live elements after the delta.
    pub fn live(&self) -> &Present {
        &self.cand.pp
    }
    /// The whole candidate (`Cand` in Lean): the live sets before and after,
    /// the resolved asserts `n` and the retract set `c` with its cascade. The
    /// FastChecker reads the touched Elements and both live sets from it
    /// (add-typing design D5).
    pub fn candidate(&self) -> &Cand {
        self.cand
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
