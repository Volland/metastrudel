//! The storage contract: `Store`, `ReadView`, `WriteTx`, `Checker`, `IdGen`,
//! `Clock` (design D6, D7, ADR 0026, ADR 0033). Stores only store and index;
//! the kernel orders every commit (`kernel::commit`).

use crate::identity::HashFn;
use crate::kernel::{self, Cand, CheckedDelta, Delta, Present, Violation};
use crate::types::*;
use std::sync::Arc;

pub mod compaction;
pub mod durable;
pub use durable::*;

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

/// Whether a failed storage call may have applied anything (design D4,
/// [[tg.md/adr/0058-store-reads-are-fallible]]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Applied {
    /// The fault came before the call's first sync: the storage library rolled
    /// back, nothing was applied, and the store is not poisoned.
    No,
    /// The fault came at or after the first sync: the call may or may not have
    /// applied, and the store is poisoned until reopen.
    Unknown,
}

/// A store error (design D4).
// @tg: implements:: [[openspec:store#Reads report storage faults]]
// @tg: implements:: [[openspec:store#Storage faults stop writes]]
// @tg: implements:: [[openspec:store#Views are bounded by the compaction horizon]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum StoreError {
    /// A view was asked for a transaction time after the last commit.
    FutureView { asked: Timestamp, last: Timestamp },
    /// Another write transaction (or a compaction) holds the writer.
    WriteBusy,
    /// A view or history range starts below the compaction horizon.
    CompactedView { asked: Timestamp, horizon: Timestamp },
    /// Compaction was asked for a horizon after the last commit.
    FutureHorizon { asked: Timestamp, last: Timestamp },
    /// A pattern the operation cannot take (a history scan with member-of or a closure).
    UnsupportedPattern(String),
    /// The storage layer failed during `op`; `applied` says whether the call
    /// may have applied anything.
    Storage { op: &'static str, cause: String, applied: Applied },
    /// Stored bytes of the version `(id, tx_start)` fail their checksum, do not
    /// decode, or do not re-hash to their content id. Never poisons.
    Corrupt { id: Id, tx_start: Timestamp },
    /// An earlier fault with `Applied::Unknown` poisoned the store: writes and
    /// compactions fail until reopen.
    Poisoned,
    /// Every reader slot is in use; the view fails at once instead of blocking.
    ReadersExhausted { max: u32 },
}

impl std::fmt::Display for StoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StoreError::FutureView { asked, last } => {
                write!(f, "future view: asked {asked}, last commit {last}")
            }
            StoreError::WriteBusy => write!(f, "a write transaction is already open"),
            StoreError::CompactedView { asked, horizon } => {
                write!(f, "compacted view: asked {asked}, horizon {horizon}")
            }
            StoreError::FutureHorizon { asked, last } => {
                write!(f, "future horizon: asked {asked}, last commit {last}")
            }
            StoreError::UnsupportedPattern(w) => write!(f, "unsupported pattern: {w}"),
            StoreError::Storage { op, cause, applied } => {
                write!(f, "storage fault in {op} (applied: {applied:?}): {cause}")
            }
            StoreError::Corrupt { id, tx_start } => {
                write!(f, "corrupt version {id:?} at tx start {tx_start}")
            }
            StoreError::Poisoned => write!(f, "the store is poisoned by an earlier storage fault"),
            StoreError::ReadersExhausted { max } => write!(f, "all {max} reader slots are in use"),
        }
    }
}
impl std::error::Error for StoreError {}

/// A Checker's failure to judge a delta: no violation set
/// ([[tg.md/adr/0084-check-errors-deterministic-vs-infrastructure]]).
#[non_exhaustive]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CheckError {
    /// A read the Checker made failed.
    Store(StoreError),
    /// The Checker failed for a reason of its own.
    Internal(String),
}

impl std::fmt::Display for CheckError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CheckError::Store(e) => write!(f, "checker read failed: {e}"),
            CheckError::Internal(w) => write!(f, "checker failed: {w}"),
        }
    }
}
impl std::error::Error for CheckError {}

/// Why a commit did not apply. In every case nothing was written, except a
/// `Storage` error with `Applied::Unknown`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CommitError {
    /// The kernel or the checker rejected the delta; nothing was written.
    Violations(Vec<Violation>),
    /// A read or write of the store failed.
    Storage(StoreError),
    /// The checker failed with an error and no violation set; nothing was written.
    Check(CheckError),
}

impl std::fmt::Display for CommitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CommitError::Violations(vs) => write!(f, "{} violation(s)", vs.len()),
            CommitError::Storage(e) => write!(f, "{e}"),
            CommitError::Check(e) => write!(f, "{e}"),
        }
    }
}
impl std::error::Error for CommitError {}

/// The result of a compaction: the horizon reached (clamped by open views,
/// never below the previous horizon) and the number of versions removed.
// @tg: implements:: [[openspec:store#Compaction removes closed history]]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Compaction {
    pub horizon: Timestamp,
    pub removed: u64,
}

/// Store counters (M0's `Stats`, renamed by add-query-engine D6).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Counters {
    /// Versions stored (live or not).
    pub versions: u64,
    /// Versions read by scans and lookups since the store opened.
    pub versions_touched: u64,
}

/// The six logical indexes a scan can read by (design D6).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IndexKey {
    Id,
    Subject,
    Object,
    Home,
    Type,
    Member,
}

/// Advisory statistics for the planner ([[tg.md/adr/0048-statistics-are-advisory]]).
/// They read no version; an estimate is an upper bound on the scan's results
/// in any view at or after the horizon.
// @tg: implements:: [[openspec:store#Planner statistics]]
pub trait Stats {
    /// Versions stored.
    fn versions(&self) -> u64;
    /// An upper bound on the versions `p` returns in this view; reads no version.
    fn estimate(&self, p: &ScanPattern) -> u64;
    /// The number of distinct keys of one index, at least 1.
    fn distinct(&self, key: IndexKey) -> u64;
}

/// A streaming scan: results, then at most one error, then the end
/// ([[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]]).
pub type Scan<'a> = Box<dyn Iterator<Item = Result<Element, StoreError>> + 'a>;

/// A read-only view as of a fixed time (`openspec:store#Read views as of a time`).
// @tg: implements:: [[openspec:store#Reads are fallible]]
// @tg: implements:: [[openspec:store#Streaming scans]]
pub trait ReadView: Stats {
    /// The resolved as-of of this view (never `AsOf::Now`).
    fn as_of(&self) -> AsOf;
    /// The version of `id` visible in the view.
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError>;
    /// Every visible version matching `pattern`, streamed, in no particular order.
    fn scan<'a>(&'a self, pattern: &ScanPattern) -> Scan<'a>;
    /// Every visible version matching `pattern`, collected (M0 callers).
    fn scan_all(&self, pattern: &ScanPattern) -> Result<Vec<Element>, StoreError> {
        self.scan(pattern).collect()
    }
}

/* ---------- history scans (design D9, ADR 0049) ---------- */

/// The kind of a history event; a retract sorts before an assert at one time.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum EventKind {
    Retract,
    Assert,
}

/// An assert (at the version's transaction start) or a retract (at its end).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Event {
    pub at: Timestamp,
    pub kind: EventKind,
    pub element: Element,
}

/// A history pattern: shape, home, exact type, subject and object. It has no
/// member-of and no closure, so it needs no view.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct HistoryPattern {
    pub shape: Option<Shape>,
    pub home: Option<Id>,
    pub ty: Option<Id>,
    pub subject: Option<Id>,
    pub object: Option<Term>,
}

impl HistoryPattern {
    pub fn matches(&self, e: &Element) -> bool {
        self.shape.is_none_or(|s| (s == Shape::Atom) == e.is_atom())
            && self.home.is_none_or(|h| e.home == h)
            && self.ty.is_none_or(|t| e.ty == t)
            && self.subject.is_none_or(|s| e.subject() == Some(s))
            && self.object.as_ref().is_none_or(|o| e.object() == Some(o))
    }

    /// The history pattern of a scan pattern; member-of and a closure are refused.
    pub fn of_scan(p: &ScanPattern) -> Result<HistoryPattern, StoreError> {
        if p.member_of.is_some() {
            return Err(StoreError::UnsupportedPattern("member-of in a history scan".into()));
        }
        let ty = match p.ty {
            None => None,
            Some(TyFilter::Exact(t)) => Some(t),
            Some(TyFilter::WithSubtypes(_)) => {
                return Err(StoreError::UnsupportedPattern("a subtype closure in a history scan".into()))
            }
        };
        Ok(HistoryPattern { shape: p.shape, home: p.home, ty, subject: p.subject, object: p.object.clone() })
    }
}

/// A registration of a history scan's start in the store's registry of open
/// views, which clamps compaction. Released when the last holder drops it. A
/// store without compaction hands out empty pins.
#[derive(Default)]
pub struct ViewPin {
    release: Option<Box<dyn FnOnce() + Send + Sync>>,
}

impl ViewPin {
    /// A pin that runs `release` when dropped.
    pub fn new(release: Box<dyn FnOnce() + Send + Sync>) -> ViewPin {
        ViewPin { release: Some(release) }
    }
}

impl Drop for ViewPin {
    fn drop(&mut self) {
        if let Some(f) = self.release.take() {
            f()
        }
    }
}

impl std::fmt::Debug for ViewPin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ViewPin")
    }
}

/// Where a history scan stopped: the (time, kind, id, transaction start) of
/// the last event yielded. It holds the scan's registration.
#[derive(Clone, Debug)]
pub struct HistoryCursor {
    pub at: Timestamp,
    pub kind: EventKind,
    pub id: Id,
    pub start: Timestamp,
    pub pin: Option<Arc<ViewPin>>,
}

impl HistoryCursor {
    pub fn of(ev: &Event) -> HistoryCursor {
        HistoryCursor { at: ev.at, kind: ev.kind, id: ev.element.id, start: ev.element.tx.start, pin: None }
    }
    /// The event order key.
    pub fn key(&self) -> (Timestamp, EventKind, Id, Timestamp) {
        (self.at, self.kind, self.id, self.start)
    }
}

impl PartialEq for HistoryCursor {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for HistoryCursor {}

/// The order key of an event.
pub fn event_key(ev: &Event) -> (Timestamp, EventKind, Id, Timestamp) {
    (ev.at, ev.kind, ev.element.id, ev.element.tx.start)
}

/// The reference history scan over a list of versions (`History.lean`'s
/// `history`, then `historyAfter`): every assert and retract event in
/// `[lo, hi)` whose version matches `p`, after `after`, in event order.
pub fn history_list(
    versions: &[Element],
    lo: Timestamp,
    hi: Timestamp,
    p: &HistoryPattern,
    after: Option<&HistoryCursor>,
) -> Vec<Event> {
    let mut out: Vec<Event> = Vec::new();
    for e in versions.iter().filter(|e| p.matches(e)) {
        out.push(Event { at: e.tx.start, kind: EventKind::Assert, element: e.clone() });
        if let Some(t) = e.tx.end {
            out.push(Event { at: t, kind: EventKind::Retract, element: e.clone() });
        }
    }
    out.retain(|ev| lo <= ev.at && ev.at < hi && after.is_none_or(|c| c.key() < event_key(ev)));
    out.sort_by_key(event_key);
    out
}

/// The future-view check of a history range `[_, hi)`: it may end at most one
/// microsecond after the last commit, so that the last commit's events are in it.
// @tg: implements:: [[openspec:store#History scan limits]]
pub fn check_history_range(hi: Timestamp, last: Timestamp) -> Result<(), StoreError> {
    if hi > last.saturating_add(1) {
        return Err(StoreError::FutureView { asked: hi, last });
    }
    Ok(())
}

/// The default number of events a history scan yields.
pub const HISTORY_LIMIT: u32 = 10_000;

/// The limit of a history scan and where to resume it.
#[derive(Clone, Debug)]
pub struct HistoryOptions {
    pub limit: u32,
    pub after: Option<HistoryCursor>,
}

impl Default for HistoryOptions {
    fn default() -> Self {
        HistoryOptions { limit: HISTORY_LIMIT, after: None }
    }
}

/// A streamed history scan: at most `limit` events, then [`History::cursor`]
/// names the last one yielded.
// @tg: implements:: [[openspec:store#History scans are streamed]]
// @tg: implements:: [[openspec:store#History scan limits]]
// @tg: implements:: [[openspec:store#History scans hold their range]] {confidence: partial}
pub struct History<'a> {
    events: Box<dyn Iterator<Item = Result<Event, StoreError>> + 'a>,
    left: u32,
    last: Option<HistoryCursor>,
    pin: Arc<ViewPin>,
}

impl<'a> History<'a> {
    /// A history over `events` (in event order, after the resume cursor), limited to `limit`.
    pub fn new(events: Box<dyn Iterator<Item = Result<Event, StoreError>> + 'a>, limit: u32, pin: ViewPin) -> History<'a> {
        History { events, left: limit, last: None, pin: Arc::new(pin) }
    }
    /// The cursor of the last event yielded, holding the scan's registration.
    pub fn cursor(&self) -> Option<HistoryCursor> {
        self.last.clone().map(|c| HistoryCursor { pin: Some(self.pin.clone()), ..c })
    }
}

impl Iterator for History<'_> {
    type Item = Result<Event, StoreError>;
    fn next(&mut self) -> Option<Self::Item> {
        if self.left == 0 {
            return None;
        }
        let r = self.events.next()?;
        match &r {
            Ok(ev) => {
                self.left -= 1;
                self.last = Some(HistoryCursor::of(ev));
            }
            Err(_) => self.left = 0,
        }
        Some(r)
    }
}

/// A write transaction. Reads see the last commit, never the pending delta.
/// Dropping it without commit releases the store and writes nothing.
pub trait WriteTx {
    fn put(&mut self, e: NewElement);
    fn retract(&mut self, id: Id);
    /// The pending operations, in the order given.
    fn delta(&self) -> &Delta;
    /// Lookup as of the last commit (pending writes are not visible).
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError>;
    /// Every retained version as of the last commit, in insertion order (the
    /// kernel's input): versions that `kernel::retained(horizon, _)` rejects
    /// are hidden even if they are still stored (design D3).
    fn snapshot(&self) -> Result<Vec<Element>, StoreError>;
    fn clock_now(&self) -> Timestamp;
    fn hash(&self) -> HashFn;
    /// The identity of the store this transaction writes to.
    fn store_id(&self) -> StoreId;
    /// The checker name of the last commit that changed a version, or `None`
    /// when the store does not know it (a fresh store).
    fn last_checker(&self) -> Option<String>;
    /// Apply a delta the kernel has checked, and record `d.checker()` as the
    /// last checker. Only `kernel::commit` calls this. A durable store's
    /// storage commit can fail: the error says whether it may have applied
    /// (design D4); nothing is visible to views until it returns `Ok`.
    fn apply(self, d: CheckedDelta) -> Result<(), StoreError>;
    /// The store's indexes, with which a commit reads only what its delta
    /// reaches. `None`, the default, makes it read [`WriteTx::snapshot`].
    // @tg: implements:: [[decisions#A commit reads what its delta reaches]]
    fn index(&self) -> Option<&dyn VersionIndex> {
        None
    }
}

/// What a [`VersionIndex`] looks versions up by.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum VersionsBy {
    Id(Id),
    /// Links on this subject.
    Subject(Id),
    /// Links whose object is this Element.
    Object(Id),
    /// Elements of exactly this declared type.
    Type(Id),
    Home(Id),
}

/// The retained versions as of the last commit, live or closed, by index: the
/// same versions [`WriteTx::snapshot`] lists.
pub trait VersionIndex {
    /// The retained versions with this key, each once, in any order; if there
    /// are more than `limit`, any `limit` of them.
    fn versions_by(&self, key: VersionsBy, limit: usize) -> Result<Vec<Element>, StoreError>;
    /// The number of retained versions, or an estimate.
    fn count(&self) -> u64;
    /// The time of the last commit ([`kernel::last_tx`] of the snapshot).
    fn last_tx(&self) -> Timestamp;
}

/// How much of the graph a Checker needs to judge one delta
/// ([`Checker::reads`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Reads {
    /// What the kernel read for the delta, with the whole schema.
    Nearby,
    /// That, and the Members of these Contexts with the ends of their Links.
    Contexts(Vec<Id>),
    /// Every Element.
    Whole,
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
    fn counters(&self) -> Counters;
    /// The events of the transaction-time range `[lo, hi)` whose versions match
    /// `p`, in event order, after `opts.after`, at most `opts.limit` of them.
    // @tg: implements:: [[openspec:store#History scans]]
    fn history(&self, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions)
        -> Result<History<'_>, StoreError>;
    /// Remove every version whose transaction interval ended before the
    /// horizon reached: `max(horizon, min(h, least open view time))`. Fails
    /// with `FutureHorizon` when `h` is after the last commit, and with
    /// `WriteBusy` while a write transaction is open (design D1, D2).
    // @tg: implements:: [[openspec:store#Compaction horizon]]
    // @tg: implements:: [[openspec:store#Compaction removes closed history]]
    fn compact(&self, h: Timestamp) -> Result<Compaction, StoreError>;
    /// The compaction horizon: `MIN_TIMESTAMP` until the first compaction,
    /// never decreasing. Views below it are refused with `CompactedView`.
    // @tg: implements:: [[openspec:store#Compaction horizon]]
    // @tg: implements:: [[openspec:store#Views are bounded by the compaction horizon]]
    fn horizon(&self) -> Timestamp;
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
    /// The fallible form `kernel::commit` calls: the violations of `delta`, or
    /// an error that aborts the commit with nothing applied. Defaults to
    /// [`Checker::check_delta`].
    // @tg: implements:: [[openspec:store#Checker errors abort the commit]]
    fn check(&self, view: &PostDeltaView<'_>, delta: &Delta) -> Result<Vec<Violation>, CheckError> {
        Ok(self.check_delta(view, delta))
    }
    /// Called by `kernel::commit` after it applied a commit that changed a
    /// version; never for a rejected or unchanged commit (ADR 0080).
    // @tg: implements:: [[openspec:store#Checker sees the commits it builds on]]
    fn committed(&self, _notice: &CommitNotice) {}
    /// How much of the graph [`Checker::check`] needs for this delta. `view`
    /// may hold only the Elements near the delta and the schema. The default
    /// is safe for every Checker; one that answers less promises the same
    /// violations as on the whole graph.
    // @tg: implements:: [[decisions#A commit reads what its delta reaches]]
    fn reads(&self, _view: &PostDeltaView<'_>) -> Reads {
        Reads::Whole
    }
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
    fn reads(&self, _: &PostDeltaView<'_>) -> Reads {
        Reads::Nearby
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

impl Stats for PostDeltaView<'_> {
    fn versions(&self) -> u64 {
        self.cand.pp.elems.len() as u64
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        let v = &self.cand.pp;
        v.elems.iter().filter(|e| kernel::matches(v, p, e)).count() as u64
    }
    fn distinct(&self, key: IndexKey) -> u64 {
        let v = &self.cand.pp;
        let mut ks: std::collections::HashSet<Term> = std::collections::HashSet::new();
        for e in &v.elems {
            match key {
                IndexKey::Id => {
                    ks.insert(Term::Ref(e.id));
                }
                IndexKey::Subject => {
                    if let Some(x) = e.subject() {
                        ks.insert(Term::Ref(x));
                    }
                }
                IndexKey::Object => {
                    if let Some(o) = e.object() {
                        ks.insert(o.clone());
                    }
                }
                IndexKey::Home | IndexKey::Member => {
                    ks.insert(Term::Ref(e.home));
                }
                IndexKey::Type => {
                    ks.insert(Term::Ref(e.ty));
                }
            }
        }
        (ks.len() as u64).max(1)
    }
}

// @tg: implements:: [[openspec:store#Planner statistics]] {confidence: partial}
impl ReadView for PostDeltaView<'_> {
    fn as_of(&self) -> AsOf {
        AsOf::Tx(self.cand.t)
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self.cand.pp.find(id).cloned())
    }
    fn scan<'a>(&'a self, pattern: &ScanPattern) -> Scan<'a> {
        let v = &self.cand.pp;
        let pattern = pattern.clone();
        Box::new(v.elems.iter().filter(move |e| kernel::matches(v, &pattern, e)).cloned().map(Ok))
    }
}
