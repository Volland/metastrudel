//! The durable-store contract (design D7, D11): opening a database, its
//! errors and report, and the retention policy that compacts it in the
//! background. Traits and types only; the redb and SQLite stores implement them.

use super::{Clock, Store, StoreError};
use crate::identity::HashFn;
use crate::types::{Id, Timestamp};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

/// A retention policy: how much closed history a durable store keeps
/// ([[tg.md/adr/0087-retention-policy]]). The default keeps everything and
/// starts no background thread.
// @tg: implements:: [[openspec:persistence#Retention policy]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RetentionPolicy {
    /// Keep the history of this duration before the earlier of the clock
    /// reading and the last commit. `> 0` when set.
    pub keep_for: Option<Duration>,
    /// Keep the history of the last N commits. `> 0` when set.
    pub keep_commits: Option<u32>,
    /// How often, on the store's [`Timer`], a run is triggered without a commit.
    pub check_every: Duration,
    /// A run is skipped (`ClockAhead`) when the clock reading is after the last
    /// commit by more than this.
    pub max_clock_skew: Duration,
    /// The most versions one batch of a run removes.
    pub batch_versions: u32,
}

impl Default for RetentionPolicy {
    fn default() -> Self {
        RetentionPolicy {
            keep_for: None,
            keep_commits: None,
            check_every: Duration::from_secs(60),
            max_clock_skew: Duration::from_secs(3600),
            batch_versions: 10_000,
        }
    }
}

impl RetentionPolicy {
    /// Whether the policy keeps everything (no rule set): it starts no thread.
    pub fn keeps_all(&self) -> bool {
        self.keep_for.is_none() && self.keep_commits.is_none()
    }

    /// Refuse a policy whose durations or counts are zero, naming the field.
    pub fn validate(&self) -> Result<(), OpenError> {
        let bad = |field: &'static str| Err(OpenError::InvalidRetention { field });
        if self.keep_for.is_some_and(|d| d.is_zero()) {
            return bad("keep_for");
        }
        if self.keep_commits == Some(0) {
            return bad("keep_commits");
        }
        if self.check_every.is_zero() {
            return bad("check_every");
        }
        if self.max_clock_skew.is_zero() {
            return bad("max_clock_skew");
        }
        if self.batch_versions == 0 {
            return bad("batch_versions");
        }
        Ok(())
    }
}

/// How a policy run ended.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RetentionOutcome {
    /// The run compacted to its target (possibly removing nothing).
    Compacted,
    /// A write transaction held the writer; the next trigger tries again.
    SkippedWriterOpen,
    /// The clock reading is after the last commit by more than the maximum skew.
    ClockAhead,
    /// An open view clamped the run below its target.
    HeldBackByView,
    /// The run's compaction failed.
    Failed(StoreError),
}

/// One policy run: the clock reading, the target it computed, the horizon
/// reached, the versions removed and the outcome.
// @tg: implements:: [[openspec:persistence#Retention is reported]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RetentionRun {
    pub clock: Timestamp,
    pub target: Timestamp,
    pub horizon: Timestamp,
    pub removed: u64,
    pub outcome: RetentionOutcome,
}

/// The retention status of a durable store: the policy in force, the horizon,
/// and the last run. Never part of the planner `Stats`.
// @tg: implements:: [[openspec:persistence#Retention is reported]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RetentionStatus {
    pub policy: RetentionPolicy,
    pub horizon: Timestamp,
    pub last_run: Option<RetentionRun>,
    /// Policy runs finished since open (tests wait on it).
    pub runs: u64,
}

/// Elapsed time for the policy's `check_every`; never the store clock, whose
/// jumps `max_clock_skew` guards against. Scripted in tests.
pub trait Timer: Send + Sync {
    fn now(&self) -> std::time::Instant;

    /// How long a thread may sleep that waits for `left` to pass on this timer.
    /// By default it looks again soon, since a timer may move by itself.
    fn sleep_for(&self, left: std::time::Duration) -> std::time::Duration {
        left.min(std::time::Duration::from_millis(5))
    }
}

/// The monotonic clock of the operating system.
#[derive(Clone, Copy, Default, Debug)]
pub struct MonotonicTimer;

impl Timer for MonotonicTimer {
    fn now(&self) -> std::time::Instant {
        std::time::Instant::now()
    }

    fn sleep_for(&self, left: std::time::Duration) -> std::time::Duration {
        left
    }
}

/// How a durable store is opened.
#[derive(Clone)]
pub struct OpenOptions {
    pub retention: RetentionPolicy,
    /// Drives the policy's `check_every`.
    pub timer: Arc<dyn Timer>,
    /// The most views open at once (the SQLite store's reader pool); a view
    /// beyond it fails with `ReadersExhausted`.
    pub max_readers: u32,
}

impl Default for OpenOptions {
    fn default() -> Self {
        OpenOptions { retention: RetentionPolicy::default(), timer: Arc::new(MonotonicTimer), max_readers: 64 }
    }
}

impl std::fmt::Debug for OpenOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("OpenOptions")
            .field("retention", &self.retention)
            .field("max_readers", &self.max_readers)
            .finish_non_exhaustive()
    }
}

/// What opening a database did.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct OpenReport {
    /// The database did not exist and was created.
    pub created: bool,
    /// An older index set was dropped and rebuilt.
    pub rebuilt_indexes: bool,
    /// The storage library recovered from an earlier crash.
    pub recovered: bool,
}

/// What `verify` found: one line per problem; empty when the database is sound.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct VerifyReport {
    pub problems: Vec<String>,
}

/// What `export_retained` copied and skipped.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct ExportReport {
    pub copied: u64,
    /// The records that did not verify: id and transaction start.
    pub skipped: Vec<(Id, Timestamp)>,
}

/// Why a database could not be opened. A refused database's files are unchanged.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum OpenError {
    /// Another open (in this or another process) holds the database's lock.
    Locked { path: PathBuf },
    /// A header field this binary does not support.
    Incompatible { path: PathBuf, field: String, found: String, supported: String },
    /// The database's base version is not this binary's current one.
    IncompatibleBase { path: PathBuf, found: String, supported: Vec<String> },
    /// A file whose header is missing or incomplete: a create that did not finish.
    IncompleteCreate { path: PathBuf },
    /// The database lives on a network file system, where the lock is unreliable.
    NetworkFileSystem { path: PathBuf, fs: String },
    /// A retention policy field is zero.
    InvalidRetention { field: &'static str },
    /// An I/O error.
    Io(String),
    /// The header or a record is corrupt.
    Corrupt(String),
}

impl std::fmt::Display for OpenError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OpenError::Locked { path } => write!(f, "{} is locked by another open", path.display()),
            OpenError::Incompatible { path, field, found, supported } => {
                write!(f, "{} is incompatible: {field} is {found}, supported {supported}", path.display())
            }
            OpenError::IncompatibleBase { path, found, supported } => {
                write!(f, "{} has base version {found}, supported {}", path.display(), supported.join(", "))
            }
            OpenError::IncompleteCreate { path } => {
                write!(f, "{} is an incomplete database (a create did not finish)", path.display())
            }
            OpenError::NetworkFileSystem { path, fs } => {
                write!(f, "{} is on a network file system ({fs})", path.display())
            }
            OpenError::InvalidRetention { field } => write!(f, "invalid retention policy: {field} is zero"),
            OpenError::Io(w) => write!(f, "I/O error: {w}"),
            OpenError::Corrupt(w) => write!(f, "corrupt database: {w}"),
        }
    }
}
impl std::error::Error for OpenError {}

/// A store kept in a file, opened exclusively by one process (design D7, D11).
// @tg: implements:: [[openspec:persistence#Retention policy]]
// @tg: implements:: [[openspec:persistence#Retention is reported]]
pub trait OpenDurable: Store + Sized {
    /// Open or create the database at `path` with the default options (keep everything).
    fn open(path: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<(Self, OpenReport), OpenError> {
        Self::open_with(path, clock, hash, OpenOptions::default())
    }
    /// Open or create the database at `path` with a retention policy, a timer
    /// and a reader bound. A policy other than the default starts the
    /// background thread; an invalid policy is `InvalidRetention`.
    fn open_with(path: &Path, clock: Arc<dyn Clock>, hash: HashFn, opts: OpenOptions)
        -> Result<(Self, OpenReport), OpenError>;
    /// Run the retention policy once, synchronously.
    fn apply_retention(&self) -> Result<RetentionRun, StoreError>;
    /// The policy in force, the horizon and the last run.
    fn retention_status(&self) -> RetentionStatus;
    /// The checker name of the last commit that changed a version; `None` = unknown.
    fn last_checker(&self) -> Option<String>;
    /// Stop the policy thread, release the lock and close the files.
    fn close(self) -> Result<(), StoreError>;
    /// Upgrade a closed database from one of this binary's earlier base
    /// versions: one commit of the missing reserved Elements, and the new
    /// base written in the same storage transaction (design D14).
    fn upgrade_base(path: &Path, clock: Arc<dyn Clock>, hash: HashFn) -> Result<OpenReport, OpenError>;
    /// Check a closed database: header, every record, the indexes both ways
    /// and the retained versions' well-formedness (design D13).
    fn verify(path: &Path, hash: HashFn) -> Result<VerifyReport, OpenError>;
    /// Rebuild every derived index of a closed database from its primary records.
    fn rebuild_indexes(path: &Path, hash: HashFn) -> Result<(), OpenError>;
    /// Copy every retained version whose record verifies into a new database at `out`.
    fn export_retained(path: &Path, hash: HashFn, out: &Path) -> Result<ExportReport, OpenError>;
}
