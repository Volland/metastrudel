//! The offline checker (design D7): it judges the pending obligations of mode `offline N` outside
//! the store's write transaction and records each result as a Verdict in a Ledger commit. It keeps
//! no state that outlives its process: `pending` is a function of the graph, so a restart loses no
//! obligation and judges none again that has a current Verdict.

use crate::checker::{TxChecker, Writer};
use crate::ledger::{ledger_delta, pending, verdict_for, Judgement, VOutcome};
use metastrudel_core::check::{FrameView, Obligation, Outcome};
use metastrudel_core::kernel::{self, Op, Present};
use metastrudel_core::query::Codec;
use metastrudel_core::store::{CheckError, CommitError, Store, StoreError, WriteTx};
use metastrudel_core::vocab::CHK_LF_SOURCE;
use metastrudel_core::{AsOf, Element, ReadView, ScanPattern, Term, Value};
use metastrudel_reason_elpi::checker::{CertBuild, CertCheck, ElpiChecker};
use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;
use std::time::Duration;

/// How many Verdicts one Ledger commit records by default: with 42 pending obligations a pass took
/// 4.3 s at 1, 3.1 s at 4, 2.8 s at 16 and 2.7 s at 64 (`ledger_batch_size_benchmark` in
/// `tests/offline.rs`; design D7). 16 is within 5% of the best and keeps the Verdicts of a crashed
/// pass at most one batch behind.
pub const DEFAULT_BATCH: usize = 16;

/// How often a commit built on a snapshot is rebuilt before it is built inside the write transaction.
const OPTIMISTIC_ATTEMPTS: usize = 3;
/// How often a Ledger commit the kernel rejects is rebuilt from the new last commit.
const REBUILDS: usize = 8;

/// An error of an offline pass. None of them undoes a commit: the Ledger is only ever written whole
/// by one commit, and a failed pass leaves the obligations pending.
#[derive(Debug)]
pub enum OfflineError {
    Store(StoreError),
    Check(CheckError),
    /// A Ledger commit the kernel rejected on every rebuild.
    Rejected(String),
}

impl std::fmt::Display for OfflineError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OfflineError::Store(e) => write!(f, "offline checker: {e}"),
            OfflineError::Check(e) => write!(f, "offline checker: {e}"),
            OfflineError::Rejected(w) => write!(f, "offline checker: Ledger commit rejected: {w}"),
        }
    }
}
impl std::error::Error for OfflineError {}
impl From<StoreError> for OfflineError {
    fn from(e: StoreError) -> Self {
        OfflineError::Store(e)
    }
}
impl From<CheckError> for OfflineError {
    fn from(e: CheckError) -> Self {
        OfflineError::Check(e)
    }
}

/// What one pass did.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct PassReport {
    /// Obligations judged to an outcome.
    pub judged: usize,
    /// Verdicts recorded (a Ledger commit asserted them).
    pub recorded: usize,
    /// Results dropped because their obligation died or already had a current Verdict.
    pub dropped: usize,
    /// Judgments that ended in an infrastructure fault: no Verdict, the obligation stays pending.
    pub faults: usize,
    /// Ledger commits rebuilt after the kernel rejected one.
    pub rebuilt: usize,
    /// Ledger commits made.
    pub commits: usize,
    /// What each infrastructure fault said, for the log.
    pub fault_messages: Vec<String>,
}

/// The offline checker over a store.
// @tg: implements:: [[openspec:certified-checking#Offline judgment]]
// @tg: implements:: [[openspec:certified-checking#Pending obligations are recomputed]]
pub struct OfflineChecker<S: Store + 'static> {
    certs: Option<CertFns>,
    store: Arc<S>,
    codec: Arc<dyn Codec + Send + Sync>,
    judge: JudgeFn,
    ledger: TxChecker,
    batch: usize,
    stop: Arc<AtomicBool>,
    before_record: Option<Arc<dyn Fn() + Send + Sync>>,
}

/// A Certificate may not exceed this many bytes encoded (design D8); a larger one is not stored.
pub const MAX_CERTIFICATE_BYTES: usize = 1_048_576;

/// How a Certificate is built and checked: the Lean side through `metastrudel_cert_build` and
/// `metastrudel_cert_check` in production, a test's stand-in otherwise.
pub struct CertFns {
    /// `(live, obligation, judged at, LF source, steps)`.
    pub build: Box<
        dyn Fn(&Present, &Obligation, i64, &str, u64) -> Result<CertBuild, CheckError>
            + Send
            + Sync,
    >,
    /// `(versions, compaction horizon, Certificate bytes)`.
    pub check: Box<dyn Fn(&[Element], i64, &[u8]) -> Result<CertCheck, CheckError> + Send + Sync>,
}

impl CertFns {
    /// The ElpiChecker's Lean entry points.
    pub fn of(elpi: Arc<ElpiChecker>) -> CertFns {
        let e2 = elpi.clone();
        CertFns {
            build: Box::new(move |live, o, t, rules, steps| {
                elpi.build_certificate(live, o, t, rules, steps)
            }),
            check: Box::new(move |vs, h, c| e2.check_certificate(vs, h, c)),
        }
    }
}

/// The Elements a Certificate of `o` is built from and checked against: its Frame in `live`, so
/// that a request grows with the judging view and not with the store (a request may hold 64 MiB).
/// `None` when the Frame does not give itself back, because a Member of a rule home is one through
/// a Link outside the Frame; the Lean side, which computes the Frame again, then needs `live`.
// @tg: implements:: [[decisions#Certificate requests carry the Frame]]
fn frame_input(
    live: &Present,
    codec: &dyn Codec,
    o: &Obligation,
    as_of: AsOf,
) -> Result<Option<Present>, CheckError> {
    let frame = Present::new(FrameView::build(live, codec, o, as_of)?.elements().to_vec());
    let same = gives(&frame, &frame.elems, codec, o, as_of)?;
    Ok(same.then_some(frame))
}

/// Whether the Frame of `o` in `live` is `frame`.
fn gives(
    live: &Present,
    frame: &[Element],
    codec: &dyn Codec,
    o: &Obligation,
    as_of: AsOf,
) -> Result<bool, CheckError> {
    Ok(FrameView::build(live, codec, o, as_of)?.elements() == frame)
}

/// The LF source stored on the checking predicate's Atom (`chk:lfSource`).
fn lf_source(live: &Present, pred: metastrudel_core::Id) -> Option<String> {
    live.elems.iter().find_map(|e| match (&e.ty, &e.link) {
        (&CHK_LF_SOURCE, Some((s, Term::Val(Value::Str(t))))) if *s == pred => Some(t.to_string()),
        _ => None,
    })
}

/// The versions of `a`, then those of `b` that `a` has not.
fn union(a: &Present, b: Option<&Present>) -> Vec<Element> {
    let seen: HashSet<&Element> = a.elems.iter().collect();
    let more = b.into_iter().flat_map(|b| &b.elems).filter(|e| !seen.contains(e));
    a.elems.iter().chain(more).cloned().collect()
}

/// How an obligation is judged: over the live Elements read as of a time, its outcome and the steps
/// used, or an infrastructure fault.
pub type JudgeFn =
    Box<dyn Fn(&Present, AsOf, &Obligation) -> Result<(Outcome, u64), CheckError> + Send + Sync>;

impl<S: Store + 'static> OfflineChecker<S> {
    /// An offline checker over `store`, judging with `elpi` and reading rule bases through `codec`.
    pub fn new(
        store: Arc<S>,
        codec: Arc<dyn Codec + Send + Sync>,
        elpi: ElpiChecker,
    ) -> OfflineChecker<S> {
        let elpi = Arc::new(elpi);
        let e2 = elpi.clone();
        let mut oc = OfflineChecker::with_judge(
            store,
            codec,
            Box::new(move |live, as_of, o| e2.judge_one(live, as_of, o)),
        );
        oc.certs = Some(CertFns::of(elpi));
        oc
    }

    /// Build and check Certificates with `f` for the obligations of an LF checking predicate.
    pub fn with_cert_fns(mut self, f: CertFns) -> OfflineChecker<S> {
        self.certs = Some(f);
        self
    }

    /// An offline checker that judges with `judge` (the ElpiChecker's `judge_one` in production; a
    /// test's stand-in to inject a fault or a delay).
    pub fn with_judge(
        store: Arc<S>,
        codec: Arc<dyn Codec + Send + Sync>,
        judge: JudgeFn,
    ) -> OfflineChecker<S> {
        let ledger = TxChecker::without_reasoner(Writer::Ledger, codec.clone());
        OfflineChecker {
            store,
            codec,
            judge,
            ledger,
            batch: DEFAULT_BATCH,
            stop: Arc::new(AtomicBool::new(false)),
            before_record: None,
            certs: None,
        }
    }

    /// Run `f` after a batch is judged and before it is recorded (a test's window to commit).
    #[doc(hidden)]
    pub fn before_record(mut self, f: Arc<dyn Fn() + Send + Sync>) -> OfflineChecker<S> {
        self.before_record = Some(f);
        self
    }

    /// Record at most `n` Verdicts in one Ledger commit.
    pub fn with_batch(mut self, n: usize) -> OfflineChecker<S> {
        self.batch = n.max(1);
        self
    }

    /// Ask a running pass to stop at the next obligation. A judgment already running ends by its own
    /// step limit; nothing is recorded for one that did not finish.
    pub fn shutdown(&self) {
        self.stop.store(true, Ordering::SeqCst);
    }

    fn stopped(&self) -> bool {
        self.stop.load(Ordering::SeqCst)
    }

    /// The live Elements and the last commit's transaction time.
    fn snapshot(&self) -> Result<(Present, i64), OfflineError> {
        let view = self.store.view(AsOf::Now)?;
        let mut es = view.scan_all(&ScanPattern::default())?;
        es.sort_by_key(|e| e.id);
        Ok((Present::new(es), self.store.last_commit()))
    }

    /// The Verdict of an obligation whose checking predicate is an LF signature: build its Certificate,
    /// and record `certified` with the bytes when the Lean kernel accepts it, `cert-rejected` with the
    /// failing step when it does not, `holds` with the note `certificate-too-large` when the
    /// Certificate exceeds the bound; no proof is `fails`. `None` when no Certificate can be built for
    /// the subject (a Value), which is then judged as any predicate is.
    // @tg: implements:: [[openspec:certified-checking#Certified outcome]]
    // @tg: implements:: [[openspec:certified-checking#Certificate size bound]]
    fn certify(
        &self,
        c: &CertFns,
        live: &Present,
        last: i64,
        o: &Obligation,
        rules: &str,
    ) -> Result<Option<Judgement>, CheckError> {
        let j = |outcome, cert, note: Option<String>| Judgement {
            outcome,
            steps: 0,
            engine: "lean-elpi".into(),
            cert,
            note,
        };
        let frame = frame_input(live, &*self.codec, o, AsOf::Tx(last))?;
        let live = frame.as_ref().unwrap_or(live);
        let bytes = match (c.build)(
            live,
            o,
            last,
            rules,
            o.budget().min(u64::MAX as u128) as u64,
        )? {
            CertBuild::Built(b) => b,
            CertBuild::NoAnswer => return Ok(Some(j(VOutcome::Fails, None, None))),
            CertBuild::Failed(m) => return Ok(Some(j(VOutcome::Error, None, Some(m)))),
            CertBuild::Unsupported => return Ok(None),
        };
        if bytes.len() > MAX_CERTIFICATE_BYTES {
            return Ok(Some(j(
                VOutcome::Holds,
                None,
                Some("certificate-too-large".into()),
            )));
        }
        let horizon = self.store.horizon();
        Ok(Some(match (c.check)(&live.elems, horizon, &bytes)? {
            CertCheck::Passed => j(VOutcome::Certified, Some(bytes), None),
            CertCheck::Failed(m) => j(VOutcome::CertRejected, None, Some(m)),
            CertCheck::Unverifiable(m) => j(
                VOutcome::CertRejected,
                None,
                Some(format!("unverifiable: {m}")),
            ),
            CertCheck::Malformed(m) => j(
                VOutcome::CertRejected,
                None,
                Some(format!("malformed: {m}")),
            ),
        }))
    }

    /// Check the Certificate of a stored Verdict again, in the Frame it was judged in: the live set and,
    /// when its time is at or above the compaction horizon, the versions visible as of that time. A
    /// Certificate below the horizon whose digest no longer matches is `unverifiable`.
    // @tg: implements:: [[openspec:certified-checking#Certificate frame]]
    pub fn recheck(&self, v: &crate::ledger::Verdict) -> Result<Option<CertCheck>, OfflineError> {
        let (Some(cert), Some(c)) = (&v.cert, &self.certs) else {
            return Ok(None);
        };
        let (live, last) = self.snapshot()?;
        let horizon = self.store.horizon();
        let mut old = None;
        if v.judged_at >= horizon {
            if let Ok(view) = self.store.view(AsOf::Tx(v.judged_at)) {
                let mut es = view.scan_all(&ScanPattern::default())?;
                es.sort_by_key(|e| e.id);
                old = Some(Present::new(es));
            }
        }
        let versions = match self.recheck_input(&v.ob, &live, last, old.as_ref(), v.judged_at)? {
            Some(vs) => vs,
            None => union(&live, old.as_ref()),
        };
        Ok(Some((c.check)(&versions, horizon, cert)?))
    }

    /// The Frames of `o` in the live set and as of `t`, together, if each is the Frame its
    /// part of them gives; `None`: the check needs both views whole.
    fn recheck_input(
        &self,
        o: &Obligation,
        live: &Present,
        last: i64,
        old: Option<&Present>,
        t: i64,
    ) -> Result<Option<Vec<Element>>, CheckError> {
        let codec = &*self.codec;
        let Some(now) = frame_input(live, codec, o, AsOf::Tx(last))? else {
            return Ok(None);
        };
        let Some(old) = old else {
            return Ok(Some(now.elems));
        };
        let at = AsOf::Tx(t);
        let Some(then) = frame_input(old, codec, o, at)? else {
            return Ok(None);
        };
        let both = union(&now, Some(&then));
        let part = |f: &dyn Fn(&Element) -> bool| {
            Present::new(both.iter().filter(|e| f(e)).cloned().collect())
        };
        let same = gives(&part(&|e| e.live()), &now.elems, codec, o, AsOf::Tx(last))?
            && gives(&part(&|e| at.visible(e)), &then.elems, codec, o, at)?;
        Ok(same.then_some(both))
    }

    /// One pass: judge pending obligations in batches, each batch judged outside the write transaction
    /// as of the last commit and recorded in one Ledger commit, until none is pending, a stop is
    /// asked, or every pending obligation left has met an infrastructure fault this pass.
    // @tg: implements:: [[openspec:certified-checking#Offline failure never undoes a commit]]
    pub fn pass(&self) -> Result<PassReport, OfflineError> {
        self.pass_for(usize::MAX)
    }

    /// A pass that stops after `max_commits` Ledger commits (a process that stops mid-drain, in a test).
    pub fn pass_for(&self, max_commits: usize) -> Result<PassReport, OfflineError> {
        let mut rep = PassReport::default();
        let mut faulted: HashSet<Obligation> = HashSet::new();
        while !self.stopped() && rep.commits < max_commits {
            let (live, last) = self.snapshot()?;
            let as_of = AsOf::Tx(last);
            let todo: Vec<Obligation> = pending(&live, &*self.codec, as_of)?
                .into_iter()
                .filter(|o| !faulted.contains(o))
                .take(self.batch)
                .collect();
            if todo.is_empty() {
                break;
            }
            let mut results = Vec::new();
            for o in todo {
                if self.stopped() {
                    break;
                }
                let mut judge = |o: &Obligation| {
                    if let (Some(c), Some(rules)) = (&self.certs, lf_source(&live, o.pred)) {
                        if let Some(j) = self.certify(c, &live, last, o, &rules)? {
                            return Ok(j);
                        }
                    }
                    let (outcome, steps) = (self.judge)(&live, as_of, o)?;
                    Ok(Judgement {
                        outcome: VOutcome::of_outcome(outcome),
                        steps,
                        engine: "lean-elpi".into(),
                        cert: None,
                        note: None,
                    })
                };
                match verdict_for(&live, &*self.codec, as_of, last, o.clone(), &mut judge) {
                    Ok(v) => {
                        rep.judged += 1;
                        results.push(v);
                    }
                    Err(e) => {
                        // an infrastructure fault is not an outcome: no Verdict, the obligation stays pending
                        rep.faults += 1;
                        rep.fault_messages.push(e.to_string());
                        faulted.insert(o);
                    }
                }
            }
            if results.is_empty() {
                continue;
            }
            if let Some(f) = &self.before_record {
                f();
            }
            self.record(&results, &mut rep)?;
        }
        Ok(rep)
    }

    /// Record `results` in a Ledger commit built from the newest last commit. The delta is computed
    /// outside the write transaction and used if no commit came between; after a few such misses it is
    /// built inside the transaction. A commit the kernel rejects is rebuilt.
    fn record(
        &self,
        results: &[crate::ledger::Verdict],
        rep: &mut PassReport,
    ) -> Result<(), OfflineError> {
        let mut attempts = 0;
        let mut rebuilds = 0;
        loop {
            attempts += 1;
            let optimistic = attempts <= OPTIMISTIC_ATTEMPTS;
            let (snap, t0) = if optimistic {
                self.snapshot()?
            } else {
                (Present::new(vec![]), 0)
            };
            let delta = if optimistic {
                ledger_delta(&snap, &*self.codec, AsOf::Tx(t0), results)?
            } else {
                Vec::new()
            };
            let mut tx = match self.store.write() {
                Ok(tx) => tx,
                Err(StoreError::WriteBusy) => {
                    std::thread::sleep(Duration::from_millis(1));
                    continue;
                }
                Err(e) => return Err(e.into()),
            };
            let delta = if optimistic && self.store.last_commit() == t0 {
                delta
            } else if optimistic {
                continue;
            } else {
                // inside the transaction: nothing can commit between the snapshot and the commit
                let (cur, t) = self.snapshot()?;
                ledger_delta(&cur, &*self.codec, AsOf::Tx(t), results)?
            };
            let asserted = delta
                .iter()
                .filter(
                    |o| matches!(o, Op::Assert(n) if n.ty == metastrudel_core::vocab::CHK_VERDICT),
                )
                .count();
            if delta.is_empty() {
                rep.dropped += results.len();
                return Ok(());
            }
            for op in &delta {
                match op {
                    Op::Assert(n) => tx.put(n.clone()),
                    Op::Retract(i) => tx.retract(*i),
                }
            }
            match kernel::commit(tx, &self.ledger) {
                Ok(_) => {
                    rep.commits += 1;
                    rep.recorded += asserted;
                    rep.dropped += results.len().saturating_sub(asserted);
                    return Ok(());
                }
                Err(CommitError::Violations(vs)) => {
                    rebuilds += 1;
                    rep.rebuilt += 1;
                    if rebuilds > REBUILDS {
                        return Err(OfflineError::Rejected(format!("{:?}", vs.first())));
                    }
                }
                Err(CommitError::Storage(e)) => return Err(e.into()),
                Err(CommitError::Check(e)) => return Err(e.into()),
            }
        }
    }

    /// Run [`OfflineChecker::pass`] on a thread: once on start (the pending set is recomputed from the
    /// graph), then after every [`OfflineHandle::notify`], until shut down.
    pub fn spawn(self: Arc<Self>) -> OfflineHandle<S> {
        let shared = Arc::new(Shared {
            woken: Mutex::new(true),
            cv: Condvar::new(),
        });
        let s2 = shared.clone();
        let me = self.clone();
        let join = std::thread::spawn(move || loop {
            {
                let mut w = s2.woken.lock().unwrap_or_else(|e| e.into_inner());
                while !*w && !me.stopped() {
                    w = s2.cv.wait(w).unwrap_or_else(|e| e.into_inner());
                }
                if me.stopped() {
                    return;
                }
                *w = false;
            }
            // a failed pass leaves the obligations pending; the next notification tries again
            let _ = me.pass();
        });
        OfflineHandle {
            shared,
            checker: self,
            join: Some(join),
        }
    }
}

struct Shared {
    woken: Mutex<bool>,
    cv: Condvar,
}

/// A running offline checker.
pub struct OfflineHandle<S: Store + 'static> {
    shared: Arc<Shared>,
    checker: Arc<OfflineChecker<S>>,
    join: Option<JoinHandle<()>>,
}

impl<S: Store + 'static> OfflineHandle<S> {
    /// A commit happened: look for pending obligations again.
    pub fn notify(&self) {
        *self.shared.woken.lock().unwrap_or_else(|e| e.into_inner()) = true;
        self.shared.cv.notify_all();
    }

    /// A function to give a [`TxChecker::on_commit`] hook.
    pub fn waker(&self) -> Arc<dyn Fn() + Send + Sync> {
        let s = self.shared.clone();
        Arc::new(move || {
            *s.woken.lock().unwrap_or_else(|e| e.into_inner()) = true;
            s.cv.notify_all();
        })
    }

    /// Stop the thread and wait for it.
    pub fn shutdown(mut self) {
        self.checker.shutdown();
        self.shared.cv.notify_all();
        if let Some(j) = self.join.take() {
            let _ = j.join();
        }
    }
}
