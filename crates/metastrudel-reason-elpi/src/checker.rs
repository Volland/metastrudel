//! The ElpiChecker of change `add-certified-checking` (design D2): it judges the commit-mode
//! obligations of a commit on lean-elpi, each over its own [`FrameView`] with its own exact step
//! budget, on the worker reserved for commit-path checks.
//!
//! It mirrors `elpiViolations` of `lean/Metastrudel/Check/External.lean`: the budgets of the
//! commit-mode obligations are summed first and, past [`MAX_COMMIT_STEPS`], none is judged and each
//! is `external-budget`; otherwise each is judged by `solve(rule_base(p), p M subject, Scope::Ctx(M))`
//! with a step limit of exactly N, an answer limit of one and no deadline, and the result is
//! mapped by the total table below. A `holds` is no violation; the violations form a normalised
//! set, so neither the order of the obligations nor the parallelism of judging shows.
//!
//! | `solve` result | Outcome |
//! |---|---|
//! | `Ok`, an answer, any outcome | `holds` |
//! | `Ok`, no answer, `complete` | `fails` |
//! | `Ok`, no answer, `exhausted` | `budget` |
//! | `Ok`, no answer, `truncated` or `cancelled` | infrastructure fault ([`CheckError::Internal`]) |
//! | `Ok`, no answer, `failed(e)` | infrastructure fault ([`CheckError::Store`]) |
//! | `Err` `unknown-predicate`, `arity`, `non-ground-answer`, `scope-unbound`, `engine` | `error` |
//! | `Err` `host`, `runtime` | infrastructure fault ([`CheckError::Internal`]) |
//!
//! `commit 0` (a missing or unparsable mode, ADR 0064) is `budget` without reading the Frame.

use crate::ElpiReasoner;
use metastrudel_core::check::{
    ob_violation, CheckError, CheckReport, FrameView, Judged, Obligation, Outcome, MAX_COMMIT_STEPS,
};
use metastrudel_core::kernel::{sort_violations, Present};
use metastrudel_core::query::engine::Slot;
use metastrudel_core::query::Codec;
use metastrudel_core::reason::{
    rule_base, Budget, BudgetMeter, CallHandler, CancelToken, CollectFailure, Goal,
    Outcome as SolveOutcome, ReasonError, RuleBase,
};
use metastrudel_core::store::PostDeltaView;
use metastrudel_core::{AsOf, Id, Scope, Term, TxRuleId};
use metastrudel_lean_sys::{Lane, Pool};
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// The ElpiChecker: judges commit-mode obligations on lean-elpi.
// @tg: implements:: [[openspec:certified-checking#Commit-mode judgment]]
pub struct ElpiChecker {
    reasoner: ElpiReasoner,
    codec: Box<dyn Codec + Send + Sync>,
    calls: Option<Arc<dyn CallHandler>>,
    workers: usize,
}

impl ElpiChecker {
    /// On the process-wide Lean pool, on the lane reserved for commit-path checks. `codec` collects
    /// the rule base of each checking predicate.
    pub fn new(codec: Box<dyn Codec + Send + Sync>) -> Result<ElpiChecker, CheckError> {
        let r = ElpiReasoner::new()
            .map_err(|e| CheckError::Internal(format!("infrastructure fault: {e}")))?;
        Ok(ElpiChecker::over(r, codec))
    }

    /// On another pool (a test's, or an embedder's).
    pub fn on(pool: &'static Pool, codec: Box<dyn Codec + Send + Sync>) -> ElpiChecker {
        ElpiChecker::over(ElpiReasoner::on(pool), codec)
    }

    fn over(r: ElpiReasoner, codec: Box<dyn Codec + Send + Sync>) -> ElpiChecker {
        ElpiChecker {
            reasoner: r.forced().on_lane(Lane::Reserved),
            codec,
            calls: None,
            workers: std::thread::available_parallelism().map_or(1, |n| n.get()),
        }
    }

    /// Run on the offline lane of the pool, as the offline checker does, so its judgments never hold
    /// the worker a commit waits for.
    pub fn offline(mut self) -> ElpiChecker {
        self.reasoner = self.reasoner.on_lane(Lane::Offline);
        self
    }

    /// Another slice size: configuration, so it changes neither the outcome nor the steps used.
    pub fn with_slice(mut self, slice: u64) -> ElpiChecker {
        self.reasoner = self.reasoner.with_slice(slice);
        self
    }

    /// Serve `metastrudel.call` and `of` from `calls` (a checking predicate that Calls another
    /// engine's relation or types a Value); without it such a Call is a host error.
    pub fn with_calls(mut self, calls: Arc<dyn CallHandler>) -> ElpiChecker {
        self.calls = Some(calls);
        self
    }

    /// Judge in at most `n` threads at once (the reserved lane serialises the Lean work).
    pub fn with_workers(mut self, n: usize) -> ElpiChecker {
        self.workers = n.max(1);
        self
    }

    /// The report for the commit-mode obligations among `obs`, judged over the post-delta view;
    /// offline obligations pass through. An infrastructure fault is an `Err`.
    // @tg: implements:: [[openspec:certified-checking#Infrastructure faults are not outcomes]]
    pub fn judge(
        &self,
        view: &PostDeltaView<'_>,
        obs: &[Obligation],
    ) -> Result<CheckReport, CheckError> {
        self.judge_live(view.live(), AsOf::Tx(view.tx()), obs)
    }

    /// The same over the live Elements `live`, read as of `as_of`.
    // @tg: implements:: [[openspec:certified-checking#Aggregate commit budget]]
    // @tg: implements:: [[openspec:certified-checking#Fuel is counted per obligation]]
    pub fn judge_live(
        &self,
        live: &Present,
        as_of: AsOf,
        obs: &[Obligation],
    ) -> Result<CheckReport, CheckError> {
        // obligations form a set
        let mut seen = HashSet::new();
        let commit: Vec<&Obligation> = obs
            .iter()
            .filter(|o| o.is_commit() && seen.insert(*o))
            .collect();
        let sum: u128 = commit.iter().map(|o| o.budget()).sum();
        if sum > MAX_COMMIT_STEPS {
            let vs = commit
                .iter()
                .map(|o| ob_violation(TxRuleId::ExternalBudget, o))
                .collect();
            return Ok(CheckReport {
                violations: sort_violations(vs),
                judged: vec![],
            });
        }
        let results = self.judge_all(live, as_of, &commit);
        let mut violations = Vec::new();
        let mut judged = Vec::new();
        for (o, r) in commit.iter().zip(results) {
            let (outcome, steps) = r?;
            if let Some(rule) = rule_of(outcome) {
                violations.push(ob_violation(rule, o));
            }
            judged.push(Judged {
                obligation: (*o).clone(),
                outcome,
                steps,
            });
        }
        judged.sort_by_key(|j| {
            (
                j.obligation.carrier,
                j.obligation.refined,
                j.obligation.pred,
                j.obligation.ctx,
            )
        });
        Ok(CheckReport {
            violations: sort_violations(violations),
            judged,
        })
    }

    /// Judge one obligation as of `as_of` over `live`, with its own budget (`N` steps): the outcome
    /// and the steps used. Offline obligations are judged the same way, with the budget of their
    /// mode (the offline checker's call, design D7).
    pub fn judge_one(
        &self,
        live: &Present,
        as_of: AsOf,
        o: &Obligation,
    ) -> Result<(Outcome, u64), CheckError> {
        if o.budget() == 0 {
            // `commit 0`: a missing or unparsable mode fails closed without a solve
            return Ok((Outcome::Budget, 0));
        }
        let frame = FrameView::build(live, &*self.codec, o, as_of)?;
        let goal = Goal {
            pred: o.pred,
            args: vec![Slot::Term(Term::Ref(o.ctx)), Slot::Term(o.subject.clone())],
        };
        let rules: RuleBase = match rule_base(&frame, &*self.codec, goal.clause()) {
            Ok(rb) => rb,
            // a rule base that does not decode ends the solve `error`
            Err(CollectFailure::Error(_)) => return Ok((Outcome::Error, 0)),
            Err(CollectFailure::Failed(e)) => return Err(CheckError::Store(e)),
        };
        let meter = BudgetMeter::new(Budget {
            steps: o.budget().min(u64::MAX as u128) as u64,
            deadline: None,
            max_answers: Some(1),
            max_versions: u64::MAX,
        });
        let cancel = CancelToken::new();
        let r = self.reasoner.solve_with(
            &rules,
            &goal,
            Scope::Ctx(o.ctx),
            &frame,
            &meter,
            &cancel,
            self.calls.as_deref(),
        );
        let steps = meter.steps_used();
        map_result(r).map(|out| (out, steps))
    }

    /// Each obligation judged, in parallel, in the order of `commit`.
    fn judge_all(
        &self,
        live: &Present,
        as_of: AsOf,
        commit: &[&Obligation],
    ) -> Vec<Result<(Outcome, u64), CheckError>> {
        let next = AtomicUsize::new(0);
        let slots: Mutex<Vec<Option<Result<(Outcome, u64), CheckError>>>> =
            Mutex::new((0..commit.len()).map(|_| None).collect());
        let n = self.workers.min(commit.len()).max(1);
        std::thread::scope(|s| {
            for _ in 0..n {
                s.spawn(|| loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(o) = commit.get(i) else { break };
                    let r = self.judge_one(live, as_of, o);
                    slots.lock().expect("no panic holds the lock")[i] = Some(r);
                });
            }
        });
        slots
            .into_inner()
            .expect("no panic holds the lock")
            .into_iter()
            .map(|r| r.expect("every obligation was judged"))
            .collect()
    }
}

/// The violation rule of an outcome; `holds` has none.
// @tg: implements:: [[openspec:certified-checking#Budget exhaustion rejects the commit]]
fn rule_of(o: Outcome) -> Option<TxRuleId> {
    match o {
        Outcome::Holds => None,
        Outcome::Fails => Some(TxRuleId::ExternalFails),
        Outcome::Budget => Some(TxRuleId::ExternalBudget),
        Outcome::Error => Some(TxRuleId::ExternalError),
    }
}

/// The total outcome table over a `solve` result (design D2).
// @tg: implements:: [[openspec:certified-checking#Judgment outcomes]]
pub fn map_result(
    r: Result<metastrudel_core::reason::Solutions, ReasonError>,
) -> Result<Outcome, CheckError> {
    match r {
        Ok(sol) if !sol.answers.is_empty() => Ok(Outcome::Holds),
        Ok(sol) => match sol.outcome {
            SolveOutcome::Complete => Ok(Outcome::Fails),
            SolveOutcome::Exhausted => Ok(Outcome::Budget),
            SolveOutcome::Truncated => Err(CheckError::Internal(
                "a solve with an answer limit of one was truncated without an answer".into(),
            )),
            SolveOutcome::Cancelled => Err(CheckError::Internal(
                "a commit-path solve was cancelled".into(),
            )),
            SolveOutcome::Failed(e) => Err(CheckError::Store(e)),
        },
        Err(ReasonError::UnknownPredicate(_))
        | Err(ReasonError::Arity { .. })
        | Err(ReasonError::NonGroundAnswer(_))
        | Err(ReasonError::ScopeUnbound(_))
        | Err(ReasonError::ExternalUnderNegation { .. })
        | Err(ReasonError::Engine(_)) => Ok(Outcome::Error),
        Err(e @ ReasonError::Host(_)) | Err(e @ ReasonError::Runtime(_)) => {
            Err(CheckError::Internal(format!("infrastructure fault: {e}")))
        }
    }
}

/* ---------- Certificates (design D8) ---------- */

/// The result of building a Certificate.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CertBuild {
    /// The Certificate's bytes.
    Built(Vec<u8>),
    /// The LF solve found no proof.
    NoAnswer,
    /// The solve or the export failed, with lean-elpi's message.
    Failed(String),
    /// The subject is a Value: the goal syntax of an LF Value subject is not wired (a known gap).
    Unsupported,
}

/// The result of checking a Certificate in the Lean kernel.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CertCheck {
    Passed,
    /// A step failed: its name and message (`proof: ...`).
    Failed(String),
    /// The Frame cannot be rebuilt: the time judged is below the compaction horizon.
    Unverifiable(String),
    Malformed(String),
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 {
        return None;
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok())
        .collect()
}

/// One Certificate call at a time in a process. Lean's `importModules` of a fresh environment reads
/// and writes process-wide state (`enableInitializersExecution`, the search path), and two such imports
/// on different workers at once fail with `must be run before calling importModules`; a Certificate
/// check is rare and short next to the solve it follows, so the calls queue.
static CERT_LOCK: Mutex<()> = Mutex::new(());

impl ElpiChecker {
    fn cert_reply(
        &self,
        f: metastrudel_lean_sys::EntryPoint,
        req: Vec<metastrudel_codec::wire::Payload>,
    ) -> Result<(u128, String), CheckError> {
        use metastrudel_codec::wire::Payload;
        let _one_at_a_time = CERT_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let out = self
            .reasoner
            .raw_call(f, req)
            .map_err(|e| CheckError::Internal(format!("infrastructure fault: {e}")))?;
        match out.as_slice() {
            [Payload::Ids(s), Payload::Text(t)] if s.len() == 1 => Ok((s[0].0, t.clone())),
            _ => Err(CheckError::Internal(
                "infrastructure fault: the certificate reply is malformed".into(),
            )),
        }
    }

    /// Build the Certificate of `o` judged at `judged_at` over the live Elements `live`: lean-elpi runs
    /// the LF predicate `rules` (the source on its Atom) for the goal, with at most `steps` steps, and
    /// the Lean side exports the declarations and the proof. Deterministic: the same inputs give equal
    /// bytes.
    // @tg: implements:: [[openspec:certified-checking#Certificate content]]
    // @tg: implements:: [[openspec:certified-checking#LF checking predicates]]
    pub fn build_certificate(
        &self,
        live: &Present,
        o: &Obligation,
        judged_at: i64,
        rules: &str,
        steps: u64,
    ) -> Result<CertBuild, CheckError> {
        use metastrudel_codec::wire::Payload;
        let Term::Ref(s) = &o.subject else {
            return Ok(CertBuild::Unsupported);
        };
        let goal = format!(
            "holds_{} (mkid {}) (tref (mkid {}))",
            o.pred.0, o.ctx.0, s.0
        );
        let mut subj = Vec::new();
        metastrudel_core::codec::enc_term(&mut subj, &o.subject);
        let budget = o.budget() as u128;
        let req = vec![
            Payload::Elements(live.elems.clone()),
            Payload::Text(rules.to_string()),
            Payload::Text(goal),
            Payload::Ids(vec![
                o.pred,
                o.ctx,
                o.carrier,
                o.refined,
                Id(judged_at.max(0) as u128),
                Id(steps as u128),
                Id(budget),
            ]),
            Payload::Text(hex(&subj)),
        ];
        let (status, text) = self.cert_reply(metastrudel_lean_sys::metastrudel_cert_build, req)?;
        Ok(match status {
            0 => match unhex(&text) {
                Some(b) => CertBuild::Built(b),
                None => CertBuild::Failed("the Certificate is not hex".into()),
            },
            1 => CertBuild::NoAnswer,
            _ => CertBuild::Failed(text),
        })
    }

    /// Check `cert` in the Lean kernel against the Elements `versions` (the live set, and for a stale
    /// Certificate the versions visible as of its transaction time) with the store's compaction
    /// `horizon`.
    // @tg: implements:: [[openspec:certified-checking#Certificates are checked by the Lean kernel]]
    // @tg: implements:: [[openspec:certified-checking#Certificate frame]]
    pub fn check_certificate(
        &self,
        versions: &[metastrudel_core::Element],
        horizon: i64,
        cert: &[u8],
    ) -> Result<CertCheck, CheckError> {
        use metastrudel_codec::wire::Payload;
        let req = vec![
            Payload::Elements(versions.to_vec()),
            Payload::Ids(vec![Id(horizon.max(0) as u128)]),
            Payload::Text(hex(cert)),
        ];
        let (status, text) = self.cert_reply(metastrudel_lean_sys::metastrudel_cert_check, req)?;
        Ok(match status {
            0 => CertCheck::Passed,
            1 => CertCheck::Failed(text),
            3 => CertCheck::Unverifiable(text),
            _ => CertCheck::Malformed(text),
        })
    }
}
