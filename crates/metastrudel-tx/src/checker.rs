//! `TxChecker`: the composed Checker (design D5). `txCheck guard fast elpi` returns the first
//! non-empty result, so a cheap rejection never waits for an expensive one and a checking predicate
//! never runs on data that breaks a typing rule.

use crate::guard::{tx_guard, tx_source};
use crate::obligations::commit_obligations;
use metastrudel_core::check::{Judged, Obligation};
use metastrudel_core::kernel::{sort_violations, Rule, TxRuleId, Violation};
use metastrudel_core::query::{
    Clause, Codec, CodecFailure, Hints, Local, NameEntry, Program, QueryGraph,
};
use metastrudel_core::store::{CheckError, Checker, CommitNotice, PostDeltaView, Reads};
use metastrudel_core::{AsOf, Delta, Element, Id, NewElement};
use metastrudel_reason_elpi::checker::ElpiChecker;
use metastrudel_types::typed::EXT_LINK_TYPE;
use metastrudel_types::FastChecker;
use std::collections::HashSet;
use std::sync::{Arc, Mutex};

/// The name the composed Checker records in its commits.
pub const TX: &str = "tx";

/// Who writes: a client, or the offline checker (a Ledger commit).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Writer {
    Client,
    Ledger,
}

/// A codec shared between the TxChecker (which reads Frames) and its ElpiChecker (which owns a box).
pub struct SharedCodec(pub Arc<dyn Codec + Send + Sync>);

impl Codec for SharedCodec {
    fn parse(
        &self,
        t: &str,
        n: &[NameEntry],
        h: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        self.0.parse(t, n, h)
    }
    fn print(
        &self,
        p: &Program,
        n: &[NameEntry],
        h: Id,
        l: &[Local],
        hs: &[Option<String>],
    ) -> Result<String, CodecFailure> {
        self.0.print(p, n, h, l, hs)
    }
    fn encode(&self, h: Id, p: &Program, l: &[Local]) -> Result<Vec<NewElement>, CodecFailure> {
        self.0.encode(h, p, l)
    }
    fn decode(&self, q: &QueryGraph) -> Result<(Program, Vec<Local>), CodecFailure> {
        self.0.decode(q)
    }
    fn clauses_of(&self, h: Id, p: Id, e: &[Element]) -> Result<Vec<Clause>, CodecFailure> {
        self.0.clauses_of(h, p, e)
    }
    fn clause_heads(&self, h: Id, e: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure> {
        self.0.clause_heads(h, e)
    }
    fn retract_program(&self, h: Id, r: Id, e: &[Element]) -> Result<Delta, CodecFailure> {
        self.0.retract_program(h, r, e)
    }
}

/// The composed Checker, named `tx`: the tx guard, the FastChecker, then the ElpiChecker (or, with
/// no reasoner, the commit-mode obligations reported `external-unavailable`).
// @tg: implements:: [[openspec:certified-checking#Checker composition]]
// @tg: implements:: [[openspec:certified-checking#Composition stays in the Checker step]]
pub struct TxChecker {
    writer: Writer,
    fast: FastChecker,
    elpi: Option<ElpiChecker>,
    codec: SharedCodec,
    judged: Mutex<Vec<Judged>>,
    hook: Option<Arc<dyn Fn() + Send + Sync>>,
}

impl TxChecker {
    /// With the reasoner: an ElpiChecker on the process-wide Lean pool.
    pub fn new(
        writer: Writer,
        codec: Arc<dyn Codec + Send + Sync>,
    ) -> Result<TxChecker, CheckError> {
        let elpi = ElpiChecker::new(Box::new(SharedCodec(codec.clone())))?;
        Ok(TxChecker::with_elpi(writer, codec, Some(elpi)))
    }

    /// With the reasoner, serving `metastrudel.call` and `of` from `calls`: a checking predicate that
    /// Calls another engine's relation or types a Value needs it (the engine's handler, wired by the
    /// embedder).
    pub fn with_calls(
        writer: Writer,
        codec: Arc<dyn Codec + Send + Sync>,
        calls: Arc<dyn metastrudel_core::reason::CallHandler>,
    ) -> Result<TxChecker, CheckError> {
        let elpi = ElpiChecker::new(Box::new(SharedCodec(codec.clone())))?.with_calls(calls);
        Ok(TxChecker::with_elpi(writer, codec, Some(elpi)))
    }

    /// Without a reasoner: every `external` Link and commit-mode obligation is `external-unavailable`
    /// (CC-10), so a store that needs no External predicate commits as before.
    pub fn without_reasoner(writer: Writer, codec: Arc<dyn Codec + Send + Sync>) -> TxChecker {
        TxChecker::with_elpi(writer, codec, None)
    }

    /// With a given ElpiChecker (another pool, a Call handler) or none.
    pub fn with_elpi(
        writer: Writer,
        codec: Arc<dyn Codec + Send + Sync>,
        elpi: Option<ElpiChecker>,
    ) -> TxChecker {
        TxChecker {
            writer,
            fast: FastChecker::within(TX),
            elpi,
            codec: SharedCodec(codec),
            judged: Mutex::new(Vec::new()),
            hook: None,
        }
    }

    /// Call `f` after every commit that changed a version (the offline checker's wake-up).
    pub fn on_commit(mut self, f: Arc<dyn Fn() + Send + Sync>) -> TxChecker {
        self.hook = Some(f);
        self
    }

    /// The commit-mode obligations the last commit judged, each with its outcome and the steps it
    /// used, including those that hold (the monitoring of the last commit). Empty when that commit
    /// stopped before the ElpiChecker.
    // @tg: implements:: [[openspec:certified-checking#Check monitoring]]
    pub fn last_judged(&self) -> Vec<Judged> {
        self.judged
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    }

    /// The part the ElpiChecker plays: its violations, or `unavailable` without one.
    fn elpi_part(&self, view: &PostDeltaView<'_>) -> Result<Vec<Violation>, CheckError> {
        let obs = commit_obligations(view.candidate(), &self.codec, AsOf::Tx(view.tx()))?;
        match &self.elpi {
            Some(e) => {
                let report = e.judge(view, &obs)?;
                *self.judged.lock().unwrap_or_else(|x| x.into_inner()) = report.judged;
                Ok(report.violations)
            }
            None => Ok(unavailable(&obs)),
        }
    }
}

/// `unavailable`: one `external-unavailable` violation per commit-mode obligation: the carrier, then
/// the refined type and the checking predicate sorted by id, with the obligation's Context.
pub fn unavailable(obs: &[Obligation]) -> Vec<Violation> {
    let mut seen = HashSet::new();
    let vs = obs
        .iter()
        .filter(|o| o.is_commit() && seen.insert(*o))
        .map(|o| {
            let mut related = [o.refined, o.pred];
            related.sort();
            let mut elements = vec![o.carrier];
            elements.extend(related);
            Violation {
                source: tx_source(),
                rule: Rule::Tx(TxRuleId::ExternalUnavailable),
                elements,
                context: Some(o.ctx),
            }
        })
        .collect();
    sort_violations(vs)
}

impl Checker for TxChecker {
    fn name(&self) -> &str {
        TX
    }

    /// The infallible form: an infrastructure fault is not an outcome, so it cannot be a violation
    /// either; callers that need the distinction use [`Checker::check`], which `kernel::commit`
    /// does. Here a fault panics rather than accept.
    fn check_delta(
        &self,
        view: &PostDeltaView<'_>,
        delta: &metastrudel_core::kernel::Delta,
    ) -> Vec<Violation> {
        self.check(view, delta)
            .unwrap_or_else(|e| panic!("TxChecker::check_delta: {e}"))
    }

    // @tg: implements:: [[openspec:certified-checking#Offline obligations do not block commit]]
    fn check(
        &self,
        view: &PostDeltaView<'_>,
        delta: &metastrudel_core::kernel::Delta,
    ) -> Result<Vec<Violation>, CheckError> {
        self.judged
            .lock()
            .unwrap_or_else(|x| x.into_inner())
            .clear();
        let guard = tx_guard(
            self.writer == Writer::Ledger,
            view.candidate(),
            self.elpi.is_some(),
            &self.codec,
            AsOf::Tx(view.tx()),
        )?;
        if !guard.is_empty() {
            return Ok(guard);
        }
        let fast = self.fast.check_delta(view, delta);
        if !fast.is_empty() {
            return Ok(fast);
        }
        self.elpi_part(view)
    }

    /// A live `external` Link raises obligations whose Frames can be anywhere;
    /// without one the guard and the ElpiChecker read no more than the
    /// FastChecker.
    // @tg: implements:: [[decisions#A commit reads what its delta reaches]]
    fn reads(&self, view: &PostDeltaView<'_>) -> Reads {
        let c = view.candidate();
        let external = |s: &metastrudel_core::kernel::Present| s.elems.iter().any(|e| e.ty == EXT_LINK_TYPE);
        if external(&c.gg) || external(&c.pp) {
            return Reads::Whole;
        }
        self.fast.reads(view)
    }

    fn committed(&self, notice: &CommitNotice) {
        self.fast.committed(notice);
        if let Some(f) = &self.hook {
            f();
        }
    }
}
