//! Verdicts in the Ledger (`lean/Metastrudel/Check/Ledger.lean` and `Drain.lean`, design D6): the
//! encoding of a Verdict as an Atom homed in `chk:Ledger` with one Link per field, reading one
//! back, currency by frame digest, the pending obligations, the Ledger delta of a drain and the
//! Verdict query API.

use crate::obligations::live_obligations;
use metastrudel_core::check::{FrameView, Mode, Obligation, Outcome};
use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{Delta, Op, Present};
use metastrudel_core::query::Codec;
use metastrudel_core::store::CheckError;
use metastrudel_core::vocab::*;
use metastrudel_core::{AsOf, Element, Id, Interval, NewElement, Term, Timestamp, Value};

/// The outcome a Verdict records.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum VOutcome {
    Holds,
    Certified,
    Fails,
    Budget,
    Error,
    CertRejected,
}

impl VOutcome {
    pub fn name(self) -> &'static str {
        match self {
            VOutcome::Holds => "holds",
            VOutcome::Certified => "certified",
            VOutcome::Fails => "fails",
            VOutcome::Budget => "budget",
            VOutcome::Error => "error",
            VOutcome::CertRejected => "cert-rejected",
        }
    }
    pub fn of_name(s: &str) -> Option<VOutcome> {
        [
            VOutcome::Holds,
            VOutcome::Certified,
            VOutcome::Fails,
            VOutcome::Budget,
            VOutcome::Error,
            VOutcome::CertRejected,
        ]
        .into_iter()
        .find(|o| o.name() == s)
    }
    /// A judge's answer as the Verdict outcome.
    pub fn of_outcome(o: Outcome) -> VOutcome {
        match o {
            Outcome::Holds => VOutcome::Holds,
            Outcome::Fails => VOutcome::Fails,
            Outcome::Budget => VOutcome::Budget,
            Outcome::Error => VOutcome::Error,
        }
    }
    /// Whether a commit-mode or offline predicate counts as satisfied: `holds` or `certified`.
    pub fn is_pass(self) -> bool {
        matches!(self, VOutcome::Holds | VOutcome::Certified)
    }
}

/// A Verdict of the offline checker. `ob` carries the offline budget N as `limit`.
// @tg: implements:: [[openspec:certified-checking#Verdict records]]
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Verdict {
    pub id: Id,
    pub ob: Obligation,
    pub judged_at: Timestamp,
    pub frame_digest: Vec<u8>,
    pub outcome: VOutcome,
    pub steps: u64,
    pub limit: u64,
    pub engine: String,
    pub cert: Option<Vec<u8>>,
    pub note: Option<String>,
}

const WHOLE: Interval = Interval::ALWAYS;

/// A counter-kind id from a hash: bit 127 clear and above the reserved range (hashed ids are for
/// content-addressed Elements only): `hashToId h % (2^127 - 2^16) + 2^16`.
fn counter_id(h: &[u8]) -> Id {
    let mut b = [0u8; 16];
    for (i, x) in h.iter().take(16).enumerate() {
        b[i] = *x;
    }
    let n = u128::from_be_bytes(b) % Id::KIND_BIT + Id::KIND_BIT;
    Id(n % (Id::KIND_BIT - Id::RESERVED_END) + Id::RESERVED_END)
}

fn enc_id(out: &mut Vec<u8>, i: Id) {
    out.extend_from_slice(&i.0.to_be_bytes());
}

/// `vlinkId`: the id of the Link of type `t` from the Verdict `v`.
pub fn vlink_id(v: Id, t: Id) -> Id {
    let mut b = Vec::new();
    enc_id(&mut b, v);
    enc_id(&mut b, t);
    counter_id(&blake3(&b))
}

/// `verdictId`: the id of the Verdict recorded at `t` for `o`.
pub fn verdict_id(o: &Obligation, t: Timestamp) -> Id {
    let mut b = Vec::new();
    for i in [o.pred, o.ctx, o.carrier, o.refined] {
        enc_id(&mut b, i);
    }
    metastrudel_core::codec::enc_term(&mut b, &o.subject);
    let (tag, n) = match o.mode {
        Mode::Commit(n) => (0u8, n),
        Mode::Offline(n) => (1u8, n),
    };
    b.push(tag);
    b.extend_from_slice(&n.to_be_bytes());
    metastrudel_core::codec::enc_interval(
        &mut b,
        &Interval {
            start: t,
            end: None,
        },
    );
    counter_id(&blake3(&b))
}

fn live_valid(live: &Present, x: Id) -> Interval {
    live.find(x).map_or(WHOLE, |e| e.valid)
}

/// `verdictOps`: the Atom of `v` and its Links. A Link to an Element has that Element's live valid
/// interval, every other Link the Verdict's, valid from the minimum Timestamp, open.
// @tg: implements:: [[openspec:certified-checking#Verdict valid intervals]]
// @tg: implements:: [[openspec:certified-checking#Verdict values]]
pub fn verdict_ops(live: &Present, v: &Verdict) -> Vec<Op> {
    let lk = |t: Id, o: Term| {
        let valid = match &o {
            Term::Ref(x) => live_valid(live, *x),
            Term::Val(_) => WHOLE,
        };
        Op::Assert(NewElement {
            id: vlink_id(v.id, t),
            home: CHK_LEDGER,
            ty: t,
            link: Some((v.id, o)),
            valid: Some(valid),
        })
    };
    let mut ops = vec![
        Op::Assert(NewElement {
            id: v.id,
            home: CHK_LEDGER,
            ty: CHK_VERDICT,
            link: None,
            valid: Some(WHOLE),
        }),
        lk(CHK_CARRIER, Term::Ref(v.ob.carrier)),
        lk(CHK_SUBJECT, v.ob.subject.clone()),
        lk(CHK_CONTEXT, Term::Ref(v.ob.ctx)),
        lk(CHK_REFINED, Term::Ref(v.ob.refined)),
        lk(CHK_PREDICATE, Term::Ref(v.ob.pred)),
        lk(CHK_JUDGED_AT, Term::Val(Value::Time(v.judged_at))),
        lk(CHK_OUTCOME, Term::Val(Value::str(v.outcome.name()))),
        lk(CHK_STEPS, Term::Val(Value::Int(v.steps as i64))),
        lk(CHK_STEP_LIMIT, Term::Val(Value::Int(v.limit as i64))),
        lk(CHK_ENGINE, Term::Val(Value::str(&v.engine))),
        lk(
            CHK_FRAME_DIGEST,
            Term::Val(Value::Bytes(v.frame_digest.clone())),
        ),
    ];
    if let Some(c) = &v.cert {
        ops.push(lk(CHK_CERTIFICATE, Term::Val(Value::Bytes(c.clone()))));
    }
    if let Some(n) = &v.note {
        ops.push(lk(CHK_NOTE, Term::Val(Value::str(n))));
    }
    ops
}

/// The object of the first live Link of type `t` from `x`.
fn obj_of(live: &Present, x: Id, t: Id) -> Option<&Term> {
    live.elems
        .iter()
        .find(|e| e.ty == t && e.subject() == Some(x))
        .and_then(|e| e.object())
}

fn ref_of(t: Option<&Term>) -> Option<Id> {
    match t {
        Some(Term::Ref(x)) => Some(*x),
        _ => None,
    }
}

fn nat_of(t: Option<&Term>) -> Option<u64> {
    match t {
        Some(Term::Val(Value::Int(i))) if *i >= 0 => Some(*i as u64),
        _ => None,
    }
}

fn str_of(t: Option<&Term>) -> Option<String> {
    match t {
        Some(Term::Val(Value::Str(s))) => Some(s.to_string()),
        _ => None,
    }
}

/// `verdictOf?`: the Verdict an Atom of type `chk:Verdict` stands for, if its Links read.
pub fn verdict_of(live: &Present, e: &Element) -> Option<Verdict> {
    let o = |t| obj_of(live, e.id, t);
    let carrier = ref_of(o(CHK_CARRIER))?;
    let subject = o(CHK_SUBJECT)?.clone();
    let ctx = ref_of(o(CHK_CONTEXT))?;
    let refined = ref_of(o(CHK_REFINED))?;
    let pred = ref_of(o(CHK_PREDICATE))?;
    let judged_at = match o(CHK_JUDGED_AT) {
        Some(Term::Val(Value::Time(t))) => *t,
        _ => return None,
    };
    let outcome = VOutcome::of_name(&str_of(o(CHK_OUTCOME))?)?;
    let steps = nat_of(o(CHK_STEPS))?;
    let limit = nat_of(o(CHK_STEP_LIMIT))?;
    let engine = str_of(o(CHK_ENGINE))?;
    let digest = match o(CHK_FRAME_DIGEST) {
        Some(Term::Val(Value::Bytes(b))) => b.clone(),
        _ => return None,
    };
    Some(Verdict {
        id: e.id,
        ob: Obligation {
            pred,
            mode: Mode::Offline(limit as u128),
            ctx,
            carrier,
            subject,
            refined,
        },
        judged_at,
        frame_digest: digest,
        outcome,
        steps,
        limit,
        engine,
        cert: match o(CHK_CERTIFICATE) {
            Some(Term::Val(Value::Bytes(b))) => Some(b.clone()),
            _ => None,
        },
        note: str_of(o(CHK_NOTE)),
    })
}

/// `liveVerdicts`: the live Verdicts, in the order of the live set.
// @tg: implements:: [[openspec:certified-checking#Verdict records]]
pub fn live_verdicts(live: &Present) -> Vec<Verdict> {
    live.elems
        .iter()
        .filter(|e| e.ty == CHK_VERDICT && e.home == CHK_LEDGER)
        .filter_map(|e| verdict_of(live, e))
        .collect()
}

/// The frame digest of `o` over `live`.
pub fn frame_digest(
    live: &Present,
    codec: &dyn Codec,
    o: &Obligation,
    as_of: AsOf,
) -> Result<Vec<u8>, CheckError> {
    Ok(FrameView::build(live, codec, o, as_of)?.digest())
}

/// The frame digests of one graph, by (Context, checking predicate): a Frame depends on those two alone,
/// so the obligations of one Context share it.
pub struct Digests<'a> {
    live: &'a Present,
    codec: &'a dyn Codec,
    as_of: AsOf,
    memo: std::cell::RefCell<std::collections::HashMap<(Id, Id), Vec<u8>>>,
}

impl<'a> Digests<'a> {
    pub fn new(live: &'a Present, codec: &'a dyn Codec, as_of: AsOf) -> Digests<'a> {
        Digests {
            live,
            codec,
            as_of,
            memo: Default::default(),
        }
    }
    /// The digest of the Frame of `o`.
    pub fn of(&self, o: &Obligation) -> Result<Vec<u8>, CheckError> {
        let key = (o.ctx, o.pred);
        if let Some(d) = self.memo.borrow().get(&key) {
            return Ok(d.clone());
        }
        let d = frame_digest(self.live, self.codec, o, self.as_of)?;
        self.memo.borrow_mut().insert(key, d.clone());
        Ok(d)
    }
    fn current(&self, v: &Verdict) -> Result<bool, CheckError> {
        Ok(self.of(&v.ob)? == v.frame_digest)
    }
}

/// `current.check`: the digest of the Verdict's obligation's Frame at the last commit is the one it
/// stores (ADR 0070). Only the live set is read, so compaction cannot change the answer.
// @tg: implements:: [[openspec:certified-checking#Verdict currency]]
pub fn current(
    live: &Present,
    codec: &dyn Codec,
    v: &Verdict,
    as_of: AsOf,
) -> Result<bool, CheckError> {
    Ok(frame_digest(live, codec, &v.ob, as_of)? == v.frame_digest)
}

fn is_offline(o: &Obligation) -> bool {
    !o.is_commit()
}

/// The Link types a Verdict carries exactly once and at most once.
const REQUIRED: [Id; 11] = [
    CHK_CARRIER,
    CHK_SUBJECT,
    CHK_CONTEXT,
    CHK_REFINED,
    CHK_PREDICATE,
    CHK_JUDGED_AT,
    CHK_OUTCOME,
    CHK_STEPS,
    CHK_STEP_LIMIT,
    CHK_ENGINE,
    CHK_FRAME_DIGEST,
];
const OPTIONAL: [Id; 2] = [CHK_CERTIFICATE, CHK_NOTE];

fn ledger_links(live: &Present, x: Id, t: Id) -> usize {
    live.elems
        .iter()
        .filter(|e| e.ty == t && e.subject() == Some(x) && e.home == CHK_LEDGER)
        .count()
}

/// `completeB`: the Link set of "Verdict records".
pub fn complete(live: &Present, v: &Verdict) -> bool {
    REQUIRED.iter().all(|t| ledger_links(live, v.id, *t) == 1)
        && OPTIONAL.iter().all(|t| ledger_links(live, v.id, *t) <= 1)
}

/// `pending`: the live offline obligations with no current, complete Verdict. A current Verdict that is
/// not complete does not settle its obligation: the drain retracts it, so it is judged again.
// @tg: implements:: [[openspec:certified-checking#Pending obligations are recomputed]]
pub fn pending(
    live: &Present,
    codec: &dyn Codec,
    as_of: AsOf,
) -> Result<Vec<Obligation>, CheckError> {
    pending_in(live, &Digests::new(live, codec, as_of))
}

fn pending_in(live: &Present, d: &Digests) -> Result<Vec<Obligation>, CheckError> {
    let verdicts = live_verdicts(live);
    let mut out = Vec::new();
    for o in live_obligations(live).into_iter().filter(is_offline) {
        let mut has = false;
        for v in verdicts.iter().filter(|v| v.ob == o) {
            if complete(live, v) && d.current(v)? {
                has = true;
                break;
            }
        }
        if !has {
            out.push(o);
        }
    }
    Ok(out)
}

/// `keptVerdicts`: live, complete, current, for a live offline obligation, and the first such
/// Verdict of that obligation.
fn kept_verdicts(live: &Present, d: &Digests) -> Result<Vec<Id>, CheckError> {
    let obs = live_obligations(live);
    let mut kept: Vec<Verdict> = Vec::new();
    for v in live_verdicts(live) {
        if complete(live, &v) && is_offline(&v.ob) && obs.contains(&v.ob) && d.current(&v)? {
            kept.push(v);
        }
    }
    let mut ids = Vec::new();
    for (i, v) in kept.iter().enumerate() {
        if kept.iter().position(|w| w.ob == v.ob) == Some(i) {
            ids.push(v.id);
        }
    }
    Ok(ids)
}

/// What a judge answered for a pending obligation: the Verdict's outcome, steps used, engine, and
/// optionally a Certificate and a note.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Judgement {
    pub outcome: VOutcome,
    pub steps: u64,
    pub engine: String,
    pub cert: Option<Vec<u8>>,
    pub note: Option<String>,
}

/// The Verdicts `judge` gives the pending obligations `obs`, each judged in the view `live` read as of
/// `as_of`, recorded as judged at `t` with the digest of that view's Frame. A judge that fails with an
/// infrastructure fault fails the call.
pub fn judge_all(
    live: &Present,
    codec: &dyn Codec,
    as_of: AsOf,
    t: Timestamp,
    obs: Vec<Obligation>,
    judge: &mut dyn FnMut(&Obligation) -> Result<Judgement, CheckError>,
) -> Result<Vec<Verdict>, CheckError> {
    let mut out = Vec::new();
    for o in obs {
        out.push(verdict_for(live, codec, as_of, t, o, judge)?);
    }
    Ok(out)
}

/// The Verdict `judge` gives `o`, judged in `live` as of `as_of` and recorded at `t`.
// @tg: implements:: [[openspec:certified-checking#Judgments are replayable]]
pub fn verdict_for(
    live: &Present,
    codec: &dyn Codec,
    as_of: AsOf,
    t: Timestamp,
    o: Obligation,
    judge: &mut dyn FnMut(&Obligation) -> Result<Judgement, CheckError>,
) -> Result<Verdict, CheckError> {
    let j = judge(&o)?;
    Ok(Verdict {
        id: verdict_id(&o, t),
        judged_at: t,
        frame_digest: frame_digest(live, codec, &o, as_of)?,
        outcome: j.outcome,
        steps: j.steps,
        limit: o.budget().min(u64::MAX as u128) as u64,
        engine: j.engine,
        cert: j.cert,
        note: j.note,
        ob: o,
    })
}

/// The Ledger delta that records `results` in the graph `live` (read as of `as_of`): it retracts every
/// live Verdict Atom that is not kept (an orphan, an incomplete or duplicate Verdict, a stale one), and
/// asserts each result whose obligation is still pending. A result whose obligation died, or already
/// has a current Verdict, is dropped; a result that is itself stale on arrival is recorded, and the
/// obligation stays pending.
// @tg: implements:: [[openspec:certified-checking#Stale results are recorded]]
pub fn ledger_delta(
    live: &Present,
    codec: &dyn Codec,
    as_of: AsOf,
    results: &[Verdict],
) -> Result<Delta, CheckError> {
    let d = Digests::new(live, codec, as_of);
    let kept = kept_verdicts(live, &d)?;
    let mut delta: Delta = live
        .elems
        .iter()
        .filter(|e| e.ty == CHK_VERDICT && e.home == CHK_LEDGER && !kept.contains(&e.id))
        .map(|e| Op::Retract(e.id))
        .collect();
    let pend = pending_in(live, &d)?;
    for v in results {
        if pend.contains(&v.ob) && live.find(v.id).is_none() {
            delta.extend(verdict_ops(live, v));
        }
    }
    Ok(delta)
}

/// `drain`: the delta of one Ledger commit at `t`: it retracts every live Verdict Atom that is not
/// kept, and asserts one Verdict for each pending obligation, judged by `judge` in the judging view
/// of `live`.
// @tg: implements:: [[openspec:certified-checking#Offline checker drains to quiescence]]
// @tg: implements:: [[openspec:certified-checking#Ledger commits keep Verdicts current]]
pub fn drain(
    live: &Present,
    codec: &dyn Codec,
    as_of: AsOf,
    t: Timestamp,
    judge: &mut dyn FnMut(&Obligation) -> Result<Judgement, CheckError>,
) -> Result<Delta, CheckError> {
    let obs = pending(live, codec, as_of)?;
    let results = judge_all(live, codec, as_of, t, obs, judge)?;
    ledger_delta(live, codec, as_of, &results)
}

/* ---------- queries ---------- */

/// A Verdict with its currency, for the query API.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VerdictRow {
    pub verdict: Verdict,
    pub current: bool,
}

/// The filter of a Verdict listing: each given field must match.
#[derive(Clone, Default, Debug)]
pub struct VerdictFilter {
    pub ctx: Option<Id>,
    pub carrier: Option<Id>,
    pub pred: Option<Id>,
    /// Keep only the Verdicts whose outcome is not `holds` or `certified`.
    pub failing: bool,
    pub outcome: Option<VOutcome>,
}

/// The live Verdicts matching `f`, each marked current or stale, with steps used and step limit.
// @tg: implements:: [[openspec:certified-checking#Verdict queries]]
pub fn list_verdicts(
    live: &Present,
    codec: &dyn Codec,
    as_of: AsOf,
    f: &VerdictFilter,
) -> Result<Vec<VerdictRow>, CheckError> {
    let mut out = Vec::new();
    for v in live_verdicts(live) {
        let b = &v.ob;
        if f.ctx.is_some_and(|x| x != b.ctx)
            || f.carrier.is_some_and(|x| x != b.carrier)
            || f.pred.is_some_and(|x| x != b.pred)
            || f.outcome.is_some_and(|x| x != v.outcome)
            || (f.failing && v.outcome.is_pass())
        {
            continue;
        }
        let cur = current(live, codec, &v, as_of)?;
        out.push(VerdictRow {
            verdict: v,
            current: cur,
        });
    }
    Ok(out)
}

/// A pending obligation with its age (`Check monitoring`): the last commit's transaction time minus
/// the `chk:judgedAt` of its latest Verdict, or minus its carrier's transaction start.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PendingRow {
    pub obligation: Obligation,
    pub age: i128,
}

/// The pending obligations with their pending age at the last commit `last`. `carrier_tx` gives the
/// transaction start of a carrier's live version (a view's `get`).
// @tg: implements:: [[openspec:certified-checking#Check monitoring]]
pub fn pending_with_age(
    live: &Present,
    codec: &dyn Codec,
    as_of: AsOf,
    last: Timestamp,
) -> Result<Vec<PendingRow>, CheckError> {
    let verdicts = live_verdicts(live);
    let mut out = Vec::new();
    for o in pending(live, codec, as_of)? {
        let latest = verdicts
            .iter()
            .filter(|v| v.ob == o)
            .map(|v| v.judged_at)
            .max();
        let since = latest
            .or_else(|| live.find(o.carrier).map(|e| e.tx.start))
            .unwrap_or(last);
        out.push(PendingRow {
            obligation: o,
            age: last as i128 - since as i128,
        });
    }
    Ok(out)
}
