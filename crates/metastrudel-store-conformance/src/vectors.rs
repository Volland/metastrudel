//! The JSON format of `metastrudel-ref` (formats 1 and 2; M0 design D9,
//! add-typing design D10, ADR 0073): requests, replies and vector files, and
//! replay against a pure kernel graph or a store. Replies are built exactly as
//! `lean/Metastrudel/Json.lean` builds them.
//!
//! Format 2 is format 1 with optional entries: a request-level `checker`
//! (`none` or `fast`, default `none`) and, per commit, a `checker` that
//! overrides it, `typed` and `matches` queries and `affected: true`. A reply
//! adds the checker name to each `ok` result, the query answers and the
//! affected set. The store conformance suite replays only vectors whose
//! checkers are all `none`; checker-named vectors are left to their checker.

use base64::{engine::general_purpose::STANDARD as B64, Engine};
use metastrudel_core::identity::{blake3, weak8, HashFn};
use metastrudel_core::kernel::{self, Graph};
use metastrudel_core::pattern;
use metastrudel_core::*;
use serde_json::{json, Map, Value as J};
use smol_str::SmolStr;

/// The format of the M0 corpus (`testvectors/v1`).
pub const FORMAT: u64 = 1;
/// The formats this harness reads.
pub const FORMATS: [u64; 3] = [1, 2, 3];
/// The checker names a format 2 request may give.
pub const CHECKER_NAMES: [&str; 2] = ["none", "fast"];

pub fn hash_named(n: &str) -> Option<HashFn> {
    match n {
        "blake3" => Some(blake3),
        "weak8" => Some(weak8),
        _ => None,
    }
}

/* ---------- encoding ---------- */

pub fn id_j(i: Id) -> J {
    J::String(format!("{:032x}", i.0))
}
fn int_j(i: i128) -> J {
    J::String(i.to_string())
}

pub fn value_j(v: &Value) -> J {
    match v {
        Value::Bool(b) => json!({ "bool": b }),
        Value::Int(i) => json!({ "int": int_j(*i as i128) }),
        Value::Dec(d) => json!({ "dec": { "m": int_j(d.mantissa), "s": d.scale } }),
        Value::Str(s) => json!({ "str": B64.encode(s.as_bytes()) }),
        Value::Bytes(b) => json!({ "bytes": B64.encode(b) }),
        Value::Time(t) => json!({ "time": int_j(*t as i128) }),
        Value::Duration(d) => json!({ "duration": int_j(*d as i128) }),
        Value::Iri(s) => json!({ "iri": B64.encode(s.as_bytes()) }),
    }
}

pub fn term_j(t: &Term) -> J {
    match t {
        Term::Ref(i) => json!({ "ref": id_j(*i) }),
        Term::Val(v) => json!({ "val": value_j(v) }),
    }
}

fn interval_j(i: &Interval) -> J {
    json!({ "start": int_j(i.start as i128), "end": i.end.map(|e| int_j(e as i128)).unwrap_or(J::Null) })
}

fn link_j(l: &Option<(Id, Term)>) -> J {
    match l {
        None => J::Null,
        Some((s, o)) => json!({ "subject": id_j(*s), "object": term_j(o) }),
    }
}

pub fn element_j(e: &Element) -> J {
    json!({ "id": id_j(e.id), "home": id_j(e.home), "type": id_j(e.ty), "link": link_j(&e.link),
            "valid": interval_j(&e.valid), "tx": interval_j(&e.tx), "bytes": B64.encode(codec::encode(e)) })
}

pub fn new_element_j(n: &NewElement) -> J {
    json!({ "id": id_j(n.id), "home": id_j(n.home), "type": id_j(n.ty), "link": link_j(&n.link),
            "valid": n.valid.as_ref().map(interval_j).unwrap_or(J::Null) })
}

pub fn op_j(o: &Op) -> J {
    match o {
        Op::Assert(n) => json!({ "assert": new_element_j(n) }),
        Op::Retract(i) => json!({ "retract": id_j(*i) }),
    }
}

pub fn violation_j(v: &Violation) -> J {
    json!({ "source": match &v.source { Source::Kernel => json!("kernel"), Source::Checker(n) => json!({ "checker": n }) },
            "rule": v.rule.name(), "elements": v.elements.iter().map(|i| id_j(*i)).collect::<Vec<_>>(),
            "context": v.context.map(id_j).unwrap_or(J::Null) })
}

fn ids_j(l: &[Id]) -> J {
    J::Array(l.iter().map(|i| id_j(*i)).collect())
}

/// A commit result as format 1 writes it (no checker name).
pub fn result_j(r: &CommitResult) -> J {
    json!({ "tx": int_j(r.tx as i128), "asserted": ids_j(&r.asserted), "retracted": ids_j(&r.retracted), "noops": ids_j(&r.noops) })
}

/// A commit result as format 2 writes it: format 1 plus the checker name.
pub fn result_j2(r: &CommitResult) -> J {
    let mut j = result_j(r);
    j["checker"] = json!(r.checker);
    j
}

/* ---------- decoding ---------- */

pub type R<T> = Result<T, String>;

fn get<'a>(j: &'a J, k: &str) -> Option<&'a J> {
    match j.get(k) {
        None | Some(J::Null) => None,
        Some(v) => Some(v),
    }
}
fn req<'a>(j: &'a J, k: &str) -> R<&'a J> {
    get(j, k).ok_or_else(|| format!("missing {k} in {j}"))
}
pub fn parse_id(j: &J) -> R<Id> {
    let s = j.as_str().ok_or("id must be a string")?;
    if s.len() != 32 {
        return Err(format!("id must be 32 hex digits: {s}"));
    }
    u128::from_str_radix(s, 16)
        .map(Id)
        .map_err(|e| e.to_string())
}
fn parse_int(j: &J) -> R<i128> {
    j.as_str()
        .ok_or("int must be a decimal string")?
        .parse::<i128>()
        .map_err(|e| e.to_string())
}
fn parse_i64(j: &J) -> R<i64> {
    i64::try_from(parse_int(j)?).map_err(|e| e.to_string())
}
fn parse_b64(j: &J) -> R<Vec<u8>> {
    B64.decode(j.as_str().ok_or("base64 must be a string")?)
        .map_err(|e| e.to_string())
}
fn parse_utf8(j: &J) -> R<SmolStr> {
    String::from_utf8(parse_b64(j)?)
        .map(SmolStr::new)
        .map_err(|e| e.to_string())
}

pub fn parse_value(j: &J) -> R<Value> {
    if let Some(v) = get(j, "bool") {
        return Ok(Value::Bool(v.as_bool().ok_or("bool")?));
    }
    if let Some(v) = get(j, "int") {
        return Ok(Value::Int(parse_i64(v)?));
    }
    if let Some(v) = get(j, "dec") {
        let s = req(v, "s")?.as_u64().ok_or("dec scale")?;
        return Ok(Value::Dec(Dec {
            mantissa: parse_int(req(v, "m")?)?,
            scale: u8::try_from(s).map_err(|e| e.to_string())?,
        }));
    }
    if let Some(v) = get(j, "str") {
        return Ok(Value::Str(parse_utf8(v)?));
    }
    if let Some(v) = get(j, "bytes") {
        return Ok(Value::Bytes(parse_b64(v)?));
    }
    if let Some(v) = get(j, "time") {
        return Ok(Value::Time(parse_i64(v)?));
    }
    if let Some(v) = get(j, "duration") {
        return Ok(Value::Duration(parse_i64(v)?));
    }
    if let Some(v) = get(j, "iri") {
        return Ok(Value::Iri(parse_utf8(v)?));
    }
    Err(format!("bad value {j}"))
}

pub fn parse_term(j: &J) -> R<Term> {
    if let Some(v) = get(j, "ref") {
        return Ok(Term::Ref(parse_id(v)?));
    }
    if let Some(v) = get(j, "val") {
        return Ok(Term::Val(parse_value(v)?));
    }
    Err(format!("bad term {j}"))
}

fn parse_interval(j: &J) -> R<Interval> {
    Ok(Interval {
        start: parse_i64(req(j, "start")?)?,
        end: get(j, "end").map(parse_i64).transpose()?,
    })
}

fn parse_link(j: &J) -> R<Option<(Id, Term)>> {
    match get(j, "link") {
        None => Ok(None),
        Some(l) => Ok(Some((
            parse_id(req(l, "subject")?)?,
            parse_term(req(l, "object")?)?,
        ))),
    }
}

pub fn parse_new(j: &J) -> R<NewElement> {
    Ok(NewElement {
        id: parse_id(req(j, "id")?)?,
        home: parse_id(req(j, "home")?)?,
        ty: parse_id(req(j, "type")?)?,
        link: parse_link(j)?,
        valid: get(j, "valid").map(parse_interval).transpose()?,
    })
}

pub fn parse_element(j: &J) -> R<Element> {
    Ok(Element {
        id: parse_id(req(j, "id")?)?,
        home: parse_id(req(j, "home")?)?,
        ty: parse_id(req(j, "type")?)?,
        link: parse_link(j)?,
        valid: parse_interval(req(j, "valid")?)?,
        tx: parse_interval(req(j, "tx")?)?,
    })
}

pub fn parse_op(j: &J) -> R<Op> {
    if let Some(v) = get(j, "assert") {
        return Ok(Op::Assert(parse_new(v)?));
    }
    if let Some(v) = get(j, "retract") {
        return Ok(Op::Retract(parse_id(v)?));
    }
    Err(format!("bad op {j}"))
}

/// An as-of in a request: an explicit transaction time or the last commit, and an optional valid time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AsOfSpec {
    pub tx: Option<i64>,
    pub valid: Option<i64>,
}

pub fn parse_as_of(j: &J) -> R<AsOfSpec> {
    let tx = match req(j, "tx")? {
        J::String(s) if s == "last" => None,
        v => Some(parse_i64(v)?),
    };
    Ok(AsOfSpec {
        tx,
        valid: get(j, "valid").map(parse_i64).transpose()?,
    })
}

pub fn as_of_j(a: &AsOfSpec) -> J {
    let mut m = Map::new();
    m.insert(
        "tx".into(),
        a.tx.map(|t| int_j(t as i128)).unwrap_or(json!("last")),
    );
    if let Some(v) = a.valid {
        m.insert("valid".into(), int_j(v as i128));
    }
    J::Object(m)
}

fn parse_pattern(j: &J) -> R<ScanPattern> {
    let opt = |k: &str| get(j, k).map(parse_id).transpose();
    Ok(ScanPattern {
        shape: match get(j, "shape").and_then(|v| v.as_str()) {
            None => None,
            Some("atom") => Some(Shape::Atom),
            Some("link") => Some(Shape::Link),
            Some(s) => return Err(format!("bad shape {s}")),
        },
        home: opt("home")?,
        ty: match get(j, "type") {
            None => None,
            Some(t) => match (get(t, "exact"), get(t, "withSubtypes")) {
                (Some(x), _) => Some(TyFilter::Exact(parse_id(x)?)),
                (_, Some(x)) => Some(TyFilter::WithSubtypes(parse_id(x)?)),
                _ => return Err("bad type filter".into()),
            },
        },
        subject: opt("subject")?,
        object: get(j, "object").map(parse_term).transpose()?,
        member_of: opt("memberOf")?,
    })
}

pub fn pattern_j(p: &ScanPattern) -> J {
    let mut m = Map::new();
    if let Some(s) = p.shape {
        m.insert(
            "shape".into(),
            json!(if s == Shape::Atom { "atom" } else { "link" }),
        );
    }
    if let Some(h) = p.home {
        m.insert("home".into(), id_j(h));
    }
    match p.ty {
        Some(TyFilter::Exact(t)) => {
            m.insert("type".into(), json!({ "exact": id_j(t) }));
        }
        Some(TyFilter::WithSubtypes(t)) => {
            m.insert("type".into(), json!({ "withSubtypes": id_j(t) }));
        }
        None => {}
    }
    if let Some(s) = p.subject {
        m.insert("subject".into(), id_j(s));
    }
    if let Some(o) = &p.object {
        m.insert("object".into(), term_j(o));
    }
    if let Some(x) = p.member_of {
        m.insert("memberOf".into(), id_j(x));
    }
    J::Object(m)
}

#[derive(Clone, Debug)]
pub struct ScanSpec {
    pub name: String,
    pub as_of: AsOfSpec,
    pub pattern: ScanPattern,
}

#[derive(Clone, Debug)]
pub struct LookupSpec {
    pub name: String,
    pub as_of: AsOfSpec,
    pub id: Id,
}

/// A format 2 `typed` query: is `term` of type `ty` in Context `context`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedQ {
    pub name: String,
    pub context: Id,
    pub term: Term,
    pub ty: Id,
}

/// A format 2 `matches` query: `match`, `nomatch`, or `invalid` when the pattern does not parse.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchQ {
    pub name: String,
    pub pattern: String,
    pub input: String,
}

/// A format 2 `history` entry (add-query-engine D10): the events of
/// `[lo, hi)` matching `pattern`, after `after`, at most `limit`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistoryQ {
    pub name: String,
    pub lo: Timestamp,
    pub hi: Timestamp,
    pub pattern: ScanPattern,
    pub limit: u32,
    pub after: Option<(Timestamp, EventKind, Id, Timestamp)>,
}

/// The format 2 entries of one commit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CommitQ {
    pub checker: Option<String>,
    pub typed: Vec<TypedQ>,
    pub matches: Vec<MatchQ>,
    pub affected: bool,
    pub history: Vec<HistoryQ>,
    /// `queries` and `planChecks` entries, kept as JSON: the query
    /// conformance suite replays them through the engine; a store does not.
    pub queries: Vec<J>,
    pub plan_checks: Vec<J>,
}

impl CommitQ {
    pub fn is_default(&self) -> bool {
        self == &CommitQ::default()
    }
}

/// A codec call of a format 1 request: an ABI function of the query codec and
/// its exact request bytes (`openspec:query-codec#Codec test vectors`). The
/// kernel replay ignores it; the codec replay sends the bytes through the ABI.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodecCall {
    pub name: String,
    pub call: String,
    pub request: Vec<u8>,
    /// The source text of a `parse` call, for readers.
    pub source: Option<String>,
}

/// The ABI functions a codec call may name.
pub const CODEC_CALLS: [&str; 7] = ["parse", "print", "encode", "decode", "clauses", "retract", "echo"];

/// A format 3 `retain` step: one retention policy run at clock reading `now`.
#[derive(Clone, Debug, PartialEq)]
pub struct RetainSpec {
    pub now: Timestamp,
    /// µs.
    pub keep_for: Option<i64>,
    pub keep_commits: Option<u32>,
    /// µs.
    pub max_skew: i64,
}

/// The default `maxSkew` of a `retain` step: one hour (`Retention.keepAll`).
pub const DEFAULT_MAX_SKEW: i64 = 3_600_000_000;

impl RetainSpec {
    /// The policy of this step (`check_every` is not used by one run).
    pub fn policy(&self) -> metastrudel_core::store::durable::RetentionPolicy {
        let us = |v: i64| std::time::Duration::from_micros(v.max(0) as u64);
        metastrudel_core::store::durable::RetentionPolicy {
            keep_for: self.keep_for.map(us),
            keep_commits: self.keep_commits,
            max_clock_skew: us(self.max_skew),
            ..Default::default()
        }
    }
}

/// One entry of a request's `commits` array (format 3 adds maintenance steps).
#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    /// The commit `commits[i]`.
    Commit(usize),
    Compact(Timestamp),
    /// Close and reopen a durable store; the identity elsewhere.
    Reopen,
    Retain(RetainSpec),
}

/// A request: commits replayed from a fresh store, and named reads after each commit.
#[derive(Clone, Debug)]
pub struct Request {
    pub format: u64,
    pub hash: String,
    /// Format 2: the checker of every commit without its own.
    pub checker: String,
    pub commits: Vec<(Delta, Timestamp)>,
    /// Format 3: the steps, commits and maintenance, in order; empty means
    /// every commit in order.
    pub steps: Vec<Step>,
    /// Format 2: per step, by position (a missing entry is the default).
    pub queries: Vec<CommitQ>,
    pub scans: Vec<ScanSpec>,
    pub lookups: Vec<LookupSpec>,
    pub decodes: Vec<(String, Vec<u8>)>,
    /// Format 1: codec calls, answered after the commits.
    pub codec: Vec<CodecCall>,
}

impl Default for Request {
    fn default() -> Request {
        Request {
            format: FORMAT,
            hash: "blake3".into(),
            checker: "none".into(),
            commits: vec![],
            steps: vec![],
            queries: vec![],
            scans: vec![],
            lookups: vec![],
            decodes: vec![],
            codec: vec![],
        }
    }
}

impl Request {
    /// The steps in order: `steps`, or every commit when it is empty.
    pub fn steps(&self) -> Vec<Step> {
        if self.steps.is_empty() {
            (0..self.commits.len()).map(Step::Commit).collect()
        } else {
            self.steps.clone()
        }
    }
    /// The format 2 entries of commit `i`.
    pub fn query_at(&self, i: usize) -> CommitQ {
        self.queries.get(i).cloned().unwrap_or_default()
    }
    /// The checker of commit `i`.
    pub fn checker_at(&self, i: usize) -> String {
        self.queries
            .get(i)
            .and_then(|q| q.checker.clone())
            .unwrap_or_else(|| self.checker.clone())
    }
    /// Whether every commit is judged by the no-op Checker, so that any store
    /// can replay the request (`openspec:store#Lean reference and test vectors`).
    pub fn checkers_all_none(&self) -> bool {
        (0..self.commits.len()).all(|i| self.checker_at(i) == "none")
    }
}

fn parse_checker_name(j: &J) -> R<String> {
    let n = j.as_str().ok_or("checker must be a string")?;
    if !CHECKER_NAMES.contains(&n) {
        return Err(format!("unknown checker {n}"));
    }
    Ok(n.to_string())
}

fn str_field(j: &J, k: &str) -> R<String> {
    Ok(req(j, k)?
        .as_str()
        .ok_or_else(|| format!("{k} must be a string"))?
        .to_string())
}

/// The format 2 entries of one commit object.
fn parse_commit_q(c: &J) -> R<CommitQ> {
    Ok(CommitQ {
        checker: get(c, "checker").map(parse_checker_name).transpose()?,
        typed: arr(c, "typed")
            .iter()
            .map(|t| {
                Ok(TypedQ {
                    name: str_field(t, "name")?,
                    context: parse_id(req(t, "context")?)?,
                    term: parse_term(req(t, "term")?)?,
                    ty: parse_id(req(t, "type")?)?,
                })
            })
            .collect::<R<Vec<_>>>()?,
        matches: arr(c, "matches")
            .iter()
            .map(|m| {
                Ok(MatchQ {
                    name: str_field(m, "name")?,
                    pattern: str_field(m, "pattern")?,
                    input: str_field(m, "input")?,
                })
            })
            .collect::<R<Vec<_>>>()?,
        affected: match get(c, "affected") {
            None => false,
            Some(b) => b.as_bool().ok_or("affected must be a bool")?,
        },
        history: arr(c, "history").iter().map(parse_history_q).collect::<R<Vec<_>>>()?,
        queries: arr(c, "queries").to_vec(),
        plan_checks: arr(c, "planChecks").to_vec(),
    })
}

fn parse_event_kind(j: &J) -> R<EventKind> {
    match j.as_str() {
        Some("retract") => Ok(EventKind::Retract),
        Some("assert") => Ok(EventKind::Assert),
        _ => Err(format!("bad event kind {j}")),
    }
}

fn event_kind_j(k: EventKind) -> J {
    json!(match k {
        EventKind::Retract => "retract",
        EventKind::Assert => "assert",
    })
}

/// A history cursor: (time, kind, id, transaction start).
fn parse_cursor(j: &J) -> R<(Timestamp, EventKind, Id, Timestamp)> {
    Ok((
        parse_i64(req(j, "at")?)?,
        parse_event_kind(req(j, "kind")?)?,
        parse_id(req(j, "id")?)?,
        parse_i64(req(j, "start")?)?,
    ))
}

pub fn cursor_j(c: &(Timestamp, EventKind, Id, Timestamp)) -> J {
    json!({ "at": int_j(c.0 as i128), "kind": event_kind_j(c.1), "id": id_j(c.2), "start": int_j(c.3 as i128) })
}

pub fn event_j(ev: &Event) -> J {
    json!({ "at": int_j(ev.at as i128), "kind": event_kind_j(ev.kind), "element": element_j(&ev.element) })
}

fn parse_history_q(j: &J) -> R<HistoryQ> {
    Ok(HistoryQ {
        name: str_field(j, "name")?,
        lo: parse_i64(req(j, "lo")?)?,
        hi: parse_i64(req(j, "hi")?)?,
        pattern: get(j, "pattern").map(parse_pattern).transpose()?.unwrap_or_default(),
        limit: match get(j, "limit") {
            None => HISTORY_LIMIT,
            Some(l) => l.as_u64().and_then(|l| u32::try_from(l).ok()).ok_or("limit must be a u32")?,
        },
        after: get(j, "after").map(parse_cursor).transpose()?,
    })
}

fn history_q_j(q: &HistoryQ) -> J {
    let mut m = json!({ "name": q.name, "lo": int_j(q.lo as i128), "hi": int_j(q.hi as i128), "pattern": pattern_j(&q.pattern) });
    if q.limit != HISTORY_LIMIT {
        m["limit"] = json!(q.limit);
    }
    if let Some(c) = &q.after {
        m["after"] = cursor_j(c);
    }
    m
}

fn arr<'a>(j: &'a J, k: &str) -> &'a [J] {
    j.get(k)
        .and_then(|v| v.as_array())
        .map(|v| v.as_slice())
        .unwrap_or(&[])
}

pub fn parse_request(j: &J) -> R<Request> {
    let fmt = req(j, "format")?
        .as_u64()
        .ok_or("format must be a number")?;
    if !FORMATS.contains(&fmt) {
        return Err(format!("unknown format {fmt}"));
    }
    let hash = get(j, "hash")
        .and_then(|v| v.as_str())
        .unwrap_or("blake3")
        .to_string();
    if hash_named(&hash).is_none() {
        return Err(format!("unknown hash {hash}"));
    }
    let checker = match get(j, "checker") {
        None => "none".to_string(),
        Some(n) => parse_checker_name(n)?,
    };
    let queries = arr(j, "commits")
        .iter()
        .map(parse_commit_q)
        .collect::<R<Vec<_>>>()?;
    if fmt == 1 && (get(j, "checker").is_some() || queries.iter().any(|q| !q.is_default())) {
        return Err("format 1 request with format 2 entries".into());
    }
    let mut commits = Vec::new();
    let mut steps = Vec::new();
    for c in arr(j, "commits") {
        if let Some(h) = get(c, "compact") {
            steps.push(Step::Compact(parse_i64(h)?));
        } else if let Some(r) = get(c, "retain") {
            let opt = |k: &str| get(r, k).map(parse_i64).transpose();
            steps.push(Step::Retain(RetainSpec {
                now: parse_i64(req(r, "now")?)?,
                keep_for: opt("keepFor")?,
                keep_commits: get(r, "keepCommits")
                    .map(|v| v.as_u64().and_then(|n| u32::try_from(n).ok()).ok_or("keepCommits must be a count"))
                    .transpose()?,
                max_skew: opt("maxSkew")?.unwrap_or(DEFAULT_MAX_SKEW),
            }));
        } else if let Some(b) = get(c, "reopen") {
            if b.as_bool() != Some(true) {
                return Err("reopen must be true".into());
            }
            steps.push(Step::Reopen);
        } else {
            steps.push(Step::Commit(commits.len()));
            commits.push((arr(c, "delta").iter().map(parse_op).collect::<R<Vec<_>>>()?, parse_i64(req(c, "tx")?)?));
        }
    }
    if fmt < 3 && steps.iter().any(|s| !matches!(s, Step::Commit(_))) {
        return Err("compact, reopen and retain steps are format 3".into());
    }
    let scans = arr(j, "scans")
        .iter()
        .map(|s| {
            Ok(ScanSpec {
                name: req(s, "name")?.as_str().unwrap_or_default().to_string(),
                as_of: parse_as_of(req(s, "asOf")?)?,
                pattern: parse_pattern(req(s, "pattern")?)?,
            })
        })
        .collect::<R<Vec<_>>>()?;
    let lookups = arr(j, "lookups")
        .iter()
        .map(|l| {
            Ok(LookupSpec {
                name: req(l, "name")?.as_str().unwrap_or_default().to_string(),
                as_of: parse_as_of(req(l, "asOf")?)?,
                id: parse_id(req(l, "id")?)?,
            })
        })
        .collect::<R<Vec<_>>>()?;
    let decodes = arr(j, "decodes")
        .iter()
        .map(|d| {
            Ok((
                req(d, "name")?.as_str().unwrap_or_default().to_string(),
                parse_b64(req(d, "bytes")?)?,
            ))
        })
        .collect::<R<Vec<_>>>()?;
    let codec = arr(j, "codec")
        .iter()
        .map(|c| {
            let call = req(c, "call")?.as_str().unwrap_or_default().to_string();
            if !CODEC_CALLS.contains(&call.as_str()) {
                return Err(format!("unknown codec call {call}"));
            }
            Ok(CodecCall {
                name: req(c, "name")?.as_str().unwrap_or_default().to_string(),
                call,
                request: parse_b64(req(c, "request")?)?,
                source: get(c, "source").and_then(|s| s.as_str()).map(str::to_string),
            })
        })
        .collect::<R<Vec<_>>>()?;
    if fmt != 1 && !codec.is_empty() {
        return Err("codec calls are format 1".into());
    }
    Ok(Request {
        format: fmt,
        hash,
        checker,
        commits,
        steps,
        queries: if fmt == 1 { vec![] } else { queries },
        scans,
        lookups,
        decodes,
        codec,
    })
}

fn retain_j(p: &RetainSpec) -> J {
    let mut m = Map::new();
    m.insert("now".into(), int_j(p.now as i128));
    if let Some(d) = p.keep_for {
        m.insert("keepFor".into(), int_j(d as i128));
    }
    if let Some(n) = p.keep_commits {
        m.insert("keepCommits".into(), json!(n));
    }
    if p.max_skew != DEFAULT_MAX_SKEW {
        m.insert("maxSkew".into(), int_j(p.max_skew as i128));
    }
    J::Object(m)
}

fn typed_q_j(q: &TypedQ) -> J {
    json!({ "name": q.name, "context": id_j(q.context), "term": term_j(&q.term), "type": id_j(q.ty) })
}

fn match_q_j(q: &MatchQ) -> J {
    json!({ "name": q.name, "pattern": q.pattern, "input": q.input })
}

/// The format 2 entries of a commit, only those that are not defaults.
fn commit_q_j(m: &mut Map<String, J>, q: &CommitQ) {
    if let Some(c) = &q.checker {
        m.insert("checker".into(), json!(c));
    }
    if !q.typed.is_empty() {
        m.insert("typed".into(), q.typed.iter().map(typed_q_j).collect());
    }
    if !q.matches.is_empty() {
        m.insert("matches".into(), q.matches.iter().map(match_q_j).collect());
    }
    if q.affected {
        m.insert("affected".into(), json!(true));
    }
    if !q.queries.is_empty() {
        m.insert("queries".into(), J::Array(q.queries.clone()));
    }
    if !q.plan_checks.is_empty() {
        m.insert("planChecks".into(), J::Array(q.plan_checks.clone()));
    }
    if !q.history.is_empty() {
        m.insert("history".into(), q.history.iter().map(history_q_j).collect());
    }
}

pub fn request_j(r: &Request) -> J {
    let v2 = r.format >= 2;
    let mut j = json!({
        "format": r.format, "hash": r.hash,
        "commits": r.steps().iter().enumerate().map(|(i, st)| {
            let mut m = Map::new();
            match st {
                Step::Commit(k) => {
                    let (d, t) = &r.commits[*k];
                    m.insert("tx".into(), int_j(*t as i128));
                    m.insert("delta".into(), d.iter().map(op_j).collect());
                }
                Step::Compact(h) => {
                    m.insert("compact".into(), int_j(*h as i128));
                }
                Step::Reopen => {
                    m.insert("reopen".into(), json!(true));
                }
                Step::Retain(p) => {
                    m.insert("retain".into(), retain_j(p));
                }
            }
            if v2 {
                commit_q_j(&mut m, &r.query_at(i));
            }
            J::Object(m)
        }).collect::<Vec<_>>(),
        "scans": r.scans.iter().map(|s| json!({ "name": s.name, "asOf": as_of_j(&s.as_of), "pattern": pattern_j(&s.pattern) })).collect::<Vec<_>>(),
        "lookups": r.lookups.iter().map(|l| json!({ "name": l.name, "asOf": as_of_j(&l.as_of), "id": id_j(l.id) })).collect::<Vec<_>>(),
        "decodes": r.decodes.iter().map(|(n, b)| json!({ "name": n, "bytes": B64.encode(b) })).collect::<Vec<_>>(),
    });
    if v2 {
        j["checker"] = json!(r.checker);
    }
    if !r.codec.is_empty() {
        j["codec"] = r
            .codec
            .iter()
            .map(|c| {
                let mut m = json!({ "name": c.name, "call": c.call, "request": B64.encode(&c.request) });
                if let Some(t) = &c.source {
                    m["source"] = json!(t);
                }
                m
            })
            .collect();
    }
    j
}

/* ---------- replay ---------- */

/// What a request runs against: the pure kernel, or a store.
/// The events of a history scan and the cursor after its last event.
pub type HistoryPage = (Vec<Event>, Option<HistoryCursor>);

pub trait Target {
    /// Commit `d` with the Checker named `checker` (`none` is the no-op Checker).
    fn commit(
        &mut self,
        d: &Delta,
        clock: Timestamp,
        checker: &str,
    ) -> Result<CommitResult, Vec<Violation>>;
    fn last(&self) -> Timestamp;
    /// `None` for a future view.
    fn scan(&self, at: AsOf, p: &ScanPattern) -> Option<Vec<Element>>;
    fn lookup(&self, at: AsOf, id: Id) -> Option<Option<Element>>;
    /// The answer to a format 2 `typed` query on the live set, or `None` if
    /// this target cannot type (the store suite cannot: it does not depend
    /// on `metastrudel-types`).
    fn typed(&self, _q: &TypedQ) -> Option<bool> {
        None
    }
    /// The affected set of committing `d` now, `Some(None)` when the kernel
    /// rejects it, or `None` if this target cannot compute it.
    fn affected(&self, _d: &Delta, _clock: Timestamp) -> Option<Option<Vec<Id>>> {
        None
    }
    /// The events of a history scan and the cursor of the last one, or the
    /// store error that refused it; `None` if this target has no history.
    fn history(&self, _lo: Timestamp, _hi: Timestamp, _p: &HistoryPattern, _opts: HistoryOptions)
        -> Option<Result<HistoryPage, StoreError>> {
        None
    }
    /// The compaction horizon (format 3).
    fn horizon(&self) -> Timestamp {
        MIN_TIMESTAMP
    }
    /// A `compact` step, or `None` if this target cannot compact.
    fn compact(&mut self, _h: Timestamp) -> Option<Result<Compaction, StoreError>> {
        None
    }
    /// A `retain` step: the compaction, or `None` inside for a clock-ahead
    /// skip; `None` if this target cannot run a policy.
    fn retain(&mut self, _p: &RetainSpec) -> Option<Result<Option<Compaction>, StoreError>> {
        None
    }
    /// A `reopen` step: close and reopen a durable store; the identity elsewhere.
    fn reopen(&mut self) {}
}

/// A policy run over a target's own compaction, as `Db.retain` defines it:
/// skipped when the clock is too far ahead, else a compaction to the target.
pub fn retain_by_compaction<T: Target + ?Sized>(t: &mut T, p: &RetainSpec, commit_times: &[Timestamp])
    -> Option<Result<Option<Compaction>, StoreError>> {
    use metastrudel_core::store::compaction::{clock_ahead, retention_target};
    let policy = p.policy();
    let last = t.last();
    if clock_ahead(&policy, p.now, last) {
        return Some(Ok(None));
    }
    let target = retention_target(&policy, p.now, last, commit_times);
    t.compact(target).map(|r| r.map(Some))
}

fn compact_reply(r: Option<Result<Compaction, StoreError>>, outcome: Option<&str>) -> J {
    match r {
        None => json!(UNSUPPORTED),
        Some(Ok(c)) => {
            let mut ok = json!({ "horizon": int_j(c.horizon as i128), "removed": c.removed });
            if let Some(o) = outcome {
                ok["outcome"] = json!(o);
            }
            json!({ "ok": ok })
        }
        Some(Err(StoreError::FutureHorizon { asked, last })) => {
            json!({ "err": { "future-horizon": { "horizon": int_j(asked as i128), "last": int_j(last as i128) } } })
        }
        Some(Err(e)) => json!(format!("error: {e}")),
    }
}

/// The reply to a `history` entry (`historyReply` in Lean).
pub fn history_reply<T: Target>(t: &T, q: &HistoryQ) -> J {
    // the range is refused before the pattern, as in `historyReply`
    if check_history_range(q.hi, t.last()).is_err() {
        return json!("future-view");
    }
    let p = match HistoryPattern::of_scan(&q.pattern) {
        Ok(p) => p,
        Err(_) => return json!("unsupported-pattern"),
    };
    if q.lo < t.horizon() {
        return json!("compacted-view");
    }
    let after = q.after.map(|(at, kind, id, start)| HistoryCursor { at, kind, id, start, pin: None });
    match t.history(q.lo, q.hi, &p, HistoryOptions { limit: q.limit, after }) {
        None => json!(UNSUPPORTED),
        Some(Err(StoreError::FutureView { .. })) => json!("future-view"),
        Some(Err(StoreError::CompactedView { .. })) => json!("compacted-view"),
        Some(Err(StoreError::UnsupportedPattern(_))) => json!("unsupported-pattern"),
        Some(Err(e)) => json!(format!("error: {e}")),
        Some(Ok((evs, c))) => json!({
            "events": evs.iter().map(event_j).collect::<Vec<_>>(),
            "cursor": c.map(|c| cursor_j(&c.key())).unwrap_or(J::Null),
        }),
    }
}

/// Drain a store's history scan into its events and final cursor.
pub fn drain_history(h: Result<History<'_>, StoreError>) -> Result<(Vec<Event>, Option<HistoryCursor>), StoreError> {
    let mut h = h?;
    let mut evs = Vec::new();
    for ev in h.by_ref() {
        evs.push(ev?);
    }
    Ok((evs, h.cursor()))
}

/// The answer to a `matches` query (`matchAnswer` in Lean).
pub fn match_answer(q: &MatchQ) -> &'static str {
    match pattern::parse(&q.pattern) {
        None => "invalid",
        Some(re) => {
            if pattern::match_b(&re, &q.input) {
                "match"
            } else {
                "nomatch"
            }
        }
    }
}

/// Written where a target cannot answer a query, so the reply differs from the vector's.
pub const UNSUPPORTED: &str = "unsupported";

/// The pure kernel over a list of versions (`kernel::commit_graph`).
pub struct PureGraph {
    pub g: Graph,
    pub hash: HashFn,
    /// The compaction horizon (`Db.horizon`).
    pub horizon: Timestamp,
}

impl PureGraph {
    pub fn new(hash: HashFn) -> Self {
        PureGraph {
            g: metastrudel_core::vocab::base(),
            hash,
            horizon: MIN_TIMESTAMP,
        }
    }
}

impl Target for PureGraph {
    fn commit(
        &mut self,
        d: &Delta,
        clock: Timestamp,
        checker: &str,
    ) -> Result<CommitResult, Vec<Violation>> {
        assert_eq!(
            checker, "none",
            "the pure kernel runs only the no-op Checker"
        );
        let (g, r) = kernel::commit_graph(self.hash, &self.g, d, clock)?;
        self.g = g;
        Ok(r)
    }
    fn last(&self) -> Timestamp {
        kernel::last_tx(&self.g)
    }
    fn scan(&self, at: AsOf, p: &ScanPattern) -> Option<Vec<Element>> {
        Some(kernel::scan_list(&self.g, at, p))
    }
    fn lookup(&self, at: AsOf, id: Id) -> Option<Option<Element>> {
        Some(kernel::view(&self.g, at).into_iter().find(|e| e.id == id))
    }
    fn horizon(&self) -> Timestamp {
        self.horizon
    }
    /// `Db.compact`: refused past the last commit, else to `max horizon h`.
    fn compact(&mut self, h: Timestamp) -> Option<Result<Compaction, StoreError>> {
        let last = kernel::last_tx(&self.g);
        if h > last {
            return Some(Err(StoreError::FutureHorizon { asked: h, last }));
        }
        self.horizon = self.horizon.max(h);
        let before = self.g.len();
        self.g.retain(|e| kernel::retained(self.horizon, e));
        Some(Ok(Compaction { horizon: self.horizon, removed: (before - self.g.len()) as u64 }))
    }
    fn retain(&mut self, p: &RetainSpec) -> Option<Result<Option<Compaction>, StoreError>> {
        let times = metastrudel_core::store::compaction::commit_times(self.horizon, &self.g);
        retain_by_compaction(self, p, &times)
    }
    fn history(&self, lo: Timestamp, hi: Timestamp, p: &HistoryPattern, opts: HistoryOptions)
        -> Option<Result<HistoryPage, StoreError>> {
        Some(check_history_range(hi, kernel::last_tx(&self.g)).map(|()| {
            let mut evs = history_list(&self.g, lo, hi, p, opts.after.as_ref());
            evs.truncate(opts.limit as usize);
            let c = evs.last().map(HistoryCursor::of);
            (evs, c)
        }))
    }
}

pub fn resolve(last: Timestamp, a: &AsOfSpec) -> Option<AsOf> {
    let t = a.tx.unwrap_or(last);
    if t > last {
        return None;
    }
    Some(match a.valid {
        None => AsOf::Tx(t),
        Some(v) => AsOf::Bitemporal { valid: v, tx: t },
    })
}

/// An as-of against a store with a horizon (`resolveIn` in Lean):
/// `future-view` after the last commit, `compacted-view` below the horizon.
pub fn resolve_in(last: Timestamp, horizon: Timestamp, a: &AsOfSpec) -> Result<AsOf, &'static str> {
    let at = resolve(last, a).ok_or("future-view")?;
    let tx = match at {
        AsOf::Tx(t) => t,
        AsOf::Bitemporal { tx, .. } => tx,
        AsOf::Now => last,
    };
    if tx < horizon {
        return Err("compacted-view");
    }
    Ok(at)
}

pub fn sort_versions(mut v: Vec<Element>) -> Vec<Element> {
    v.sort_by_key(|e| (e.id, e.tx.start));
    v
}

/// Run a request and build the reply exactly as `Js.runRequest` does.
// @tg: implements:: [[openspec:store#Format 2 vectors]]
pub fn run_request<T: Target>(t: &mut T, r: &Request) -> J {
    let v2 = r.format >= 2;
    let mut commits = Vec::new();
    for (i, st) in r.steps().iter().enumerate() {
        let q = r.query_at(i);
        let chk = r.checker_at(i);
        let mut affected = J::Null;
        let head = match st {
            Step::Commit(k) => {
                let (d, clock) = &r.commits[*k];
                if q.affected {
                    affected = match t.affected(d, *clock) {
                        None => json!(UNSUPPORTED),
                        Some(None) => J::Null,
                        Some(Some(ids)) => ids_j(&ids),
                    };
                }
                let result = match t.commit(d, *clock, &chk) {
                    Ok(cr) if v2 => json!({ "ok": result_j2(&cr) }),
                    Ok(cr) => json!({ "ok": result_j(&cr) }),
                    Err(vs) => json!({ "err": vs.iter().map(violation_j).collect::<Vec<_>>() }),
                };
                ("result", result)
            }
            Step::Compact(h) => ("compact", compact_reply(t.compact(*h), None)),
            Step::Retain(p) => {
                let horizon = t.horizon();
                let reply = match t.retain(p) {
                    Some(Ok(None)) => compact_reply(Some(Ok(Compaction { horizon, removed: 0 })), Some("clock-ahead")),
                    other => compact_reply(other.map(|r| r.map(|c| c.expect("a run"))), Some("compacted")),
                };
                ("retain", reply)
            }
            Step::Reopen => {
                t.reopen();
                ("reopen", json!(true))
            }
        };
        let (last, horizon) = (t.last(), t.horizon());
        let mut scans = Map::new();
        for s in &r.scans {
            let v = match resolve_in(last, horizon, &s.as_of) {
                Err(e) => json!(e),
                Ok(a) => match t.scan(a, &s.pattern) {
                    None => json!("future-view"),
                    Some(es) => J::Array(sort_versions(es).iter().map(element_j).collect()),
                },
            };
            scans.insert(s.name.clone(), v);
        }
        let mut lookups = Map::new();
        for l in &r.lookups {
            let v = match resolve_in(last, horizon, &l.as_of) {
                Err(e) => json!(e),
                Ok(a) => match t.lookup(a, l.id) {
                    None => json!("future-view"),
                    Some(e) => e.as_ref().map(element_j).unwrap_or(J::Null),
                },
            };
            lookups.insert(l.name.clone(), v);
        }
        let mut c = Map::new();
        c.insert(head.0.into(), head.1);
        c.insert("scans".into(), J::Object(scans));
        c.insert("lookups".into(), J::Object(lookups));
        if v2 {
            if !q.typed.is_empty() {
                let m: Map<String, J> = q
                    .typed
                    .iter()
                    .map(|tq| {
                        let a = t.typed(tq).map(J::Bool).unwrap_or(json!(UNSUPPORTED));
                        (tq.name.clone(), a)
                    })
                    .collect();
                c.insert("typed".into(), J::Object(m));
            }
            if !q.matches.is_empty() {
                let m: Map<String, J> = q
                    .matches
                    .iter()
                    .map(|mq| (mq.name.clone(), json!(match_answer(mq))))
                    .collect();
                c.insert("matches".into(), J::Object(m));
            }
            if q.affected {
                c.insert("affected".into(), affected);
            }
            if !q.history.is_empty() {
                let m: Map<String, J> = q.history.iter().map(|hq| (hq.name.clone(), history_reply(t, hq))).collect();
                c.insert("history".into(), J::Object(m));
            }
        }
        commits.push(J::Object(c));
    }
    let mut decodes = Map::new();
    for (n, b) in &r.decodes {
        decodes.insert(
            n.clone(),
            codec::decode(b).map(|e| element_j(&e)).unwrap_or(J::Null),
        );
    }
    json!({ "format": r.format, "commits": commits, "decodes": decodes })
}

/// Normalise a reply for comparison: violation lists as sets, and no codec
/// replies (the kernel replay does not run the
/// codec; the codec replay compares them through the ABI), no `solves`
/// replies (the reasoners replay them, `openspec:reasoning#Reasoning test vectors`),
/// and no `queries` or `planChecks` replies (the query conformance suite compares them).
pub fn normalise(mut j: J) -> J {
    if let Some(m) = j.as_object_mut() {
        m.remove("codec");
        m.remove("solves");
    }
    if let Some(cs) = j.get_mut("commits").and_then(|c| c.as_array_mut()) {
        for c in cs {
            if let Some(m) = c.as_object_mut() {
                m.remove("queries");
                m.remove("planChecks");
            }
            if let Some(err) = c.pointer_mut("/result/err").and_then(|e| e.as_array_mut()) {
                err.sort_by_key(|v| v.to_string());
            }
        }
    }
    j
}

/// A vector file: a request and its expected reply.
pub struct VectorFile {
    pub path: std::path::PathBuf,
    pub name: String,
    pub request: Request,
    pub expected: J,
}

/// Read one vector file of format 1 or 2. Any other format fails, naming the
/// file and the version; it is never skipped.
// @tg: implements:: [[openspec:store#Lean reference and test vectors]]
pub fn read_vector(path: &std::path::Path) -> R<VectorFile> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let j: J = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let fmt = j.get("format").and_then(|f| f.as_u64());
    if !fmt.is_some_and(|f| FORMATS.contains(&f)) {
        return Err(format!(
            "{}: unknown vector format {}",
            path.display(),
            j.get("format").unwrap_or(&J::Null)
        ));
    }
    let name = format!(
        "{}/{}/{}",
        j["capability"].as_str().unwrap_or(""),
        j["requirement"].as_str().unwrap_or(""),
        j["scenario"].as_str().unwrap_or("")
    );
    let request = parse_request(&j["request"]).map_err(|e| format!("{}: {e}", path.display()))?;
    if Some(request.format) != fmt {
        return Err(format!(
            "{}: file format {} but request format {}",
            path.display(),
            j["format"],
            request.format
        ));
    }
    Ok(VectorFile {
        path: path.to_path_buf(),
        name,
        request,
        expected: j["expected"].clone(),
    })
}

/// Every `*.json` vector under `dir` (prelude and golden-id files excluded), sorted.
pub fn vector_paths(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    fn walk(d: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        if let Ok(rd) = std::fs::read_dir(d) {
            for e in rd.flatten() {
                let p = e.path();
                if p.is_dir() {
                    // `certified-checking` holds `serve` requests (obligations, judge, commit-tx, drain,
                    // history, cert) and the golden data of `cert-base`, not request vectors; the
                    // ElpiChecker and `metastrudel-tx` replay them (add-certified-checking 8.x)
                    if p.file_name().and_then(|n| n.to_str()) != Some("certified-checking") {
                        walk(&p, out);
                    }
                } else if p.extension().is_some_and(|x| x == "json")
                    && !matches!(
                        p.file_name().and_then(|n| n.to_str()),
                        Some("prelude.json" | "golden-ids.json" | "q-vocab.json" | "chk-vocabulary.json" | "golden-query-ids.json")
                    )
                {
                    out.push(p);
                }
            }
        }
    }
    walk(dir, &mut out);
    out.sort();
    out
}

/// The format 1 corpus directory of this repository (`testvectors/v1`).
pub fn corpus_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1")
}

/// The format 2 corpus directory of this repository (`testvectors/v2`).
pub fn corpus_v2_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v2")
}

/// The format 3 corpus: compaction, reopen and retain steps (add-persistent-stores D9).
pub fn corpus_v3_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v3")
}

/// Whether a store with only the no-op Checker replays `v`: its request
/// checker and every per-commit checker are `none`. Checker-named vectors are
/// left to their checker (`openspec:store#Lean reference and test vectors`).
// @tg: implements:: [[openspec:store#Lean reference and test vectors]]
pub fn replayable(v: &VectorFile) -> bool {
    v.request.checkers_all_none()
}
