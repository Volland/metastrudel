//! The JSON format of `metastrudel-ref` (format 1, design D9): requests,
//! replies and vector files, and replay against a pure kernel graph or a store.
//! Replies are built exactly as `lean/Metastrudel/Json.lean` builds them.

use base64::{engine::general_purpose::STANDARD as B64, Engine};
use metastrudel_core::identity::{blake3, weak8, HashFn};
use metastrudel_core::kernel::{self, Graph};
use metastrudel_core::*;
use serde_json::{json, Map, Value as J};
use smol_str::SmolStr;

pub const FORMAT: u64 = 1;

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
            "rule": v.rule, "elements": v.elements.iter().map(|i| id_j(*i)).collect::<Vec<_>>(),
            "context": v.context.map(id_j).unwrap_or(J::Null) })
}

fn ids_j(l: &[Id]) -> J {
    J::Array(l.iter().map(|i| id_j(*i)).collect())
}

pub fn result_j(r: &CommitResult) -> J {
    json!({ "tx": int_j(r.tx as i128), "asserted": ids_j(&r.asserted), "retracted": ids_j(&r.retracted), "noops": ids_j(&r.noops) })
}

/* ---------- decoding ---------- */

type R<T> = Result<T, String>;

fn get<'a>(j: &'a J, k: &str) -> Option<&'a J> {
    match j.get(k) {
        None | Some(J::Null) => None,
        Some(v) => Some(v),
    }
}
fn req<'a>(j: &'a J, k: &str) -> R<&'a J> {
    get(j, k).ok_or_else(|| format!("missing {k} in {j}"))
}
fn parse_id(j: &J) -> R<Id> {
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

fn parse_as_of(j: &J) -> R<AsOfSpec> {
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

/// A request: commits replayed from a fresh store, and named reads after each commit.
#[derive(Clone, Debug)]
pub struct Request {
    pub hash: String,
    pub commits: Vec<(Delta, Timestamp)>,
    pub scans: Vec<ScanSpec>,
    pub lookups: Vec<LookupSpec>,
    pub decodes: Vec<(String, Vec<u8>)>,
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
    if fmt != FORMAT {
        return Err(format!("unknown format {fmt}"));
    }
    let hash = get(j, "hash")
        .and_then(|v| v.as_str())
        .unwrap_or("blake3")
        .to_string();
    if hash_named(&hash).is_none() {
        return Err(format!("unknown hash {hash}"));
    }
    let commits = arr(j, "commits")
        .iter()
        .map(|c| {
            Ok((
                arr(c, "delta")
                    .iter()
                    .map(parse_op)
                    .collect::<R<Vec<_>>>()?,
                parse_i64(req(c, "tx")?)?,
            ))
        })
        .collect::<R<Vec<_>>>()?;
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
    Ok(Request {
        hash,
        commits,
        scans,
        lookups,
        decodes,
    })
}

pub fn request_j(r: &Request) -> J {
    json!({
        "format": FORMAT, "hash": r.hash,
        "commits": r.commits.iter().map(|(d, t)| json!({ "tx": int_j(*t as i128), "delta": d.iter().map(op_j).collect::<Vec<_>>() })).collect::<Vec<_>>(),
        "scans": r.scans.iter().map(|s| json!({ "name": s.name, "asOf": as_of_j(&s.as_of), "pattern": pattern_j(&s.pattern) })).collect::<Vec<_>>(),
        "lookups": r.lookups.iter().map(|l| json!({ "name": l.name, "asOf": as_of_j(&l.as_of), "id": id_j(l.id) })).collect::<Vec<_>>(),
        "decodes": r.decodes.iter().map(|(n, b)| json!({ "name": n, "bytes": B64.encode(b) })).collect::<Vec<_>>(),
    })
}

/* ---------- replay ---------- */

/// What a request runs against: the pure kernel, or a store.
pub trait Target {
    fn commit(&mut self, d: &Delta, clock: Timestamp) -> Result<CommitResult, Vec<Violation>>;
    fn last(&self) -> Timestamp;
    /// `None` for a future view.
    fn scan(&self, at: AsOf, p: &ScanPattern) -> Option<Vec<Element>>;
    fn lookup(&self, at: AsOf, id: Id) -> Option<Option<Element>>;
}

/// The pure kernel over a list of versions (`kernel::commit_graph`).
pub struct PureGraph {
    pub g: Graph,
    pub hash: HashFn,
}

impl PureGraph {
    pub fn new(hash: HashFn) -> Self {
        PureGraph {
            g: prelude::prelude(),
            hash,
        }
    }
}

impl Target for PureGraph {
    fn commit(&mut self, d: &Delta, clock: Timestamp) -> Result<CommitResult, Vec<Violation>> {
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
}

fn resolve(last: Timestamp, a: &AsOfSpec) -> Option<AsOf> {
    let t = a.tx.unwrap_or(last);
    if t > last {
        return None;
    }
    Some(match a.valid {
        None => AsOf::Tx(t),
        Some(v) => AsOf::Bitemporal { valid: v, tx: t },
    })
}

pub fn sort_versions(mut v: Vec<Element>) -> Vec<Element> {
    v.sort_by_key(|e| (e.id, e.tx.start));
    v
}

/// Run a request and build the reply exactly as `Js.runRequest` does.
pub fn run_request<T: Target>(t: &mut T, r: &Request) -> J {
    let mut commits = Vec::new();
    for (d, clock) in &r.commits {
        let result = match t.commit(d, *clock) {
            Ok(cr) => json!({ "ok": result_j(&cr) }),
            Err(vs) => json!({ "err": vs.iter().map(violation_j).collect::<Vec<_>>() }),
        };
        let last = t.last();
        let mut scans = Map::new();
        for s in &r.scans {
            let v = match resolve(last, &s.as_of).and_then(|a| t.scan(a, &s.pattern)) {
                None => json!("future-view"),
                Some(es) => J::Array(sort_versions(es).iter().map(element_j).collect()),
            };
            scans.insert(s.name.clone(), v);
        }
        let mut lookups = Map::new();
        for l in &r.lookups {
            let v = match resolve(last, &l.as_of).and_then(|a| t.lookup(a, l.id)) {
                None => json!("future-view"),
                Some(e) => e.as_ref().map(element_j).unwrap_or(J::Null),
            };
            lookups.insert(l.name.clone(), v);
        }
        commits.push(json!({ "result": result, "scans": scans, "lookups": lookups }));
    }
    let mut decodes = Map::new();
    for (n, b) in &r.decodes {
        decodes.insert(
            n.clone(),
            codec::decode(b).map(|e| element_j(&e)).unwrap_or(J::Null),
        );
    }
    json!({ "format": FORMAT, "commits": commits, "decodes": decodes })
}

/// Normalise a reply for comparison: violation lists as sets.
pub fn normalise(mut j: J) -> J {
    if let Some(cs) = j.get_mut("commits").and_then(|c| c.as_array_mut()) {
        for c in cs {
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

/// Read one vector file. An unknown format fails, naming the file and the version.
// @tg: implements:: [[openspec:store#Lean reference and test vectors]]
pub fn read_vector(path: &std::path::Path) -> R<VectorFile> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let j: J = serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let fmt = j.get("format").and_then(|f| f.as_u64());
    if fmt != Some(FORMAT) {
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
                    walk(&p, out);
                } else if p.extension().is_some_and(|x| x == "json")
                    && !matches!(
                        p.file_name().and_then(|n| n.to_str()),
                        Some("prelude.json" | "golden-ids.json")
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

/// The corpus directory of this repository.
pub fn corpus_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1")
}
