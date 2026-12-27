//! `metastrudel import` (add-cli-import): load a file of JSON lines into a store.
//!
//! [`parse`] turns text into declarations and touches no store. [`resolve`] turns those, the
//! names of the home library and a view into the elements to assert. [`import_into`] commits
//! them in one transaction under the TxChecker.

use crate::{fail, CliError};
use metastrudel_codec::{names, q};
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::query::NameEntry;
use metastrudel_core::store::{CommitError, ReadView, Store, StoreError, WriteTx};
use metastrudel_core::types::{AsOf, Dec, Id, NewElement, ScanPattern, Term, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_core::{prelude, IdGen, Source, Violation};
use metastrudel_id::UlidGen;
use metastrudel_codec::LeanCodec;
use metastrudel_tx::{TxChecker, Writer};
use metastrudel_types::NameMap;
use serde::de::{Deserialize, Deserializer, Error as _, MapAccess, SeqAccess, Visitor};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::Arc;

/// A fault in the file: the line it is on, counted from 1, and what is wrong.
#[derive(Debug, PartialEq, Eq)]
pub struct Fault {
    pub line: usize,
    pub message: String,
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

/* ---------- reading ---------- */

/// JSON that keeps what `serde_json::Value` loses: a repeated key is an error, and a number
/// that is not an integer stays apart.
#[derive(Debug, Clone, PartialEq)]
enum Json {
    Null,
    Bool(bool),
    Int(i64),
    /// A fraction, an exponent, or an integer that is out of range.
    Inexact(String),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl<'de> Deserialize<'de> for Json {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Json, D::Error> {
        struct V;
        impl<'de> Visitor<'de> for V {
            type Value = Json;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("JSON")
            }
            fn visit_unit<E>(self) -> Result<Json, E> {
                Ok(Json::Null)
            }
            fn visit_bool<E>(self, b: bool) -> Result<Json, E> {
                Ok(Json::Bool(b))
            }
            fn visit_i64<E>(self, i: i64) -> Result<Json, E> {
                Ok(Json::Int(i))
            }
            fn visit_u64<E>(self, u: u64) -> Result<Json, E> {
                Ok(i64::try_from(u).map_or_else(|_| Json::Inexact(u.to_string()), Json::Int))
            }
            fn visit_f64<E>(self, x: f64) -> Result<Json, E> {
                Ok(Json::Inexact(x.to_string()))
            }
            fn visit_str<E>(self, s: &str) -> Result<Json, E> {
                Ok(Json::Str(s.to_string()))
            }
            fn visit_seq<A: SeqAccess<'de>>(self, mut a: A) -> Result<Json, A::Error> {
                let mut out = Vec::new();
                while let Some(x) = a.next_element()? {
                    out.push(x);
                }
                Ok(Json::Arr(out))
            }
            fn visit_map<A: MapAccess<'de>>(self, mut m: A) -> Result<Json, A::Error> {
                let mut out: Vec<(String, Json)> = Vec::new();
                let mut seen = HashSet::new();
                while let Some((k, v)) = m.next_entry::<String, Json>()? {
                    if !seen.insert(k.clone()) {
                        return Err(A::Error::custom(format!("the field `{k}` is given twice")));
                    }
                    out.push((k, v));
                }
                Ok(Json::Obj(out))
            }
        }
        d.deserialize_any(V)
    }
}

/// The four Meta types a line can declare a name under.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Type,
    LinkType,
    Attribute,
    Context,
}

impl Kind {
    fn ty(self) -> Id {
        match self {
            Kind::Type => prelude::TYPE,
            Kind::LinkType => prelude::LINK_TYPE,
            Kind::Attribute => prelude::ATTRIBUTE,
            Kind::Context => prelude::CONTEXT,
        }
    }

    /// The kind of an Element by its declared type; `None` for an Atom of a user's Type.
    fn of(ty: Id) -> Option<Kind> {
        match ty {
            prelude::TYPE => Some(Kind::Type),
            prelude::LINK_TYPE | prelude::ROLE | prelude::PARAMETER => Some(Kind::LinkType),
            prelude::ATTRIBUTE => Some(Kind::Attribute),
            prelude::CONTEXT | prelude::SIGNATURE | Q_LIBRARY => Some(Kind::Context),
            _ => None,
        }
    }

    fn noun(k: Option<Kind>) -> &'static str {
        match k {
            Some(Kind::Type) => "a type",
            Some(Kind::LinkType) => "a link type",
            Some(Kind::Attribute) => "an attribute",
            Some(Kind::Context) => "a context",
            None => "an atom",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Object {
    Name(String),
    Value(Value),
}

/// What one line declares.
#[derive(Debug, Clone, PartialEq)]
pub enum Decl {
    Schema { kind: Kind, name: String, sub_of: Option<String> },
    Context { name: String, home: Option<String> },
    Atom { name: String, ty: String, home: Option<String>, attributes: Vec<(String, Vec<Value>)> },
    Link { ty: String, from: String, object: Object, home: Option<String> },
}

fn dec(s: &str) -> Option<Dec> {
    let (neg, digits) = s.strip_prefix('-').map_or((false, s), |r| (true, r));
    let (int, frac) = digits.split_once('.').unwrap_or((digits, "0"));
    let all_digits = |t: &str| !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit());
    if !all_digits(int) || !all_digits(frac) {
        return None;
    }
    let frac = frac.trim_end_matches('0');
    let mut m: i128 = 0;
    for b in int.bytes().chain(frac.bytes()) {
        m = m.checked_mul(10)?.checked_add(i128::from(b - b'0'))?;
    }
    let d = Dec::new(if neg { -m } else { m }, u8::try_from(frac.len()).ok()?);
    d.in_bounds().then_some(d)
}

fn hex(s: &str) -> Option<Vec<u8>> {
    if !s.len().is_multiple_of(2) || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).ok()).collect()
}

// @tg: implements:: [[openspec:command-line#Import value forms]]
// @tg: implements:: [[openspec:command-line#Import values are exact]]
fn value(j: Json) -> Result<Value, String> {
    const FORMS: &str = "a value is a string, a boolean, an integer, or an object with one of `dec`, `time`, `duration`, `iri` and `bytes`";
    let v = match j {
        Json::Bool(b) => Value::Bool(b),
        Json::Int(i) => Value::Int(i),
        Json::Str(s) => Value::str(&s),
        Json::Inexact(n) => return Err(format!("the number {n} is not an exact integer: write {{\"dec\": \"{n}\"}}")),
        Json::Null | Json::Arr(_) => return Err(FORMS.into()),
        Json::Obj(mut o) => {
            if o.len() != 1 {
                return Err(FORMS.into());
            }
            let (k, x) = o.remove(0);
            match (k.as_str(), x) {
                ("dec", Json::Str(s)) => {
                    Value::Dec(dec(&s).ok_or_else(|| format!("`{s}` is not a decimal of at most 28 places and 28 digits"))?)
                }
                ("time", Json::Int(t)) => Value::Time(t),
                ("duration", Json::Int(t)) => Value::Duration(t),
                ("iri", Json::Str(s)) => Value::Iri(s.as_str().into()),
                ("bytes", Json::Str(s)) => Value::Bytes(hex(&s).ok_or("`bytes` is not hexadecimal")?),
                ("dec" | "iri" | "bytes", _) => return Err(format!("`{k}` takes a string")),
                ("time" | "duration", _) => return Err(format!("`{k}` takes an integer number of microseconds")),
                _ => return Err(FORMS.into()),
            }
        }
    };
    if !v.in_bounds() {
        return Err("the value is empty or too long".into());
    }
    Ok(v)
}

/// The fields of a line, taken one by one; what is left over is unknown.
struct Fields {
    kind: String,
    rest: Vec<(String, Json)>,
}

impl Fields {
    fn take(&mut self, k: &str) -> Option<Json> {
        let i = self.rest.iter().position(|f| f.0 == k)?;
        Some(self.rest.remove(i).1)
    }
    fn name_opt(&mut self, k: &str) -> Result<Option<String>, String> {
        match self.take(k) {
            None => Ok(None),
            Some(Json::Str(s)) if !s.is_empty() && Value::str(&s).in_bounds() => Ok(Some(s)),
            Some(_) => Err(format!("`{k}` takes a name: a string that is not empty")),
        }
    }
    fn name(&mut self, k: &str) -> Result<String, String> {
        self.name_opt(k)?.ok_or_else(|| format!("a `{}` needs the field `{k}`", self.kind))
    }
}

fn decl(j: Json) -> Result<Decl, String> {
    let Json::Obj(rest) = j else { return Err("not a JSON object".into()) };
    let mut f = Fields { kind: String::new(), rest };
    f.kind = match f.take("kind") {
        Some(Json::Str(s)) => s,
        _ => return Err("the field `kind` is missing or not a string".into()),
    };
    let d = match f.kind.as_str() {
        k @ ("type" | "link_type" | "attribute") => {
            let kind = match k {
                "type" => Kind::Type,
                "link_type" => Kind::LinkType,
                _ => Kind::Attribute,
            };
            Decl::Schema { kind, name: f.name("name")?, sub_of: f.name_opt("sub_of")? }
        }
        "context" => Decl::Context { name: f.name("name")?, home: f.name_opt("in")? },
        "atom" => {
            let (name, ty, home) = (f.name("name")?, f.name("type")?, f.name_opt("in")?);
            let mut attributes = Vec::new();
            match f.take("attributes") {
                None => {}
                Some(Json::Obj(o)) => {
                    for (k, v) in o {
                        let vs = match v {
                            Json::Arr(vs) => vs,
                            v => vec![v],
                        };
                        let vs = vs.into_iter().map(value).collect::<Result<_, _>>().map_err(|e| format!("attribute `{k}`: {e}"))?;
                        attributes.push((k, vs));
                    }
                }
                Some(_) => return Err("`attributes` takes an object".into()),
            }
            Decl::Atom { name, ty, home, attributes }
        }
        "link" => {
            let (ty, from, home) = (f.name("type")?, f.name("from")?, f.name_opt("in")?);
            let object = match (f.name_opt("to")?, f.take("value")) {
                (Some(n), None) => Object::Name(n),
                (None, Some(v)) => Object::Value(value(v)?),
                _ => return Err("a `link` needs one of the fields `to` and `value`".into()),
            };
            Decl::Link { ty, from, object, home }
        }
        k => return Err(format!("unknown kind `{k}` (type, link_type, attribute, context, atom or link)")),
    };
    match f.rest.first() {
        Some((k, _)) => Err(format!("a `{}` has no field `{k}`", f.kind)),
        None => Ok(d),
    }
}

// @tg: implements:: [[openspec:command-line#Import file format]]
/// Read the declarations of a file, each with its line number.
pub fn parse(text: &str) -> Result<Vec<(usize, Decl)>, Fault> {
    let mut out = Vec::new();
    for (i, l) in text.lines().enumerate().filter(|(_, l)| !l.trim().is_empty()) {
        let line = i + 1;
        let j: Json = serde_json::from_str(l).map_err(|e| {
            // the position serde_json gives is within this line
            let m = e.to_string();
            let m = m.rsplit_once(" at line ").map_or(m.as_str(), |x| x.0);
            Fault { line, message: format!("{m} (column {})", e.column()) }
        })?;
        out.push((line, decl(j).map_err(|message| Fault { line, message })?));
    }
    Ok(out)
}

/* ---------- resolving ---------- */

/// What an import asserts.
#[derive(Debug, Default)]
pub struct Resolved {
    pub delta: Vec<NewElement>,
    /// Declared Elements and Links that were already there.
    pub unchanged: usize,
    /// The line each new Element comes from.
    pub lines: BTreeMap<Id, usize>,
    /// The names of the file and the library, for messages.
    pub names: BTreeMap<Id, String>,
}

/// Why a file cannot be resolved.
#[derive(Debug)]
pub enum ResolveError {
    Fault(Fault),
    Store(StoreError),
}

impl From<StoreError> for ResolveError {
    fn from(e: StoreError) -> Self {
        ResolveError::Store(e)
    }
}

/// The `q:Name` Atom of `symbol` for `target` in `home`, with its two key links.
// @tg: implements:: [[openspec:command-line#Import stores names]]
fn name_elements(home: Id, symbol: &str, target: Id) -> Vec<NewElement> {
    let keys = [
        KeyEntry { ty: q::SYMBOL, object: Term::Val(Value::str(symbol)), subs: vec![] },
        KeyEntry { ty: q::TARGET, object: Term::Ref(target), subs: vec![] },
    ];
    let n = content_id(blake3, home, Q_NAME, &keys);
    let mut out = vec![NewElement { id: n, home, ty: Q_NAME, link: None, valid: None }];
    out.extend(keys.into_iter().map(|e| NewElement {
        id: key_link_id(blake3, n, &e),
        home,
        ty: e.ty,
        link: Some((n, e.object)),
        valid: None,
    }));
    out
}

type LinkKey = (Id, Id, Term, Id);

struct Resolver<'a> {
    library: Id,
    /// The library's names: each symbol with its targets and their declared types.
    stored: HashMap<&'a str, Vec<(Id, Id)>>,
    /// The file's names.
    declared: HashMap<&'a str, (Id, Id)>,
    view: &'a dyn ReadView,
    ids: &'a mut dyn IdGen,
    fresh: HashSet<Id>,
    /// Live Links of the subjects read so far.
    live: HashSet<LinkKey>,
    read: HashSet<Id>,
    given: HashSet<LinkKey>,
    out: Resolved,
}

impl<'a> Resolver<'a> {
    fn stored(&self, name: &str) -> Result<Option<(Id, Id)>, String> {
        match self.stored.get(name).map(Vec::as_slice) {
            None => Ok(None),
            Some([one]) => Ok(Some(*one)),
            Some(many) => Err(format!("the name `{name}` is ambiguous: the library gives it to {} elements", many.len())),
        }
    }

    // @tg: implements:: [[openspec:command-line#Import names]]
    // @tg: implements:: [[openspec:command-line#Import name errors]]
    /// The Element of `name`, which must be one of `fits` (`None` is an Atom of a user's Type).
    fn find(&self, field: &str, name: &str, fits: &[Option<Kind>]) -> Result<Id, String> {
        let found = match self.declared.get(name) {
            Some(d) => Some(*d),
            None => self.stored(name)?,
        };
        let (id, ty) = found.ok_or_else(|| format!("`{field}`: the name `{name}` is neither in the file nor in the library"))?;
        let kind = Kind::of(ty);
        if !fits.is_empty() && !fits.contains(&kind) {
            return Err(format!("`{field}` needs {}, and `{name}` is {}", Kind::noun(fits[0]), Kind::noun(kind)));
        }
        Ok(id)
    }

    // @tg: implements:: [[openspec:command-line#Import homes]]
    fn home(&self, name: Option<&String>) -> Result<Id, String> {
        // an Atom whose Type descends from Context is a Context too: the kernel judges that
        name.map_or(Ok(self.library), |n| self.find("in", n, &[Some(Kind::Context), None]))
    }

    fn assert(&mut self, line: usize, e: NewElement) {
        self.out.lines.insert(e.id, line);
        self.out.delta.push(e);
    }

    // @tg: implements:: [[openspec:command-line#Repeating an import changes nothing]]
    fn link(&mut self, line: usize, home: Id, ty: Id, from: Id, object: Term) -> Result<(), StoreError> {
        if !self.fresh.contains(&from) && self.read.insert(from) {
            for e in self.view.scan(&ScanPattern { subject: Some(from), ..Default::default() }) {
                let e = e?;
                if let Some((s, o)) = e.link {
                    self.live.insert((e.ty, s, o, e.home));
                }
            }
        }
        let key = (ty, from, object, home);
        if !self.given.insert(key.clone()) {
            return Ok(());
        }
        if self.live.contains(&key) {
            self.out.unchanged += 1;
            return Ok(());
        }
        let id = self.ids.next_id();
        self.assert(line, NewElement { id, home, ty, link: Some((from, key.2)), valid: None });
        Ok(())
    }
}

/// The elements that `decls` add to `library`, whose names in `view` are `stored`.
pub fn resolve(
    decls: &[(usize, Decl)],
    library: Id,
    stored: &[NameEntry],
    view: &dyn ReadView,
    ids: &mut dyn IdGen,
) -> Result<Resolved, ResolveError> {
    let mut r = Resolver {
        library,
        stored: HashMap::new(),
        declared: HashMap::new(),
        view,
        ids,
        fresh: HashSet::new(),
        live: HashSet::new(),
        read: HashSet::new(),
        given: HashSet::new(),
        out: Resolved::default(),
    };
    for n in stored {
        r.stored.entry(n.symbol.as_str()).or_default().push((n.target, n.declared_type));
        r.out.names.insert(n.target, n.symbol.to_string());
    }
    let at = |line: usize| move |message: String| ResolveError::Fault(Fault { line, message });

    // Give every declared name its id first, so that lines may come in any order. The type of
    // an Atom, and every Home, are names themselves: they are filled in below.
    let mut first: HashMap<&str, usize> = HashMap::new();
    for (line, d) in decls {
        let (name, ty) = match d {
            Decl::Schema { kind, name, .. } => (name, kind.ty()),
            Decl::Context { name, .. } => (name, Kind::Context.ty()),
            Decl::Atom { name, .. } => (name, Id(0)),
            Decl::Link { .. } => continue,
        };
        if let Some(l) = first.insert(name, *line) {
            return Err(at(*line)(format!("the name `{name}` is already declared on line {l}")));
        }
        let id = match r.stored(name).map_err(at(*line))? {
            Some((id, _)) => id,
            None => {
                let id = r.ids.next_id();
                r.fresh.insert(id);
                id
            }
        };
        r.declared.insert(name, (id, ty));
        r.out.names.insert(id, name.clone());
    }

    for (line, d) in decls {
        let line = *line;
        let (name, ty, home) = match d {
            Decl::Schema { kind, name, .. } => (name, kind.ty(), library),
            Decl::Context { name, home } => (name, Kind::Context.ty(), r.home(home.as_ref()).map_err(at(line))?),
            Decl::Atom { name, ty, home, .. } => {
                let ty = r.find("type", ty, &[Some(Kind::Type)]).map_err(at(line))?;
                (name, ty, r.home(home.as_ref()).map_err(at(line))?)
            }
            Decl::Link { ty, from, object, home } => {
                let home = r.home(home.as_ref()).map_err(at(line))?;
                let from = r.find("from", from, &[]).map_err(at(line))?;
                let (fits, object): (&[_], _) = match object {
                    Object::Name(n) => (&[Some(Kind::LinkType)], Term::Ref(r.find("to", n, &[]).map_err(at(line))?)),
                    Object::Value(v) => (&[Some(Kind::Attribute), Some(Kind::LinkType)], Term::Val(v.clone())),
                };
                let ty = r.find("type", ty, fits).map_err(at(line))?;
                r.link(line, home, ty, from, object)?;
                continue;
            }
        };
        let (id, _) = r.declared[name.as_str()];
        if r.fresh.contains(&id) {
            r.assert(line, NewElement { id, home, ty, link: None, valid: None });
            for e in name_elements(library, name, id) {
                r.assert(line, e);
            }
        } else {
            let same = view.get(id)?.is_some_and(|e| e.is_atom() && e.ty == ty && e.home == home);
            if !same {
                return Err(at(line)(format!("the library already has a `{name}` with another type or another context")));
            }
            r.out.unchanged += 1;
        }
        match d {
            Decl::Schema { kind, sub_of: Some(s), .. } => {
                let s = r.find("sub_of", s, &[Some(*kind)]).map_err(at(line))?;
                r.link(line, library, prelude::SUB_OF, id, Term::Ref(s))?;
            }
            // @tg: implements:: [[openspec:command-line#Import attributes]]
            Decl::Atom { attributes, .. } => {
                for (a, vs) in attributes {
                    let a = r.find("attributes", a, &[Some(Kind::Attribute)]).map_err(at(line))?;
                    for v in vs {
                        r.link(line, home, a, id, Term::Val(v.clone()))?;
                    }
                }
            }
            _ => {}
        }
    }
    Ok(r.out)
}

/* ---------- committing ---------- */

fn describe(v: &Violation, r: &Resolved) -> String {
    let builtins = NameMap::with_builtins();
    let label = |i: &Id| {
        let name = |i: &Id| r.names.get(i).cloned().unwrap_or_else(|| builtins.label(*i));
        // a Link has no name: say what it connects
        let link = r.delta.iter().find(|e| e.id == *i).and_then(|e| e.link.as_ref().map(|l| (e.ty, l)));
        let name = match link {
            Some((ty, (s, Term::Ref(o)))) => format!("{} -{}-> {}", name(s), name(&ty), name(o)),
            Some((ty, (s, Term::Val(_)))) => format!("{} -{}-> a value", name(s), name(&ty)),
            None => name(i),
        };
        match r.lines.get(i) {
            Some(l) => format!("{name} (line {l})"),
            None => name,
        }
    };
    let source = match &v.source {
        Source::Kernel => "kernel",
        Source::Checker(c) => c,
    };
    let elements: Vec<String> = v.elements.iter().map(label).collect();
    let context = v.context.as_ref().map(|c| format!(" in {}", label(c))).unwrap_or_default();
    format!("  {source}/{}: {}{context}", v.rule, elements.join(", "))
}

// @tg: implements:: [[openspec:command-line#Import is one checked commit]]
// @tg: implements:: [[openspec:command-line#Import chooses and reports the library]]
/// Import `text` into `store` and return the report.
pub fn import_into<S: Store>(store: &S, text: &str, home: Option<Id>) -> Result<serde_json::Value, CliError> {
    let storage = |e: StoreError| fail(format!("store: {e}"));
    let decls = parse(text).map_err(|e| fail(e.to_string()))?;
    let mut ids = UlidGen::new();
    // as of a transaction time, so that an Element valid only later still counts as there
    let view = store.view(AsOf::Tx(store.last_commit())).map_err(storage)?;
    let (library, stored) = match home {
        Some(h) => {
            if !view.get(h).map_err(storage)?.is_some_and(|e| e.ty == Q_LIBRARY) {
                return Err(fail(format!("--home 0x{:x}: no such library in this store", h.0)));
            }
            (h, names(&view, h).map_err(storage)?)
        }
        None => (ids.next_id(), Vec::new()),
    };
    let mut r = resolve(&decls, library, &stored, &view, &mut ids).map_err(|e| match e {
        ResolveError::Fault(f) => fail(f.to_string()),
        ResolveError::Store(e) => storage(e),
    })?;
    drop(view);
    if home.is_none() {
        r.delta.push(NewElement { id: library, home: prelude::ROOT, ty: Q_LIBRARY, link: None, valid: None });
    }
    let mut at = None;
    if !r.delta.is_empty() {
        let codec = LeanCodec::new().map_err(|e| fail(format!("the Lean codec does not start: {e:?}")))?;
        let checker = TxChecker::new(Writer::Client, Arc::new(codec)).map_err(|e| fail(e.to_string()))?;
        let mut tx = store.write().map_err(storage)?;
        for e in &r.delta {
            tx.put(e.clone());
        }
        metastrudel_core::kernel::commit(tx, &checker).map_err(|e| match e {
            CommitError::Violations(vs) => {
                let lines: Vec<String> = vs.iter().map(|v| describe(v, &r)).collect();
                fail(format!("rejected with {} violation(s), nothing imported:\n{}", vs.len(), lines.join("\n")))
            }
            e => fail(format!("nothing imported: {e}")),
        })?;
        at = Some(store.last_commit());
    }
    Ok(serde_json::json!({
        "library": format!("0x{:x}", library.0),
        "asserted": r.delta.len(),
        "unchanged": r.unchanged,
        "tx": at,
    }))
}

#[cfg(test)]
#[path = "import_tests.rs"]
mod tests;
