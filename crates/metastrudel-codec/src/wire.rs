//! The codec wire format (design D8), mirroring `lean/Metastrudel/Wire.lean`.
//!
//! A payload is the magic `MSQW`, the format byte 1 and a kind byte, then the
//! body. Fields are big-endian: `u32` counts, lengths and AST naturals; Bool as
//! one byte 0 or 1; ids as 16 bytes; Values and link objects in the identity
//! encoding; Strings as `u32` length and UTF-8; `Option` as a presence byte; and
//! Elements in the storage encoding `0x01` with a `u32` length prefix. A request
//! or a response body is a sequence of payloads.
//!
//! The decoders are total: they read with an explicit nesting budget
//! (`MAX_DEPTH`, as `Query.maxDepth`) and reject anything that is not exactly
//! an encoding, as the Lean decoders do.

use metastrudel_core::codec::{self as storage, enc_id, enc_interval, enc_term, enc_value, Reader};
use metastrudel_core::query::*;
use metastrudel_core::types::{Element, Id, NewElement};
use smol_str::SmolStr;

pub const MAGIC: [u8; 4] = *b"MSQW";
pub const FORMAT: u8 = 1;
/// The nesting bound of the query AST (`Query.maxDepth`).
pub const MAX_DEPTH: usize = 4096;
/// The request bound (`Wire.maxRequest`).
pub const MAX_REQUEST: usize = 64 * 1024 * 1024;

/// The eleven payloads of design D8.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Payload {
    Program(Program),
    Elements(Vec<Element>),
    NewElements(Vec<NewElement>),
    NameTable(Vec<NameEntry>),
    Locals(Vec<Local>),
    CodecError(CodecError),
    Text(String),
    Hints(Vec<String>),
    Id(Id),
    Ids(Vec<Id>),
    Clauses(Vec<Clause>),
}

impl Payload {
    /// The kind byte (1–11).
    pub fn kind(&self) -> u8 {
        match self {
            Payload::Program(_) => 1,
            Payload::Elements(_) => 2,
            Payload::NewElements(_) => 3,
            Payload::NameTable(_) => 4,
            Payload::Locals(_) => 5,
            Payload::CodecError(_) => 6,
            Payload::Text(_) => 7,
            Payload::Hints(_) => 8,
            Payload::Id(_) => 9,
            Payload::Ids(_) => 10,
            Payload::Clauses(_) => 11,
        }
    }
}

/// Bytes that are not a sequence of payloads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WireError(pub &'static str);

impl From<storage::DecodeError> for WireError {
    fn from(e: storage::DecodeError) -> Self {
        WireError(e.0)
    }
}

type R<T> = Result<T, WireError>;

// ---------------------------------------------------------------- encoding

fn u32_(out: &mut Vec<u8>, n: u32) {
    out.extend_from_slice(&n.to_be_bytes());
}

fn count(out: &mut Vec<u8>, n: usize) {
    u32_(out, n as u32);
}

fn str_(out: &mut Vec<u8>, s: &str) {
    count(out, s.len());
    out.extend_from_slice(s.as_bytes());
}

fn list<T>(out: &mut Vec<u8>, xs: &[T], f: impl Fn(&mut Vec<u8>, &T)) {
    count(out, xs.len());
    for x in xs {
        f(out, x);
    }
}

fn slot(out: &mut Vec<u8>, s: &Slot) {
    match s {
        Slot::Var(i) => {
            out.push(0);
            u32_(out, *i)
        }
        Slot::Const(x) => {
            out.push(1);
            enc_id(out, *x)
        }
        Slot::Val(v) => {
            out.push(2);
            enc_value(out, v)
        }
    }
}

fn opt<T>(out: &mut Vec<u8>, x: &Option<T>, f: impl Fn(&mut Vec<u8>, &T)) {
    match x {
        None => out.push(0),
        Some(x) => {
            out.push(1);
            f(out, x)
        }
    }
}

fn term(out: &mut Vec<u8>, t: &Term) {
    match t {
        Term::Var(i) => {
            out.push(0);
            u32_(out, *i)
        }
        Term::Const(x) => {
            out.push(1);
            enc_id(out, *x)
        }
        Term::Val(v) => {
            out.push(2);
            enc_value(out, v)
        }
        Term::App(f, args) => {
            out.push(3);
            enc_id(out, *f);
            list(out, args, term)
        }
        Term::Lam(b, t) => {
            out.push(4);
            u32_(out, *b);
            term(out, t)
        }
    }
}

fn match_pat(out: &mut Vec<u8>, m: &MatchPat) {
    for s in [&m.id, &m.home, &m.ty, &m.subject, &m.object] {
        opt(out, s, slot);
    }
    out.push(m.with_subtypes as u8);
    opt(out, &m.shape, |out, s| out.push(matches!(s, Shape::Link) as u8));
}

fn goal(out: &mut Vec<u8>, g: &Goal) {
    match g {
        Goal::Match(m) => {
            out.push(0);
            match_pat(out, m)
        }
        Goal::Call(p, args) => {
            out.push(1);
            enc_id(out, *p);
            list(out, args, term)
        }
        Goal::Or(l, r) => {
            out.push(2);
            list(out, l, goal);
            list(out, r, goal)
        }
        Goal::Not(b) => {
            out.push(3);
            list(out, b, goal)
        }
        Goal::Pi(x, b) => {
            out.push(4);
            u32_(out, *x);
            list(out, b, goal)
        }
        Goal::Sigma(x, b) => {
            out.push(5);
            u32_(out, *x);
            list(out, b, goal)
        }
        Goal::Hyp(a, b) => {
            out.push(6);
            list(out, a, clause);
            list(out, b, goal)
        }
        Goal::Within(s, b) => {
            out.push(7);
            slot(out, s);
            list(out, b, goal)
        }
    }
}

fn clause(out: &mut Vec<u8>, c: &Clause) {
    enc_id(out, c.pred);
    list(out, &c.args, term);
    list(out, &c.body, goal);
}

fn local(out: &mut Vec<u8>, l: &Local) {
    match l {
        Local::Pred { name, arity } => {
            out.push(0);
            str_(out, name);
            u32_(out, *arity)
        }
        Local::Sym { name } => {
            out.push(1);
            str_(out, name)
        }
    }
}

fn new_element(out: &mut Vec<u8>, n: &NewElement) {
    enc_id(out, n.id);
    enc_id(out, n.home);
    enc_id(out, n.ty);
    opt(out, &n.link, |out, (s, o)| {
        enc_id(out, *s);
        enc_term(out, o)
    });
    opt(out, &n.valid, enc_interval);
}

fn error_at(out: &mut Vec<u8>, a: &ErrorAt) {
    match a {
        ErrorAt::Id(x) => {
            out.push(0);
            enc_id(out, *x)
        }
        ErrorAt::Pos { line, col } => {
            out.push(1);
            u32_(out, *line);
            u32_(out, *col)
        }
        ErrorAt::None => out.push(2),
    }
}

/// Appends one payload.
pub fn encode_into(out: &mut Vec<u8>, p: &Payload) {
    out.extend_from_slice(&MAGIC);
    out.push(FORMAT);
    out.push(p.kind());
    match p {
        Payload::Program(q) => list(out, &q.clauses, clause),
        Payload::Elements(es) => list(out, es, |out, e| str_bytes(out, &storage::encode(e))),
        Payload::NewElements(ns) => list(out, ns, new_element),
        Payload::NameTable(t) => list(out, t, |out, n| {
            str_(out, &n.symbol);
            enc_id(out, n.target);
            enc_id(out, n.declared_type)
        }),
        Payload::Locals(ls) => list(out, ls, local),
        Payload::CodecError(e) => {
            out.push(e.code as u8);
            error_at(out, &e.at);
            str_(out, &e.detail)
        }
        Payload::Text(s) => str_(out, s),
        Payload::Hints(h) => list(out, h, |out, s| str_(out, s)),
        Payload::Id(i) => enc_id(out, *i),
        Payload::Ids(is) => list(out, is, |out, i| enc_id(out, *i)),
        Payload::Clauses(cs) => list(out, cs, clause),
    }
}

fn str_bytes(out: &mut Vec<u8>, b: &[u8]) {
    count(out, b.len());
    out.extend_from_slice(b);
}

/// A request: the payloads, one after another.
pub fn encode(ps: &[Payload]) -> Vec<u8> {
    let mut out = Vec::new();
    for p in ps {
        encode_into(&mut out, p);
    }
    out
}

// ---------------------------------------------------------------- decoding

struct D<'a>(Reader<'a>);

impl<'a> D<'a> {
    fn byte(&mut self) -> R<u8> {
        Ok(self.0.byte()?)
    }
    fn u32_(&mut self) -> R<u32> {
        Ok(u32::from_be_bytes(self.0.take(4)?.try_into().unwrap()))
    }
    fn bool_(&mut self) -> R<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(WireError("bool")),
        }
    }
    fn id(&mut self) -> R<Id> {
        Ok(self.0.id()?)
    }
    fn str_(&mut self) -> R<String> {
        let b = self.0.len_bytes()?;
        std::str::from_utf8(b).map(str::to_string).map_err(|_| WireError("utf-8"))
    }
    fn opt<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<T>> {
        match self.byte()? {
            0 => Ok(None),
            1 => f(self).map(Some),
            _ => Err(WireError("option")),
        }
    }
    fn list<T>(&mut self, mut f: impl FnMut(&mut Self) -> R<T>) -> R<Vec<T>> {
        let n = self.u32_()? as usize;
        // Every item takes at least one byte, so a count past the input fails early.
        if n > self.0.rest().len() {
            return Err(WireError("count past the input"));
        }
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(f(self)?);
        }
        Ok(v)
    }
    fn slot(&mut self) -> R<Slot> {
        match self.byte()? {
            0 => Ok(Slot::Var(self.u32_()?)),
            1 => Ok(Slot::Const(self.id()?)),
            2 => Ok(Slot::Val(self.0.value()?)),
            _ => Err(WireError("slot tag")),
        }
    }
    /// `decT d`: fuel `d`, one unit per level.
    fn term(&mut self, d: usize) -> R<Term> {
        if d == 0 {
            return Err(WireError("nesting"));
        }
        match self.byte()? {
            0 => Ok(Term::Var(self.u32_()?)),
            1 => Ok(Term::Const(self.id()?)),
            2 => Ok(Term::Val(self.0.value()?)),
            3 => {
                let f = self.id()?;
                Ok(Term::App(f, self.list(|s| s.term(d - 1))?))
            }
            4 => {
                let b = self.u32_()?;
                Ok(Term::Lam(b, Box::new(self.term(d - 1)?)))
            }
            _ => Err(WireError("term tag")),
        }
    }
    fn match_pat(&mut self) -> R<MatchPat> {
        let id = self.opt(Self::slot)?;
        let home = self.opt(Self::slot)?;
        let ty = self.opt(Self::slot)?;
        let subject = self.opt(Self::slot)?;
        let object = self.opt(Self::slot)?;
        let with_subtypes = self.bool_()?;
        let shape = self.opt(|s| match s.byte()? {
            0 => Ok(Shape::Atom),
            1 => Ok(Shape::Link),
            _ => Err(WireError("shape")),
        })?;
        Ok(MatchPat { id, home, ty, subject, object, with_subtypes, shape })
    }
    /// `decG d`.
    fn goal(&mut self, d: usize) -> R<Goal> {
        if d == 0 {
            return Err(WireError("nesting"));
        }
        let e = d - 1;
        match self.byte()? {
            0 => Ok(Goal::Match(self.match_pat()?)),
            1 => {
                let p = self.id()?;
                Ok(Goal::Call(p, self.list(|s| s.term(e))?))
            }
            2 => {
                let l = self.list(|s| s.goal(e))?;
                Ok(Goal::Or(l, self.list(|s| s.goal(e))?))
            }
            3 => Ok(Goal::Not(self.list(|s| s.goal(e))?)),
            4 => {
                let x = self.u32_()?;
                Ok(Goal::Pi(x, self.list(|s| s.goal(e))?))
            }
            5 => {
                let x = self.u32_()?;
                Ok(Goal::Sigma(x, self.list(|s| s.goal(e))?))
            }
            6 => {
                let a = self.list(|s| s.clause(e))?;
                Ok(Goal::Hyp(a, self.list(|s| s.goal(e))?))
            }
            7 => {
                let sl = self.slot()?;
                Ok(Goal::Within(sl, self.list(|s| s.goal(e))?))
            }
            _ => Err(WireError("goal tag")),
        }
    }
    /// `decC d`.
    fn clause(&mut self, d: usize) -> R<Clause> {
        if d == 0 {
            return Err(WireError("nesting"));
        }
        let pred = self.id()?;
        let args = self.list(|s| s.term(d - 1))?;
        let body = self.list(|s| s.goal(d - 1))?;
        Ok(Clause { pred, args, body })
    }
    fn local(&mut self) -> R<Local> {
        match self.byte()? {
            0 => {
                let name = SmolStr::new(self.str_()?);
                Ok(Local::Pred { name, arity: self.u32_()? })
            }
            1 => Ok(Local::Sym { name: SmolStr::new(self.str_()?) }),
            _ => Err(WireError("local tag")),
        }
    }
    fn element(&mut self) -> R<Element> {
        Ok(storage::decode(self.0.len_bytes()?)?)
    }
    fn new_element(&mut self) -> R<NewElement> {
        let id = self.id()?;
        let home = self.id()?;
        let ty = self.id()?;
        let link = self.opt(|s| {
            let sub = s.id()?;
            Ok((sub, s.0.term()?))
        })?;
        let valid = self.opt(|s| Ok(s.0.interval()?))?;
        Ok(NewElement { id, home, ty, link, valid })
    }
    fn codec_error(&mut self) -> R<CodecError> {
        let code = code_of(self.byte()?).ok_or(WireError("error code"))?;
        let at = match self.byte()? {
            0 => ErrorAt::Id(self.id()?),
            1 => {
                let line = self.u32_()?;
                ErrorAt::Pos { line, col: self.u32_()? }
            }
            2 => ErrorAt::None,
            _ => return Err(WireError("error position tag")),
        };
        Ok(CodecError { code, at, detail: self.str_()? })
    }
    fn payload(&mut self) -> R<Payload> {
        if self.0.take(4)? != MAGIC {
            return Err(WireError("magic"));
        }
        if self.byte()? != FORMAT {
            return Err(WireError("format"));
        }
        let top = MAX_DEPTH + 1;
        Ok(match self.byte()? {
            1 => Payload::Program(Program { clauses: self.list(|s| s.clause(top))? }),
            2 => Payload::Elements(self.list(Self::element)?),
            3 => Payload::NewElements(self.list(Self::new_element)?),
            4 => Payload::NameTable(self.list(|s| {
                let symbol = SmolStr::new(s.str_()?);
                let target = s.id()?;
                Ok(NameEntry { symbol, target, declared_type: s.id()? })
            })?),
            5 => Payload::Locals(self.list(Self::local)?),
            6 => Payload::CodecError(self.codec_error()?),
            7 => Payload::Text(self.str_()?),
            8 => Payload::Hints(self.list(Self::str_)?),
            9 => Payload::Id(self.id()?),
            10 => Payload::Ids(self.list(Self::id)?),
            11 => Payload::Clauses(self.list(|s| s.clause(top))?),
            _ => return Err(WireError("payload kind")),
        })
    }
}

/// The codec error code with this wire number.
pub fn code_of(n: u8) -> Option<CodecErrorCode> {
    use CodecErrorCode::*;
    const ALL: [CodecErrorCode; 16] = [
        ParseError, UnsupportedConstruct, UnsupportedBuiltin, FloatNumber, BadValue, UnknownName,
        AmbiguousName, BadArity, BadSlot, HeadNotPredicate, NotAProgram, MissingNode,
        MalformedNode, NonCanonical, TooLarge, NotAClause,
    ];
    ALL.into_iter().find(|c| *c as u8 == n)
}

/// The spec name of a code (`bad-slot`, …).
pub fn code_name(c: CodecErrorCode) -> &'static str {
    use CodecErrorCode::*;
    match c {
        ParseError => "parse-error",
        UnsupportedConstruct => "unsupported-construct",
        UnsupportedBuiltin => "unsupported-builtin",
        FloatNumber => "float-number",
        BadValue => "bad-value",
        UnknownName => "unknown-name",
        AmbiguousName => "ambiguous-name",
        BadArity => "bad-arity",
        BadSlot => "bad-slot",
        HeadNotPredicate => "head-not-predicate",
        NotAProgram => "not-a-program",
        MissingNode => "missing-node",
        MalformedNode => "malformed-node",
        NonCanonical => "non-canonical",
        TooLarge => "too-large",
        NotAClause => "not-a-clause",
    }
}

/// A sequence of payloads filling the whole buffer, within the request bound.
// @tg: implements:: [[openspec:query-codec#Marshalling round trip]]
pub fn decode(b: &[u8]) -> Result<Vec<Payload>, WireError> {
    if b.len() > MAX_REQUEST {
        return Err(WireError("over the request bound"));
    }
    let mut d = D(Reader::new(b));
    let mut out = Vec::new();
    while !d.0.rest().is_empty() {
        out.push(d.payload()?);
    }
    Ok(out)
}
