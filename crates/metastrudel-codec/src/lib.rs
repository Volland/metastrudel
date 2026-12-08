//! The query codec over the Lean exports (design D10 of the query codec).
//!
//! [`wire`] mirrors `Wire.lean`; [`LeanCodec`] implements
//! [`metastrudel_core::query::Codec`] by sending wire requests to the Lean
//! worker pool of `metastrudel-lean-sys` on the reserved lane; [`load`],
//! [`load_home`], [`names`] and [`store_hints`] read and write the `q:`
//! Elements of a view. This is the only crate that reads `q:` Elements: engines
//! and the planner read stored queries through the decoded form and
//! [`Codec::clauses_of`].

pub mod wire;

pub use metastrudel_core::query::{Codec, CodecFailure};

use metastrudel_core::kernel::{Delta, Op};
use metastrudel_core::query::*;
use metastrudel_core::store::{IdGen, ReadView, StoreError};
use metastrudel_core::types::{
    Element, Id, NewElement, ScanPattern, Shape as ElShape, Term as ElTerm, TyFilter, Value,
};
use metastrudel_core::vocab::Q_NAME;
use metastrudel_lean_sys::{self as sys, CallError, EntryPoint, Lane, Pool};
use std::collections::HashSet;
use wire::Payload;

/// `q:` link types this crate reads (ids of `Vocab.lean`).
pub mod q {
    use metastrudel_core::types::Id;
    /// `q:clause`: Program → Clause.
    pub const CLAUSE: Id = Id(32800);
    /// `q:target`: Name → target, Const → target.
    pub const TARGET: Id = Id(32814);
    /// `q:pos`: the position of a `q:clause`, `q:arg`, `q:body` or `q:assume` Link.
    pub const POS: Id = Id(32820);
    /// `q:symbol`: Name → Str.
    pub const SYMBOL: Id = Id(32822);
    /// `q:hints`: Clause → Str, a non-key Attribute.
    pub const HINTS: Id = Id(32824);
}

/// The codec over the Lean exports. Every call runs on the reserved worker of
/// the pool, and the response is decoded there too (its stack bounds nesting).
#[derive(Clone, Copy)]
pub struct LeanCodec {
    pool: &'static Pool,
}

impl LeanCodec {
    /// The codec over the process-wide pool (started on first use).
    pub fn new() -> Result<LeanCodec, sys::StartError> {
        Ok(LeanCodec { pool: sys::pool()? })
    }

    /// The codec over a given pool.
    pub fn with_pool(pool: &'static Pool) -> LeanCodec {
        LeanCodec { pool }
    }

    /// Sends `req` to `f` and returns the decoded response payloads.
    fn call(&self, f: EntryPoint, req: Vec<Payload>) -> Result<Vec<Payload>, CodecFailure> {
        let r = self.pool.run(Lane::Reserved, move || {
            let bytes = wire::encode(&req);
            // SAFETY: `f` is an entry point of `metastrudel-lean-sys`.
            let (status, body) = unsafe { sys::call_raw(f, &bytes) };
            (status, wire::decode(&body))
        });
        let (status, body) = r.map_err(failure)?;
        match (CallError::from_status(status, Vec::new()), body) {
            (Ok(_), Ok(ps)) => Ok(ps),
            (Err(CallError::Codec(_)), Ok(ps)) => match ps.as_slice() {
                [Payload::CodecError(e)] => Err(CodecFailure::Codec(e.clone())),
                _ => Err(CodecFailure::Internal),
            },
            (Err(e), _) => Err(failure(e)),
            // A response that does not decode is a fault of this side, not the caller's.
            (Ok(_), Err(_)) => Err(CodecFailure::Internal),
        }
    }
}

fn failure(e: CallError) -> CodecFailure {
    match e {
        CallError::Codec(_) | CallError::Frontend(_) | CallError::Internal => CodecFailure::Internal,
        CallError::Malformed => CodecFailure::MalformedRequest,
        CallError::NotReady => CodecFailure::NotReady,
    }
}

fn unexpected<T>() -> Result<T, CodecFailure> {
    Err(CodecFailure::Internal)
}

// @tg: implements:: [[openspec:query-codec#Codec exported over the C ABI]]
impl Codec for LeanCodec {
    fn parse(
        &self,
        text: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        let req = vec![Payload::Id(home), Payload::NameTable(names.to_vec()), Payload::Text(text.into())];
        match <[Payload; 3]>::try_from(self.call(sys::metastrudel_parse, req)?) {
            Ok([Payload::Program(q), Payload::Locals(ls), Payload::Hints(hs)]) => Ok((q, ls, hs)),
            _ => unexpected(),
        }
    }

    fn print(
        &self,
        program: &Program,
        names: &[NameEntry],
        home: Id,
        locals: &[Local],
        hints: &[Option<String>],
    ) -> Result<String, CodecFailure> {
        let hs = hints.iter().map(|h| h.clone().unwrap_or_default()).collect();
        let req = vec![
            Payload::Id(home),
            Payload::NameTable(names.to_vec()),
            Payload::Program(program.clone()),
            Payload::Locals(locals.to_vec()),
            Payload::Hints(hs),
        ];
        match <[Payload; 1]>::try_from(self.call(sys::metastrudel_print, req)?) {
            Ok([Payload::Text(t)]) => Ok(t),
            _ => unexpected(),
        }
    }

    fn encode(
        &self,
        home: Id,
        program: &Program,
        locals: &[Local],
    ) -> Result<Vec<NewElement>, CodecFailure> {
        let req = vec![Payload::Id(home), Payload::Program(program.clone()), Payload::Locals(locals.to_vec())];
        match <[Payload; 1]>::try_from(self.call(sys::metastrudel_encode, req)?) {
            Ok([Payload::NewElements(ns)]) => Ok(ns),
            _ => unexpected(),
        }
    }

    fn decode(&self, q: &QueryGraph) -> Result<(Program, Vec<Local>), CodecFailure> {
        let req = vec![Payload::Id(q.home), Payload::Id(q.root), Payload::Elements(q.elements.clone())];
        match <[Payload; 2]>::try_from(self.call(sys::metastrudel_decode, req)?) {
            Ok([Payload::Program(p), Payload::Locals(ls)]) => Ok((p, ls)),
            _ => unexpected(),
        }
    }

    // @tg: implements:: [[openspec:query-codec#Clauses of a predicate]]
    fn clauses_of(&self, home: Id, pred: Id, elements: &[Element]) -> Result<Vec<Clause>, CodecFailure> {
        let req = vec![Payload::Id(home), Payload::Id(pred), Payload::Elements(elements.to_vec())];
        match <[Payload; 1]>::try_from(self.call(sys::metastrudel_clauses, req)?) {
            Ok([Payload::Clauses(cs)]) => Ok(cs),
            _ => unexpected(),
        }
    }

    // @tg: implements:: [[openspec:query-codec#Clause heads of a home]]
    fn clause_heads(&self, home: Id, elements: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure> {
        let req = vec![Payload::Id(home), Payload::Elements(elements.to_vec())];
        match <[Payload; 2]>::try_from(self.call(sys::metastrudel_heads, req)?) {
            Ok([Payload::Ids(xs), Payload::Ids(ps)]) if xs.len() == ps.len() => Ok(xs.into_iter().zip(ps).collect()),
            _ => unexpected(),
        }
    }

    // @tg: implements:: [[openspec:query-codec#Retracting a stored query]]
    fn retract_program(&self, home: Id, root: Id, elements: &[Element]) -> Result<Delta, CodecFailure> {
        let req = vec![Payload::Id(home), Payload::Id(root), Payload::Elements(elements.to_vec())];
        match <[Payload; 1]>::try_from(self.call(sys::metastrudel_retract, req)?) {
            Ok([Payload::Ids(ids)]) => Ok(ids.into_iter().map(Op::Retract).collect()),
            _ => unexpected(),
        }
    }
}

fn scan(view: &impl ReadView, pat: ScanPattern) -> Result<Vec<Element>, StoreError> {
    view.scan_all(&pat)
}

// @tg: implements:: [[openspec:query-codec#Stored-query homes]]
/// The stored query at `root`: its home h and its key closure — the root, every
/// Link homed in h whose subject is in the set, and every Element homed in h
/// that such a Link points at, transitively. `None` when `root` is not live;
/// a store fault is returned as it came.
pub fn load(view: &impl ReadView, root: Id) -> Result<Option<QueryGraph>, StoreError> {
    let Some(r) = view.get(root)? else { return Ok(None) };
    let home = r.home;
    let mut seen: HashSet<Id> = [root].into();
    let mut elements = vec![r];
    let mut i = 0;
    while i < elements.len() {
        let x = elements[i].id;
        i += 1;
        for l in scan(view, ScanPattern { subject: Some(x), home: Some(home), ..Default::default() })? {
            let obj = match &l.link {
                Some((_, ElTerm::Ref(o))) => Some(*o),
                _ => None,
            };
            if seen.insert(l.id) {
                elements.push(l);
            }
            if let Some(o) = obj {
                if !seen.contains(&o) {
                    if let Some(e) = view.get(o)?.filter(|e| e.home == home) {
                        seen.insert(o);
                        elements.push(e);
                    }
                }
            }
        }
    }
    elements.sort_by_key(|e| e.id);
    Ok(Some(QueryGraph { home, root, elements }))
}

/// The live Elements homed in `home`, in id order: the input of
/// [`Codec::clauses_of`] and [`Codec::retract_program`].
pub fn load_home(view: &impl ReadView, home: Id) -> Result<Vec<Element>, StoreError> {
    let mut es = scan(view, ScanPattern { home: Some(home), ..Default::default() })?;
    es.sort_by_key(|e| e.id);
    Ok(es)
}

// @tg: implements:: [[openspec:query-codec#Name table]]
/// The name table of `scope`: (symbol, target, the target's declared type) for
/// every live `q:Name` atom that is a member of `scope` and has a Str `q:symbol`
/// and a live `q:target`, sorted by symbol then target. A Name missing either
/// Link, or whose target is not live, is left out.
pub fn names(view: &impl ReadView, scope: Id) -> Result<Vec<NameEntry>, StoreError> {
    let pat = ScanPattern {
        shape: Some(ElShape::Atom),
        ty: Some(TyFilter::Exact(Q_NAME)),
        member_of: Some(scope),
        ..Default::default()
    };
    let mut out: Vec<NameEntry> = Vec::new();
    for n in scan(view, pat)? {
        let links = scan(view, ScanPattern { subject: Some(n.id), ..Default::default() })?;
        let symbol = links.iter().find_map(|l| match &l.link {
            Some((_, ElTerm::Val(Value::Str(s)))) if l.ty == q::SYMBOL => Some(s.clone()),
            _ => None,
        });
        let target = links.iter().find_map(|l| match &l.link {
            Some((_, ElTerm::Ref(t))) if l.ty == q::TARGET => Some(*t),
            _ => None,
        });
        let (Some(symbol), Some(target)) = (symbol, target) else { continue };
        let Some(t) = view.get(target)? else { continue };
        out.push(NameEntry { symbol, target, declared_type: t.ty });
    }
    out.sort_by(|a, b| (&a.symbol, a.target).cmp(&(&b.symbol, b.target)));
    out.dedup();
    Ok(out)
}

/// The clause ids of the program at `root` among `encoded` (the output of
/// [`Codec::encode`]), in clause order (by the `q:pos` of each `q:clause` Link).
pub fn clause_ids(root: Id, encoded: &[NewElement]) -> Vec<Id> {
    let mut cs: Vec<(i64, Id)> = encoded
        .iter()
        .filter(|n| n.ty == q::CLAUSE)
        .filter_map(|n| match &n.link {
            Some((s, ElTerm::Ref(c))) if *s == root => {
                let pos = encoded.iter().find_map(|p| match &p.link {
                    Some((s2, ElTerm::Val(Value::Int(i)))) if p.ty == q::POS && *s2 == n.id => Some(*i),
                    _ => None,
                })?;
                Some((pos, *c))
            }
            _ => None,
        })
        .collect();
    cs.sort();
    cs.into_iter().map(|(_, c)| c).collect()
}

/// The stored hints of the program in `g`, one per clause in clause order (by
/// the `q:pos` of each `q:clause` Link of the root): the Str of the clause's
/// `q:hints` Link, or `None`. The input `hints` of [`Codec::print`].
pub fn stored_hints(g: &QueryGraph) -> Vec<Option<String>> {
    let pos_of = |link: Id| {
        g.elements.iter().find_map(|p| match &p.link {
            Some((s, ElTerm::Val(Value::Int(i)))) if p.ty == q::POS && *s == link => Some(*i),
            _ => None,
        })
    };
    let mut cs: Vec<(i64, Id)> = g
        .elements
        .iter()
        .filter_map(|l| match &l.link {
            Some((s, ElTerm::Ref(c))) if l.ty == q::CLAUSE && *s == g.root => Some((pos_of(l.id)?, *c)),
            _ => None,
        })
        .collect();
    cs.sort();
    cs.into_iter()
        .map(|(_, c)| {
            g.elements.iter().find_map(|h| match &h.link {
                Some((s, ElTerm::Val(Value::Str(t)))) if h.ty == q::HINTS && *s == c => Some(t.to_string()),
                _ => None,
            })
        })
        .collect()
}

/// The root of an encoded program: its one `q:Program` atom.
pub fn root_of(encoded: &[NewElement]) -> Option<Id> {
    use metastrudel_core::vocab::Q_PROGRAM;
    encoded.iter().find(|n| n.ty == Q_PROGRAM && n.link.is_none()).map(|n| n.id)
}

// @tg: implements:: [[openspec:query-codec#Variable name hints]]
/// The `q:hints` Links to assert for the clauses `clauses` (in program order)
/// with the hints `parse` returned: one fresh-id Link per clause, homed in
/// `home`, only when the hint is not empty and the clause has no live
/// `q:hints` Link in `view` and got none earlier in this list.
pub fn store_hints(
    view: &impl ReadView,
    home: Id,
    clauses: &[Id],
    hints: &[String],
    ids: &mut dyn IdGen,
) -> Result<Vec<NewElement>, StoreError> {
    let mut done: HashSet<Id> = HashSet::new();
    let mut out = Vec::new();
    for (c, h) in clauses.iter().zip(hints) {
        if h.is_empty() || done.contains(c) {
            continue;
        }
        done.insert(*c);
        let pat = ScanPattern {
            subject: Some(*c),
            ty: Some(TyFilter::Exact(q::HINTS)),
            ..Default::default()
        };
        if !scan(view, pat)?.is_empty() {
            continue;
        }
        out.push(NewElement {
            id: ids.next_id(),
            home,
            ty: q::HINTS,
            link: Some((*c, ElTerm::Val(Value::Str(h.as_str().into())))),
            valid: None,
        });
    }
    Ok(out)
}
