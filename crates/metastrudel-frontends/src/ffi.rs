//! FFI marshalling to and from `metastrudel_frontend_{names,compile,render,assemble}`
//! (design D2 of `add-query-frontends`).

use crate::types::{
    CompileError, Compiled, Construct, Dir, ErrorKind, FrontendError, Lang, Modifiers, Pos,
    ResultRow, ResultShape, Span,
};
use metastrudel_codec::wire::{self, Payload};
use metastrudel_core::prelude;
use metastrudel_core::query::{Clause, CodecFailure, NameEntry, Term as QTerm};
use metastrudel_core::store::{ReadView, StoreError};
use metastrudel_core::types::{Id, ScanPattern, Shape as ElShape, Term as ElTerm, TyFilter};
use metastrudel_lean_sys::{self as sys, CallError, EntryPoint, Lane, Pool};
use std::collections::HashSet;

const NUL: char = '\0';

fn call_frontend(
    pool: &'static Pool,
    f: EntryPoint,
    req: Vec<Payload>,
) -> Result<Vec<Payload>, CompileError> {
    let r = pool.run(Lane::Reserved, move || {
        let bytes = wire::encode(&req);
        // SAFETY: `f` is a front-end entry point of `metastrudel-lean-sys`.
        let (status, body) = unsafe { sys::call_raw(f, &bytes) };
        (status, wire::decode(&body))
    });
    let (status, body) = r.map_err(map_call_err)?;
    match (CallError::from_status(status, Vec::new()), body) {
        (Ok(_), Ok(ps)) => Ok(ps),
        (Err(CallError::Frontend(_)), Ok(ps)) => match decode_error(&ps) {
            Some(e) => Err(CompileError::Frontend(e)),
            None => Err(CompileError::Codec(CodecFailure::Internal)),
        },
        (Err(e), _) => Err(map_call_err(e)),
        (Ok(_), Err(_)) => Err(CompileError::Codec(CodecFailure::Internal)),
    }
}

fn map_call_err(e: CallError) -> CompileError {
    CompileError::Codec(match e {
        CallError::Malformed => CodecFailure::MalformedRequest,
        CallError::NotReady => CodecFailure::NotReady,
        CallError::Codec(_) | CallError::Frontend(_) | CallError::Internal => {
            CodecFailure::Internal
        }
    })
}

fn decode_error(ps: &[Payload]) -> Option<FrontendError> {
    let [Payload::Ids(ns), Payload::Text(t)] = ps else { return None };
    if ns.len() != 11 {
        return None;
    }
    let parts: Vec<&str> = t.split(NUL).collect();
    if parts.len() != 3 {
        return None;
    }
    let lang = Lang::from_tag(ns[0].0)?;
    let kind = ErrorKind::from_index(ns[1].0 as usize)?;
    let span = Span {
        start: Pos { line: ns[2].0 as u32, col: ns[3].0 as u32 },
        stop: Pos { line: ns[4].0 as u32, col: ns[5].0 as u32 },
    };
    let construct = if ns[6].0 == 1 {
        Some(Construct::from_index(ns[7].0 as usize)?)
    } else {
        None
    };
    let limit = if ns[8].0 == 1 {
        Some((parts[2].to_string(), ns[9].0 as usize))
    } else {
        None
    };
    let subject = if ns[10].0 == 1 { Some(parts[1].to_string()) } else { None };
    Some(FrontendError {
        lang,
        kind,
        construct,
        limit,
        subject,
        span,
        message: parts[0].to_string(),
    })
}

fn encode_compiled(c: &Compiled) -> Vec<Payload> {
    let mut lay: Vec<Id> = Vec::new();
    lay.push(Id(c.shape.lang.tag() as u128));
    lay.push(Id(c.shape.columns.len() as u128));
    for (_, v) in &c.shape.columns {
        lay.push(Id(*v as u128));
    }
    lay.push(Id(c.modifiers.offset as u128));
    lay.push(Id(if c.modifiers.limit.is_some() { 1 } else { 0 }));
    lay.push(Id(c.modifiers.limit.unwrap_or(0) as u128));
    lay.push(Id(c.modifiers.order.len() as u128));
    for (col, dir) in &c.modifiers.order {
        lay.push(Id(*col as u128));
        lay.push(Id(match dir {
            Dir::Asc => 0,
            Dir::Desc => 1,
        }));
    }
    let cols = c
        .shape
        .columns
        .iter()
        .map(|(n, _)| n.as_str())
        .collect::<Vec<_>>()
        .join("\0");
    vec![
        Payload::Program(c.program.clone()),
        Payload::Locals(c.locals.clone()),
        Payload::Id(c.entry),
        Payload::Ids(lay),
        Payload::Text(cols),
    ]
}

fn decode_compiled(ps: Vec<Payload>) -> Option<Compiled> {
    let [Payload::Program(program), Payload::Locals(locals), Payload::Id(entry), Payload::Ids(lay), Payload::Text(cols)] =
        <[Payload; 5]>::try_from(ps).ok()?
    else {
        return None;
    };
    if lay.len() < 2 {
        return None;
    }
    let lang = Lang::from_tag(lay[0].0)?;
    let n = lay[1].0 as usize;
    let names: Vec<String> = if n == 0 {
        Vec::new()
    } else {
        cols.split(NUL).map(str::to_string).collect()
    };
    if names.len() != n || lay.len() < 2 + n + 4 {
        return None;
    }
    let vars: Vec<usize> = lay[2..2 + n].iter().map(|id| id.0 as usize).collect();
    let r = &lay[2 + n..];
    let offset = r[0].0 as usize;
    let limit = if r[1].0 == 1 { Some(r[2].0 as usize) } else { None };
    let m = r[3].0 as usize;
    if r.len() != 4 + 2 * m {
        return None;
    }
    let mut order = Vec::with_capacity(m);
    for i in 0..m {
        let col = r[4 + 2 * i].0 as usize;
        let dir = if r[4 + 2 * i + 1].0 == 0 { Dir::Asc } else { Dir::Desc };
        order.push((col, dir));
    }
    Some(Compiled {
        program,
        entry,
        locals,
        shape: ResultShape { columns: names.into_iter().zip(vars).collect(), lang },
        modifiers: Modifiers { order, offset, limit },
    })
}

/// Collect the surface names a query mentions, or fail on phase 1–2 faults.
pub fn names(pool: &'static Pool, lang: Lang, src: &str) -> Result<Vec<String>, CompileError> {
    let req = vec![Payload::Ids(vec![Id(lang.tag() as u128)]), Payload::Text(src.into())];
    let ps = call_frontend(pool, sys::metastrudel_frontend_names, req)?;
    match <[Payload; 1]>::try_from(ps) {
        Ok([Payload::Text(t)]) => {
            if t.is_empty() {
                Ok(Vec::new())
            } else {
                Ok(t.split(NUL).map(str::to_string).collect())
            }
        }
        _ => Err(CompileError::Codec(CodecFailure::Internal)),
    }
}

/// The canonical text of `src`: parsed, then printed back (design D9).
// @tg: implements:: [[openspec:frontends#Printing back]]
pub fn print(pool: &'static Pool, lang: Lang, src: &str) -> Result<String, CompileError> {
    let req = vec![Payload::Ids(vec![Id(lang.tag() as u128)]), Payload::Text(src.into())];
    let ps = call_frontend(pool, sys::metastrudel_frontend_print, req)?;
    match <[Payload; 1]>::try_from(ps) {
        Ok([Payload::Text(t)]) => Ok(t),
        _ => Err(CompileError::Codec(CodecFailure::Internal)),
    }
}

/// Compile `src` in `lang` with the given home, name table and value-class ids.
pub fn compile(
    pool: &'static Pool,
    lang: Lang,
    home: Id,
    name_table: &[NameEntry],
    value_classes: &[Id],
    src: &str,
) -> Result<Compiled, CompileError> {
    let req = vec![
        Payload::Ids(vec![Id(lang.tag() as u128)]),
        Payload::Id(home),
        Payload::NameTable(name_table.to_vec()),
        Payload::Ids(value_classes.to_vec()),
        Payload::Text(src.into()),
    ];
    let ps = call_frontend(pool, sys::metastrudel_frontend_compile, req)?;
    decode_compiled(ps).ok_or(CompileError::Codec(CodecFailure::Internal))
}

/// Render `compiled` back to `lang` using `name_table`. The ids of the definitions depend on
/// `home`, and Lean returns a text only if it compiles to the same ids.
pub fn render(
    pool: &'static Pool,
    lang: Lang,
    home: Id,
    name_table: &[NameEntry],
    compiled: &Compiled,
) -> Result<String, CompileError> {
    let mut req = vec![
        Payload::Ids(vec![Id(lang.tag() as u128), home]),
        Payload::NameTable(name_table.to_vec()),
    ];
    req.extend(encode_compiled(compiled));
    let ps = call_frontend(pool, sys::metastrudel_frontend_render, req)?;
    match <[Payload; 1]>::try_from(ps) {
        Ok([Payload::Text(t)]) => Ok(t),
        _ => Err(CompileError::Codec(CodecFailure::Internal)),
    }
}

/// Assemble one Answer into a `ResultRow` through Lean's `Bridge.assemble`
/// (the specification oracle for task 7.8's streaming-assembly differential test).
pub fn assemble_lean(
    pool: &'static Pool,
    shape: &ResultShape,
    answer: &[ElTerm],
) -> Result<ResultRow, CompileError> {
    let args: Vec<QTerm> = answer
        .iter()
        .map(|t| match t {
            ElTerm::Ref(id) => QTerm::Const(*id),
            ElTerm::Val(v) => QTerm::Val(v.clone()),
        })
        .collect();
    let req = vec![
        Payload::Ids(vec![Id(shape.lang.tag() as u128), Id(shape.columns.len() as u128)]),
        Payload::Clauses(vec![Clause { pred: Id(0), args, body: Vec::new() }]),
    ];
    let ps = call_frontend(pool, sys::metastrudel_frontend_assemble, req)?;
    let [Payload::Clauses(cs)] = <[Payload; 1]>::try_from(ps)
        .map_err(|_| CompileError::Codec(CodecFailure::Internal))?
    else {
        return Err(CompileError::Codec(CodecFailure::Internal));
    };
    let [cl] = cs.as_slice() else {
        return Err(CompileError::Codec(CodecFailure::Internal));
    };
    if !cl.body.is_empty() {
        return Err(CompileError::Codec(CodecFailure::Internal));
    }
    let mut row = Vec::with_capacity(cl.args.len());
    for t in &cl.args {
        match t {
            QTerm::Const(id) => row.push(Some(ElTerm::Ref(*id))),
            QTerm::Val(v) => row.push(Some(ElTerm::Val(v.clone()))),
            QTerm::Var(0) => row.push(None),
            _ => return Err(CompileError::Codec(CodecFailure::Internal)),
        }
    }
    Ok(row)
}

/// Every refined value type in `view` (types with a `refines` or `sub_of` path
/// to one of the 8 Primitives, prelude ids 21..=28).
pub fn value_classes(view: &impl ReadView) -> Result<Vec<Id>, StoreError> {
    let mut queue: Vec<Id> = (21u128..=28).map(Id).collect();
    let mut seen: HashSet<Id> = queue.iter().copied().collect();
    let mut out: Vec<Id> = Vec::new();
    let mut i = 0;
    while i < queue.len() {
        let target = queue[i];
        i += 1;
        for rel in [prelude::REFINES, prelude::SUB_OF] {
            let pat = ScanPattern {
                shape: Some(ElShape::Link),
                ty: Some(TyFilter::Exact(rel)),
                object: Some(ElTerm::Ref(target)),
                ..Default::default()
            };
            for l in view.scan_all(&pat)? {
                if let Some((sub, _)) = l.link {
                    if seen.insert(sub) {
                        out.push(sub);
                        queue.push(sub);
                    }
                }
            }
        }
    }
    out.sort();
    Ok(out)
}
