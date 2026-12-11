//! The host side of a solve: the callback the Lean worker calls for `metastrudel.scan`, `get`,
//! `member` and `call` (design D7), and the context it reads.
//!
//! The protocol is the one of `Elpi/Builtins.lean` (`externBackend`): a request of a kind byte
//! and bytes, an answer of `[status][body]` in a malloc'd buffer (status 0 a body, 1 a store
//! fault, 2 an error with its message). Whatever goes wrong is recorded in the context, so the
//! solve can tell a store fault, a nested exhaustion or cancellation, a panic and an error
//! apart: none of them is zero rows.

use metastrudel_codec::wire::{self, Payload};
use metastrudel_core::codec::Reader;
use metastrudel_core::query::{Clause, Term as QTerm};
use metastrudel_core::reason::{BudgetMeter, CallFailure, CallHandler, CancelToken, ReasonError};
use metastrudel_core::{Id, ReadView, ScanPattern, Scope, Shape, StoreError, Term, TyFilter};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::Mutex;
use std::time::Instant;

extern "C" {
    fn malloc(size: usize) -> *mut std::ffi::c_void;
}

/// What went wrong inside a callback, for the solve to report.
pub enum Inner {
    Fault(StoreError),
    Exhausted,
    Cancelled,
    Error(ReasonError),
    Panic(String),
}

/// One solve's host context. The pointers stay valid while the solve blocks on the Lean call
/// that uses them (see `ElpiReasoner::call`), which is the only time the callback runs.
pub struct HostCtx {
    view: *const (dyn ReadView + Sync),
    calls: Option<*const dyn CallHandler>,
    budget: *const BudgetMeter,
    cancel: *const CancelToken,
    inner: Mutex<Option<Inner>>,
}

// SAFETY: the pointers are to `Sync` data that outlives the solve, and the context is used
// from one Lean worker at a time (the solve blocks while a slice runs).
unsafe impl Send for HostCtx {}
unsafe impl Sync for HostCtx {}

impl HostCtx {
    pub fn new(
        view: &(dyn ReadView + Sync),
        calls: Option<&dyn CallHandler>,
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> HostCtx {
        // SAFETY: the lifetimes are erased; the context does not outlive `solve_with`, which
        // owns it and borrows all four for its whole run.
        unsafe {
            HostCtx {
                view: std::mem::transmute::<&(dyn ReadView + Sync), &'static (dyn ReadView + Sync)>(
                    view,
                ),
                calls: calls.map(|c| {
                    std::mem::transmute::<&dyn CallHandler, &'static dyn CallHandler>(c) as *const _
                }),
                budget,
                cancel,
                inner: Mutex::new(None),
            }
        }
    }

    pub fn address(&self) -> usize {
        self as *const HostCtx as usize
    }

    pub fn take_inner(&self) -> Option<Inner> {
        self.inner.lock().ok().and_then(|mut g| g.take())
    }

    fn record(&self, i: Inner) {
        if let Ok(mut g) = self.inner.lock() {
            g.get_or_insert(i);
        }
    }
}

/// The address of [`host_callback`], as the Lean side calls it.
pub fn callback_address() -> usize {
    host_callback as *const () as usize
}

/// A Term of an answer; none for what is not ground.
pub fn term_of(t: &QTerm) -> Option<Term> {
    match t {
        QTerm::Const(x) => Some(Term::Ref(*x)),
        QTerm::Val(v) => Some(Term::Val(v.clone())),
        _ => None,
    }
}

fn query_term(t: &Term) -> QTerm {
    match t {
        Term::Ref(x) => QTerm::Const(*x),
        Term::Val(v) => QTerm::Val(v.clone()),
    }
}

// @tg: implements:: [[openspec:reasoning#Host predicate payloads are bytes]]
/// The scan request of `Scan.lean`: version `0x01`, a presence bitmap, then each present field.
pub fn decode_scan(b: &[u8]) -> Result<ScanPattern, String> {
    let bad =
        |e: metastrudel_core::codec::DecodeError| format!("a malformed scan request: {}", e.0);
    let mut r = Reader::new(b);
    if r.byte().map_err(bad)? != 1 {
        return Err("a scan request of another version".into());
    }
    let bm = r.byte().map_err(bad)?;
    if bm >= 64 {
        return Err("a scan request with unknown fields".into());
    }
    let has = |k: u8| bm >> k & 1 == 1;
    let mut p = ScanPattern::default();
    if has(0) {
        p.shape = Some(match r.byte().map_err(bad)? {
            0 => Shape::Atom,
            1 => Shape::Link,
            _ => return Err("a scan request with an unknown shape".into()),
        });
    }
    if has(1) {
        p.home = Some(r.id().map_err(bad)?);
    }
    if has(2) {
        let tag = r.byte().map_err(bad)?;
        let t = r.id().map_err(bad)?;
        p.ty = Some(match tag {
            0 => TyFilter::Exact(t),
            1 => TyFilter::WithSubtypes(t),
            _ => return Err("a scan request with an unknown type filter".into()),
        });
    }
    if has(3) {
        p.subject = Some(r.id().map_err(bad)?);
    }
    if has(4) {
        p.object = Some(r.term().map_err(bad)?);
    }
    if has(5) {
        p.member_of = Some(r.id().map_err(bad)?);
    }
    if !r.rest().is_empty() {
        return Err("a scan request with trailing bytes".into());
    }
    Ok(p)
}

/// The answer of a callback: its status byte and body.
enum Answer {
    Body(Vec<u8>),
    Fault(StoreError),
    Error(String),
}

impl HostCtx {
    fn view(&self) -> &(dyn ReadView + Sync) {
        // SAFETY: see `HostCtx`.
        unsafe { &*self.view }
    }
    fn budget(&self) -> &BudgetMeter {
        // SAFETY: see `HostCtx`.
        unsafe { &*self.budget }
    }
    fn cancel(&self) -> &CancelToken {
        // SAFETY: see `HostCtx`.
        unsafe { &*self.cancel }
    }

    // @tg: implements:: [[openspec:reasoning#Cancellation]]
    /// Stop the solve at a callback: cancellation and the deadline are checked at every one.
    fn interrupted(&self) -> Option<Answer> {
        if self.cancel().is_cancelled() {
            self.record(Inner::Cancelled);
            return Some(Answer::Error("cancelled".into()));
        }
        if self.budget().expired(Instant::now()) {
            self.record(Inner::Exhausted);
            return Some(Answer::Error("the deadline passed".into()));
        }
        None
    }

    /// The versions a scan receives, each charged to the budget; a view that goes wrong ends the solve.
    fn collect(&self, p: &ScanPattern) -> Result<Vec<metastrudel_core::Element>, Answer> {
        let mut out = Vec::new();
        for item in self.view().scan(p) {
            match item {
                Ok(e) => {
                    if !self.budget().try_versions(1) {
                        self.record(Inner::Exhausted);
                        return Err(Answer::Error("the version limit was reached".into()));
                    }
                    out.push(e);
                }
                Err(e) => {
                    self.record(Inner::Fault(e.clone()));
                    return Err(Answer::Fault(e));
                }
            }
        }
        Ok(out)
    }

    fn handle(&self, kind: u8, req: &[u8]) -> Answer {
        if let Some(a) = self.interrupted() {
            return a;
        }
        match kind {
            0 => match decode_scan(req) {
                Err(m) => Answer::Error(m),
                Ok(p) => match self.collect(&p) {
                    Ok(es) => Answer::Body(wire::encode(&[Payload::Elements(es)])),
                    Err(a) => a,
                },
            },
            1 => {
                let mut r = Reader::new(req);
                let Ok(id) = r.id() else {
                    return Answer::Error("a malformed get request".into());
                };
                match self.view().get(id) {
                    Ok(e) => {
                        if e.is_some() && !self.budget().try_versions(1) {
                            self.record(Inner::Exhausted);
                            return Answer::Error("the version limit was reached".into());
                        }
                        Answer::Body(wire::encode(&[Payload::Elements(e.into_iter().collect())]))
                    }
                    Err(e) => {
                        self.record(Inner::Fault(e.clone()));
                        Answer::Fault(e)
                    }
                }
            }
            2 => {
                let mut r = Reader::new(req);
                let parsed = (|| {
                    let scope = match r.byte().ok()? {
                        0 => Scope::All,
                        1 => Scope::Ctx(r.id().ok()?),
                        _ => return None,
                    };
                    Some((scope, r.id().ok()?))
                })();
                let Some((scope, x)) = parsed else {
                    return Answer::Error("a malformed member request".into());
                };
                let found = match scope {
                    Scope::All => match self.view().get(x) {
                        Ok(e) => Ok(e.is_some()),
                        Err(e) => Err(e),
                    },
                    Scope::Ctx(m) => {
                        let p = ScanPattern {
                            member_of: Some(m),
                            ..ScanPattern::default()
                        };
                        match self.collect(&p) {
                            Ok(es) => Ok(es.iter().any(|e| e.id == x)),
                            Err(a) => return a,
                        }
                    }
                };
                match found {
                    Ok(b) => Answer::Body(vec![b as u8]),
                    Err(e) => {
                        self.record(Inner::Fault(e.clone()));
                        Answer::Fault(e)
                    }
                }
            }
            3 => self.call(req),
            _ => Answer::Error(format!("an unknown host request kind {kind}")),
        }
    }

    // @tg: implements:: [[openspec:reasoning#Nested calls draw on the enclosing budget]]
    fn call(&self, req: &[u8]) -> Answer {
        let Ok(ps) = wire::decode(req) else {
            return Answer::Error("a malformed call request".into());
        };
        let [Payload::Ids(h), Payload::Clauses(cl)] = &ps[..] else {
            return Answer::Error("a malformed call request".into());
        };
        let [pred, kind, m] = h[..] else {
            return Answer::Error("a malformed call request".into());
        };
        let scope = if kind.0 == 0 {
            Scope::All
        } else {
            Scope::Ctx(m)
        };
        let Some(Clause { args, .. }) = cl.first() else {
            return Answer::Error("a malformed call request".into());
        };
        let mut args: Vec<Option<Term>> = args.iter().map(term_of).collect();
        // the handler takes `of` as `of Scope X T`, the Call's three arguments: the scope the
        // lean-elpi program passed (a Context, or Root for All, where `of` judges in Root)
        let of = pred == metastrudel_core::query::engine::builtin::OF;
        if of {
            let sc = match scope {
                Scope::Ctx(m) => m,
                Scope::All => metastrudel_core::prelude::ROOT,
            };
            args.insert(0, Some(Term::Ref(sc)));
        }
        let Some(calls) = self.calls else {
            let e = ReasonError::Engine(
                "a predicate that runs on datalog is called and no call handler is configured"
                    .into(),
            );
            self.record(Inner::Error(e.clone()));
            return Answer::Error(e.to_string());
        };
        // SAFETY: see `HostCtx`.
        let handler = unsafe { &*calls };
        match handler.call(
            pred,
            scope,
            &args,
            self.view(),
            self.budget(),
            self.cancel(),
        ) {
            Ok(rows) => {
                // for `of`, the rows without the scope the Lean side already holds
                let skip = usize::from(of);
                let cs = rows
                    .iter()
                    .map(|ts| Clause {
                        pred: Id(0),
                        args: ts.iter().skip(skip).map(query_term).collect(),
                        body: vec![],
                    })
                    .collect();
                Answer::Body(wire::encode(&[Payload::Clauses(cs)]))
            }
            // never an empty relation: the inner failure ends the solve with its own outcome
            Err(CallFailure::Exhausted) => {
                self.record(Inner::Exhausted);
                Answer::Error("a nested call was exhausted".into())
            }
            Err(CallFailure::Cancelled) => {
                self.record(Inner::Cancelled);
                Answer::Error("a nested call was cancelled".into())
            }
            Err(CallFailure::Failed(e)) => {
                self.record(Inner::Fault(e.clone()));
                Answer::Fault(e)
            }
            Err(CallFailure::Error(e)) => {
                self.record(Inner::Error(e.clone()));
                Answer::Error(e.to_string())
            }
        }
    }
}

/// The callback Lean calls: `[status][body]` in a malloc'd buffer, status 0 a body, 1 a store
/// fault, 2 an error. A panic is caught here and recorded, never unwound into Lean.
///
/// # Safety
/// `ctx` is the address of a live [`HostCtx`] and `req`/`len` a readable buffer; `out` and
/// `out_len` are writable.
// @tg: implements:: [[openspec:reasoning#FFI boundary safety]]
pub unsafe extern "C" fn host_callback(
    ctx: usize,
    kind: u8,
    req: *const u8,
    len: usize,
    out: *mut *mut u8,
    out_len: *mut usize,
) -> i32 {
    let ctx = &*(ctx as *const HostCtx);
    let bytes = if len == 0 {
        &[][..]
    } else {
        std::slice::from_raw_parts(req, len)
    };
    let answer = match catch_unwind(AssertUnwindSafe(|| ctx.handle(kind, bytes))) {
        Ok(a) => a,
        Err(p) => {
            let m = p
                .downcast_ref::<&str>()
                .map(|s| s.to_string())
                .or_else(|| p.downcast_ref::<String>().cloned())
                .unwrap_or_else(|| "a panic".into());
            ctx.record(Inner::Panic(m.clone()));
            Answer::Error(format!("a host predicate panicked: {m}"))
        }
    };
    let (status, body): (u8, Vec<u8>) = match answer {
        Answer::Body(b) => (0, b),
        Answer::Fault(e) => (1, format!("{e:?}").into_bytes()),
        Answer::Error(m) => (2, m.into_bytes()),
    };
    let buf = malloc(body.len() + 1) as *mut u8;
    if buf.is_null() {
        return 1;
    }
    *buf = status;
    std::ptr::copy_nonoverlapping(body.as_ptr(), buf.add(1), body.len());
    *out = buf;
    *out_len = body.len() + 1;
    0
}
