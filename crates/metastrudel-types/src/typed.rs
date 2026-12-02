//! Derived typing (`lean/Metastrudel/Typing.lean`, add-typing design D1 and
//! D3): External predicates and Obligations, Primitives and `refines`, the
//! refinement predicates, Bindings as typing edges, `typed` (the decision of
//! `Typed`, `typedB` in Lean) and the type order `≤`.
//!
//! `typed` takes an explicit External judgment and a carrier, as `typedB`
//! does: the FastChecker passes [`holds_all`] and defers the External
//! predicates it met ([`crate::fast::deferred`]); `of` passes [`holds_none`]
//! (ADR 0071).

use crate::sig::{binding_of, bindings, conformances, find, reach_from, sub_of_edges, Ps};
use metastrudel_core::pattern;
use metastrudel_core::prelude as p;
use metastrudel_core::{Element, Id, Term, Value};
use std::collections::HashSet;
use std::sync::Arc;

/* ---------- External predicates (design D1, D8) ---------- */

/// The mode of an External predicate, with its budget (ADR 0064).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ExtMode {
    Commit(u128),
    Offline(u128),
}

/// One need for a subject to meet an External predicate (M6 judges it).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Obligation {
    pub pred: Id,
    pub mode: ExtMode,
    pub ctx: Id,
    pub carrier: Id,
    pub subject: Term,
    pub refined: Id,
}

/// How External predicates are judged (`ExtJudge` in Lean).
pub type ExtJudge<'a> = &'a dyn Fn(&Obligation) -> bool;

/// Every External predicate holds (the FastChecker's judgment in M1).
pub fn holds_all(_: &Obligation) -> bool {
    true
}

/// No External predicate holds (`of`'s judgment, ADR 0071).
pub fn holds_none(_: &Obligation) -> bool {
    false
}

/* ---------- Primitives and `refines` ---------- */

pub const BOOL: Id = Id(21);
pub const INT: Id = Id(22);
pub const DEC: Id = Id(23);
pub const STR: Id = Id(24);
pub const BYTES: Id = Id(25);
pub const TIME: Id = Id(26);
pub const DURATION: Id = Id(27);
pub const IRI: Id = Id(28);

/// `primIds`.
pub const PRIM_IDS: [Id; 8] = [BOOL, INT, DEC, STR, BYTES, TIME, DURATION, IRI];

/// `predicateLinkTypes`: the refinement predicate Link types, ids 29–33.
pub const PREDICATE_LINK_TYPES: [Id; 5] =
    [p::MIN_VALUE, p::MAX_VALUE, p::ONE_OF, p::LENGTH, p::PATTERN];

/// `extLinkType`: the id reserved for M6's `external` (ADR 0064).
pub const EXT_LINK_TYPE: Id = Id(34);

/// `isPrimitive`.
pub fn is_primitive(x: Id) -> bool {
    PRIM_IDS.contains(&x)
}

/// `primType`: the Primitive of a Value.
pub fn prim_type(v: &Value) -> Id {
    match v {
        Value::Bool(_) => BOOL,
        Value::Int(_) => INT,
        Value::Dec(_) => DEC,
        Value::Str(_) => STR,
        Value::Bytes(_) => BYTES,
        Value::Time(_) => TIME,
        Value::Duration(_) => DURATION,
        Value::Iri(_) => IRI,
    }
}

/// `refinesEdges`: present `refines` Links, as (refining, refined) pairs.
pub fn refines_edges(s: &Ps) -> Arc<Vec<(Id, Id)>> {
    s.memo_refines_edges(|| {
        s.elems()
            .iter()
            .filter(|e| e.ty == p::REFINES)
            .filter_map(|e| match &e.link {
                Some((a, Term::Ref(b))) => Some((*a, *b)),
                _ => None,
            })
            .collect()
    })
}

/// `bases`: the objects of the present `refines` Links from `r`.
pub fn bases(s: &Ps, r: Id) -> Vec<Id> {
    refines_edges(s)
        .iter()
        .filter(|p| p.0 == r)
        .map(|p| p.1)
        .collect()
}

/// `reachRefines`: `r` and every type it reaches through present `refines` Links.
pub fn reach_refines(s: &Ps, r: Id) -> Arc<Vec<Id>> {
    s.memo_reach_refines(r, || reach_from(&refines_edges(s), &[r]))
}

/// `baseOf`: the base primitive of `r`.
pub fn base_of(s: &Ps, r: Id) -> Option<Id> {
    s.memo_base_of(r, || {
        if bases(s, r).is_empty() {
            return None;
        }
        let tops: Vec<Id> = reach_refines(s, r)
            .iter()
            .copied()
            .filter(|x| bases(s, *x).is_empty())
            .collect();
        let (&first, rest) = tops.split_first()?;
        if rest.iter().all(|x| *x == first) && is_primitive(first) {
            Some(first)
        } else {
            None
        }
    })
}

/* ---------- refinement predicates (design D3) ---------- */

/// A refinement predicate on a type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Pred {
    MinValue(Value),
    MaxValue(Value),
    OneOf(Value),
    Length(Value),
    Pattern(Value),
    External(Id, ExtMode),
}

fn parse_nat(b: &str) -> Option<u128> {
    if b.is_empty() || !b.bytes().all(|c| c.is_ascii_digit()) {
        None
    } else {
        b.parse().ok().or(Some(u128::MAX))
    }
}

/// `parseMode`: `commit N` or `offline N`.
pub fn parse_mode(v: &Value) -> Option<ExtMode> {
    let Value::Str(b) = v else { return None };
    if let Some(n) = b.strip_prefix("commit ") {
        parse_nat(n).map(ExtMode::Commit)
    } else if let Some(n) = b.strip_prefix("offline ") {
        parse_nat(n).map(ExtMode::Offline)
    } else {
        None
    }
}

/// `modeOf`: the first present Link on `x` whose object parses as a mode, else `commit 0`.
pub fn mode_of(s: &Ps, x: Id) -> ExtMode {
    s.elems()
        .iter()
        .find_map(|e| {
            if e.subject() == Some(x) {
                match e.object() {
                    Some(Term::Val(v)) => parse_mode(v),
                    _ => None,
                }
            } else {
                None
            }
        })
        .unwrap_or(ExtMode::Commit(0))
}

/// `predOf`: the predicate a present Link states on `r`.
pub fn pred_of(s: &Ps, r: Id, e: &Element) -> Option<Pred> {
    match &e.link {
        Some((x, Term::Val(w))) => {
            if *x != r {
                None
            } else if e.ty == p::MIN_VALUE {
                Some(Pred::MinValue(w.clone()))
            } else if e.ty == p::MAX_VALUE {
                Some(Pred::MaxValue(w.clone()))
            } else if e.ty == p::ONE_OF {
                Some(Pred::OneOf(w.clone()))
            } else if e.ty == p::LENGTH {
                Some(Pred::Length(w.clone()))
            } else if e.ty == p::PATTERN {
                Some(Pred::Pattern(w.clone()))
            } else {
                None
            }
        }
        Some((x, Term::Ref(q))) => {
            if *x == r && e.ty == EXT_LINK_TYPE {
                Some(Pred::External(*q, mode_of(s, e.id)))
            } else {
                None
            }
        }
        None => None,
    }
}

/// `preds`: the predicates on `r`.
pub fn preds(s: &Ps, r: Id) -> Vec<Pred> {
    s.elems().iter().filter_map(|e| pred_of(s, r, e)).collect()
}

/// `oneOfs`: the `one_of` objects on `r`.
pub fn one_ofs(s: &Ps, r: Id) -> Vec<Value> {
    preds(s, r)
        .into_iter()
        .filter_map(|p| {
            if let Pred::OneOf(m) = p {
                Some(m)
            } else {
                None
            }
        })
        .collect()
}

/// `lenOf`: scalar values for Str and Iri, bytes for Bytes.
pub fn len_of(v: &Value) -> Option<u128> {
    match v {
        Value::Str(b) | Value::Iri(b) => Some(b.chars().count() as u128),
        Value::Bytes(b) => Some(b.len() as u128),
        _ => None,
    }
}

/// `textOf`.
pub fn text_of(v: &Value) -> Option<&str> {
    match v {
        Value::Str(b) | Value::Iri(b) => Some(b.as_str()),
        _ => None,
    }
}

/// `inCard`: `n ∈ [lo, hi]`, `hi = None` being ∞.
pub fn in_card(n: u128, lo: u128, hi: Option<u128>) -> bool {
    lo <= n && hi.is_none_or(|h| n <= h)
}

/// `predOk`: one predicate, judged on `v` for the refined type `r`, in `m` with carrier `k`.
pub fn pred_ok(ext: ExtJudge, m: Id, k: Id, r: Id, v: &Value, pr: &Pred) -> bool {
    match pr {
        Pred::MinValue(mv) => mv.prim() == v.prim() && mv.cmp_spec(v).is_le(),
        Pred::MaxValue(mv) => mv.prim() == v.prim() && v.cmp_spec(mv).is_le(),
        Pred::OneOf(_) => true,
        Pred::Length(spec) => match (crate::sig::parse_card(spec), len_of(v)) {
            (Some((lo, hi)), Some(n)) => in_card(n, lo, hi),
            _ => false,
        },
        Pred::Pattern(spec) => match text_of(spec) {
            Some(pt) => match (pattern::parse(pt), text_of(v)) {
                (Some(re), Some(s)) => pattern::match_b(&re, s),
                _ => false,
            },
            None => false,
        },
        Pred::External(q, mode) => ext(&Obligation {
            pred: *q,
            mode: *mode,
            ctx: m,
            carrier: k,
            subject: Term::Val(v.clone()),
            refined: r,
        }),
    }
}

// @tg: implements:: [[openspec:typing#Value refinement semantics]]
// @tg: implements:: [[openspec:typing#Refinement predicates]]
/// `predsB`: `v` meets the predicates of `r` (design D3).
pub fn preds_b(ext: ExtJudge, s: &Ps, m: Id, k: Id, r: Id, v: &Value) -> bool {
    let ps = preds(s, r);
    let ones: Vec<&Value> = ps
        .iter()
        .filter_map(|p| {
            if let Pred::OneOf(x) = p {
                Some(x)
            } else {
                None
            }
        })
        .collect();
    ps.iter().all(|pr| pred_ok(ext, m, k, r, v, pr)) && (ones.is_empty() || ones.contains(&v))
}

/* ---------- Bindings as typing edges ---------- */

/// `bindEdges`: the Bindings of `m` as edges (bound type, Parameter).
pub fn bind_edges(s: &Ps, m: Id) -> Vec<(Id, Id)> {
    conformances(s, m)
        .iter()
        .flat_map(|cs| {
            bindings(s, cs.0)
                .into_iter()
                .filter_map(|l| binding_of(s, cs.0, l.ty).map(|a| (a, l.ty)))
                .collect::<Vec<_>>()
        })
        .collect()
}

/// `typeEdges`: `sub_of` Links and the Bindings of `m`.
pub fn type_edges(s: &Ps, m: Id) -> Arc<Vec<(Id, Id)>> {
    s.memo_type_edges(m, || {
        let mut v = sub_of_edges(s).as_ref().clone();
        v.extend(bind_edges(s, m));
        v
    })
}

/* ---------- derived typing (design D1) ---------- */

/// `typeReach`: every type reached from `x` by `sub_of` and the Bindings of `m`.
pub fn type_reach(s: &Ps, m: Id, x: Id) -> Arc<HashSet<Id>> {
    s.memo_type_reach(m, x, || {
        reach_from(&type_edges(s, m), &[x]).into_iter().collect()
    })
}

/// `typesFrom`.
pub fn types_from(s: &Ps, m: Id, l: &[Id]) -> Vec<Id> {
    let mut out = Vec::new();
    for x in l {
        out.extend(reach_from(&type_edges(s, m), &[*x]));
    }
    out
}

/// `refCands`: the subjects of present `refines` Links.
pub fn ref_cands(s: &Ps) -> Vec<Id> {
    refines_edges(s).iter().map(|p| p.0).collect()
}

// @tg: implements:: [[openspec:typing#Refined values meet their predicates]]
/// `refinedStep`: a Value has the refined type `r` only when it has every
/// base of `r` and meets the predicates of `r`.
pub fn refined_step(
    ext: ExtJudge,
    s: &Ps,
    m: Id,
    k: Id,
    v: &Value,
    t: &HashSet<Id>,
    r: Id,
) -> bool {
    let bs = bases(s, r);
    !bs.is_empty() && bs.iter().all(|b| t.contains(b)) && preds_b(ext, s, m, k, r, v)
}

/// `valStep`: one round of the type set of a Value.
pub fn val_step(ext: ExtJudge, s: &Ps, m: Id, k: Id, v: &Value, t: &HashSet<Id>) -> Vec<Id> {
    let mut l = vec![prim_type(v)];
    l.extend(
        ref_cands(s)
            .into_iter()
            .filter(|r| refined_step(ext, s, m, k, v, t, *r)),
    );
    types_from(s, m, &l)
}

/// `valTypes`: the type set of a Value (the fixpoint of `valStep`, fuel `|refCands| + 2`).
pub fn val_types(ext: ExtJudge, s: &Ps, m: Id, k: Id, v: &Value) -> HashSet<Id> {
    let fuel = ref_cands(s).len() + 2;
    let mut t: HashSet<Id> = HashSet::new();
    for _ in 0..fuel {
        let next: HashSet<Id> = val_step(ext, s, m, k, v, &t).into_iter().collect();
        if next == t {
            break;
        }
        t = next;
    }
    t
}

// @tg: implements:: [[openspec:typing#Derived typing]]
// @tg: implements:: [[openspec:typing#Refined types classify values]]
/// `typedB`: the decision of `M ⊢ t : T` (`Typed ext S M k t T`), judging
/// External predicates with `ext` and naming `k` as their carrier.
pub fn typed(ext: ExtJudge, s: &Ps, m: Id, k: Id, t: &Term, ty: Id) -> bool {
    match t {
        Term::Ref(x) => match find(s, *x) {
            Some(e) => type_reach(s, m, e.ty).contains(&ty),
            None => false,
        },
        Term::Val(v) => val_types(ext, s, m, k, v).contains(&ty),
    }
}

/* ---------- the type order ---------- */

/// `ordEdges`: `sub_of` and `refines` Links.
pub fn ord_edges(s: &Ps) -> Vec<(Id, Id)> {
    let mut v = sub_of_edges(s).as_ref().clone();
    v.extend(refines_edges(s).iter().copied());
    v
}

/// The `≤` reach set of `a`: `a` and every type above it.
pub fn le_set(s: &Ps, a: Id) -> Arc<HashSet<Id>> {
    s.memo_order(a, || reach_from(&ord_edges(s), &[a]).into_iter().collect())
}

/// `leB`: `a ≤ b`.
pub fn le_b(s: &Ps, a: Id, b: Id) -> bool {
    le_set(s, a).contains(&b)
}
