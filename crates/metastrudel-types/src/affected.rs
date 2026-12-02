//! Touched Elements and affected Contexts (`lean/Metastrudel/FastCheck.lean`,
//! add-typing design D5): `touched`, the five clauses of `affected` (clause 5
//! with the downward closure `Δ↓`), and `ref_touched`.

use crate::rules::{closed_contexts, is_signature_b, named_type, own_table, signatures};
use crate::sig::{
    allowed, closure, conformances, decode_sig, find, is_membership_type, is_param, reach_from,
    sub_of_edges, table, Ps, Table,
};
use crate::typed::{
    base_of, is_primitive, ord_edges, refines_edges, EXT_LINK_TYPE, PREDICATE_LINK_TYPES,
};
use metastrudel_core::kernel::{sort_ids, Cand};
use metastrudel_core::prelude as p;
use metastrudel_core::{Element, Id, Term};
use std::collections::HashSet;

/// A candidate as the FastChecker reads it (`Cand` in Lean): the resolved
/// asserts `n`, the retract set `c` (cascade included), and the live sets
/// before (`g`, `c.G`) and after (`p`, `c.P`).
pub struct Cv<'a> {
    pub n: &'a [Element],
    pub c: &'a [Id],
    pub g: Ps<'a>,
    pub p: Ps<'a>,
}

impl<'a> Cv<'a> {
    /// The candidate of a commit, with no cache.
    pub fn of(c: &'a Cand) -> Cv<'a> {
        Cv {
            n: &c.n,
            c: &c.c,
            g: Ps::new(&c.gg),
            p: Ps::new(&c.pp),
        }
    }
}

/// `touched`: the asserts `c.N` and the live versions of the ids `c.C` retracts.
pub fn touched<'a>(c: &Cv<'a>) -> Vec<&'a Element> {
    let cset: HashSet<Id> = c.c.iter().copied().collect();
    let mut v: Vec<&'a Element> = c.n.iter().collect();
    v.extend(c.g.elems().iter().filter(|e| cset.contains(&e.id)));
    v
}

/// `memberOf`: the Contexts `x` is a Member of in `s`.
pub fn member_of(s: &Ps, x: Id) -> Vec<Id> {
    let mut v: Vec<Id> = find(s, x).map(|e| e.home).into_iter().collect();
    if s.s.has(x) {
        v.extend(
            s.links_to_elem(x)
                .into_iter()
                .filter(|l| is_membership_type(s, l.ty))
                .filter_map(|l| l.subject()),
        );
    }
    v
}

/// Clause 1: every Context a touched Element is a Member of.
pub fn clause1(t: &[&Element], s: &Ps) -> Vec<Id> {
    t.iter().flat_map(|e| member_of(s, e.id)).collect()
}

/// Clause 2: the subject of every touched Link whose type descends from Membership.
pub fn clause2(t: &[&Element], s: &Ps) -> Vec<Id> {
    t.iter()
        .filter(|e| is_membership_type(s, e.ty))
        .filter_map(|e| e.subject())
        .collect()
}

/// Clause 3: the subject of every touched `conforms_to` Link, and of the
/// `conforms_to` Link every touched Binding hangs on.
pub fn clause3(t: &[&Element], s: &Ps) -> Vec<Id> {
    t.iter()
        .filter_map(|e| {
            if e.ty == p::CONFORMS_TO {
                e.subject()
            } else if is_param(s, e.ty) {
                e.subject()
                    .and_then(|x| find(s, x))
                    .and_then(|c| c.subject())
            } else {
                None
            }
        })
        .collect()
}

/// `Sig0`: the Signatures among clauses 1–3, and the subjects of touched `extends` Links.
pub fn sig0(t: &[&Element], s: &Ps) -> Vec<Id> {
    let mut v: Vec<Id> = clause1(t, s)
        .into_iter()
        .chain(clause2(t, s))
        .chain(clause3(t, s))
        .filter(|x| is_signature_b(s, *x))
        .collect();
    v.extend(
        t.iter()
            .filter(|e| e.ty == p::EXTENDS)
            .filter_map(|e| e.subject()),
    );
    v
}

/// Clause 4: every Signature whose closure meets `Sig0`, and every Context conforming to one.
pub fn clause4(t: &[&Element], s: &Ps) -> Vec<Id> {
    let s0: HashSet<Id> = sig0(t, s).into_iter().collect();
    let sigs: Vec<Id> = signatures(s)
        .into_iter()
        .filter(|x| closure(s, *x).iter().any(|y| s0.contains(y)))
        .collect();
    let set: HashSet<Id> = sigs.iter().copied().collect();
    let mut v = sigs;
    v.extend(
        closed_contexts(s)
            .into_iter()
            .filter(|m| conformances(s, *m).iter().any(|cs| set.contains(&cs.1))),
    );
    v
}

/// `isPredLinkType`: one of the five predicate Link types, or M6's `external`.
pub fn is_pred_link_type(t: Id) -> bool {
    PREDICATE_LINK_TYPES.contains(&t) || t == EXT_LINK_TYPE
}

/// `Δ`: both endpoints of every touched `sub_of` or `refines` Link, and the
/// subject of every touched predicate Link.
pub fn delta5(t: &[&Element]) -> Vec<Id> {
    t.iter()
        .flat_map(|e| {
            if e.ty == p::SUB_OF || e.ty == p::REFINES {
                match &e.link {
                    Some((a, Term::Ref(b))) => vec![*a, *b],
                    Some((a, _)) => vec![*a],
                    None => vec![],
                }
            } else if is_pred_link_type(e.ty) {
                e.subject().into_iter().collect()
            } else {
                vec![]
            }
        })
        .collect()
}

/// `downEdges`: present `refines` Links, and present `sub_of` Links whose object is a refined type.
pub fn down_edges(s: &Ps) -> Vec<(Id, Id)> {
    let mut v = refines_edges(s).as_ref().clone();
    v.extend(
        sub_of_edges(s)
            .iter()
            .copied()
            .filter(|p| base_of(s, p.1).is_some()),
    );
    v
}

/// `Δ↓`: every type that reaches a member of `Δ` along `downEdges`.
pub fn delta_down(t: &[&Element], s: &Ps) -> Vec<Id> {
    let es: Vec<(Id, Id)> = down_edges(s).into_iter().map(|p| (p.1, p.0)).collect();
    reach_from(&es, &delta5(t))
}

/// `U`: every type at or above a member of `Δ↓`.
pub fn up_set(t: &[&Element], s: &Ps) -> Vec<Id> {
    reach_from(&ord_edges(s), &delta_down(t, s))
}

/// `tableNames`: the link types and types a rule table names.
pub fn table_names(t: &Table) -> Vec<Id> {
    let mut v: Vec<Id> = t
        .rules
        .iter()
        .flat_map(|r| std::iter::once(r.lt).chain(named_type(r)))
        .collect();
    v.extend(t.member_cards.iter().map(|m| m.ty));
    v
}

/// `contextNames`: what a closed Context's judgment reads types of.
pub fn context_names(s: &Ps, m: Id) -> Vec<Id> {
    let mut v = table_names(&table(s, m));
    for cs in conformances(s, m).iter() {
        v.extend(allowed(s, m, cs.0));
    }
    v
}

/// `sigNames`: what a Signature's judgment reads types of.
pub fn sig_names(st: &Ps, s: Id) -> Vec<Id> {
    let mut v = table_names(&own_table(st, s));
    for x in closure(st, s).iter() {
        v.extend(decode_sig(st, *x).types.iter().copied());
    }
    v
}

/// Clause 5: every closed Context and Signature whose names meet `U`.
pub fn clause5(t: &[&Element], s: &Ps) -> Vec<Id> {
    let u: HashSet<Id> = up_set(t, s).into_iter().collect();
    if u.is_empty() {
        return Vec::new();
    }
    let mut v: Vec<Id> = closed_contexts(s)
        .into_iter()
        .filter(|m| context_names(s, *m).iter().any(|x| u.contains(x)))
        .collect();
    v.extend(
        signatures(s)
            .into_iter()
            .filter(|x| sig_names(s, *x).iter().any(|y| u.contains(y))),
    );
    v
}

/// Clauses 1–4, read in one present set.
pub fn affected_in_14(t: &[&Element], s: &Ps) -> Vec<Id> {
    let mut v = clause1(t, s);
    v.extend(clause2(t, s));
    v.extend(clause3(t, s));
    v.extend(clause4(t, s));
    v
}

/// `affectedIn`: the five clauses, read in one present set.
pub fn affected_in(t: &[&Element], s: &Ps) -> Vec<Id> {
    let mut v = affected_in_14(t, s);
    v.extend(clause5(t, s));
    v
}

// @tg: implements:: [[openspec:typing#Affected contexts]]
// @tg: implements:: [[decisions#Affected contexts]]
/// `affected`: the Contexts and Signatures whose judgment the candidate can
/// change, read before and after, sorted and without duplicates (design D5).
pub fn affected(c: &Cv) -> Vec<Id> {
    let t = touched(c);
    let mut v = affected_in(&t, &c.g);
    v.extend(affected_in(&t, &c.p));
    sort_ids(v)
}

/// `refLinkType`: `refines`, `sub_of` or a predicate Link type.
pub fn ref_link_type(t: Id) -> bool {
    t == p::REFINES || t == p::SUB_OF || is_pred_link_type(t)
}

/// `refTouched`: the candidate touches what `refinement` or `refined-instance` reads.
pub fn ref_touched(c: &Cv) -> bool {
    touched(c).iter().any(|e| {
        ref_link_type(e.ty)
            || is_primitive(e.ty)
            || base_of(&c.g, e.ty).is_some()
            || base_of(&c.p, e.ty).is_some()
    })
}

/// The candidate touches a `sub_of` or `refines` Link, so the type order may change.
pub(crate) fn order_touched(c: &Cv) -> bool {
    touched(c)
        .iter()
        .any(|e| e.ty == p::SUB_OF || e.ty == p::REFINES)
}
