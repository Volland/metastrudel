//! The typing rules (`lean/Metastrudel/Typing.lean`, add-typing design D4,
//! `tg.md/typing-rules.md`): one module per typing rule id with its violation
//! function, named as in Lean (`domain::violations`, `card::violations_t`, …),
//! and the judgments of a closed Context, a Signature and the refinements.

use crate::sig::{
    allowed, binding_of, bindings, closure, conformances, decode_sig, dedup_ids, descends, find,
    is_link_type, is_param, member_fast, params, sub_of_edges, table, type_is, MemberCard, Ps,
    RuleBody, SigRule, Table,
};
use crate::typed::{
    base_of, bases, holds_all, in_card, is_primitive, le_b, prim_type, reach_refines, term_of,
    typed, ExtJudge, Obligation, BYTES, EXT_LINK_TYPE, IRI, PREDICATE_LINK_TYPES, STR,
};
use crate::typed::{
    elem_types, element_obligations, preds, refined_atom_b, type_reach, val_types, Pred,
};
use metastrudel_core::kernel::{sort_violations, tv, Violation};
use metastrudel_core::prelude::{self as p, is_prelude_id};
use metastrudel_core::{Element, Id, Term, TypingRuleId as R};
use std::sync::Arc;

/// `violIf`: `f x` for every `x` of `l` with `b x`.
pub fn viol_if<T>(
    l: impl IntoIterator<Item = T>,
    b: impl Fn(&T) -> bool,
    f: impl Fn(&T) -> Violation,
) -> Vec<Violation> {
    l.into_iter().filter(|x| b(x)).map(|x| f(&x)).collect()
}

/* ---------- rule views ---------- */

pub fn domain_of(r: &SigRule) -> Option<Id> {
    match r.body {
        RuleBody::Domain(d) => Some(d),
        _ => None,
    }
}
pub fn range_of(r: &SigRule) -> Option<Id> {
    match r.body {
        RuleBody::Range(d) => Some(d),
        _ => None,
    }
}
pub fn card_of(r: &SigRule) -> Option<(u128, Option<u128>)> {
    match r.body {
        RuleBody::Card(lo, hi) => Some((lo, hi)),
        _ => None,
    }
}

/// `memberLinks`: the Member Links of `m`.
pub fn member_links<'a>(s: &Ps<'a>, m: Id) -> Vec<&'a Element> {
    let es = s.elems();
    let idx = s.memo_member_links(m, || {
        es.iter()
            .enumerate()
            .filter(|(_, l)| l.is_link() && member_fast(s, m, l.id))
            .map(|(i, _)| i)
            .collect()
    });
    idx.iter().map(|&i| &es[i]).collect()
}

/// `members`: the Members of `m`, without duplicates.
pub fn members(s: &Ps, m: Id) -> Arc<Vec<Id>> {
    s.memo_members(m, || {
        dedup_ids(
            s.elems()
                .iter()
                .filter(|e| member_fast(s, m, e.id))
                .map(|e| e.id),
        )
    })
}

/// `appOf`: the rules of `t` of one kind applicable to the link type `l`, as (rule Link, type).
pub fn app_of(g: fn(&SigRule) -> Option<Id>, s: &Ps, t: &Table, l: Id) -> Vec<(Id, Id)> {
    t.rules
        .iter()
        .filter_map(|r| g(r).and_then(|d| descends(s, l, r.lt).then_some((r.link, d))))
        .collect()
}

/// `linkTypes`: every live link type.
pub fn link_types(s: &Ps) -> Vec<Id> {
    dedup_ids(
        s.elems()
            .iter()
            .filter(|e| is_link_type(s, e.id))
            .map(|e| e.id),
    )
}

/* ---------- `domain` and `range` ---------- */

pub fn domain_fails(ext: ExtJudge, s: &Ps, m: Id, l: &Element, r: &SigRule) -> bool {
    match (&l.link, domain_of(r)) {
        (Some((sj, _)), Some(d)) => {
            descends(s, l.ty, r.lt) && !typed(ext, s, m, l.id, &Term::Ref(*sj), d)
        }
        _ => false,
    }
}

pub fn range_fails(ext: ExtJudge, s: &Ps, m: Id, l: &Element, r: &SigRule) -> bool {
    match (&l.link, range_of(r)) {
        (Some((_, o)), Some(d)) => descends(s, l.ty, r.lt) && !typed(ext, s, m, l.id, o, d),
        _ => false,
    }
}

/// `linkRulePairs`: each Member Link of `m` paired with each rule of `t`.
pub fn link_rule_pairs<'a>(s: &Ps<'a>, m: Id, t: &Table) -> Vec<(&'a Element, SigRule)> {
    member_links(s, m)
        .into_iter()
        .flat_map(|l| t.rules.iter().map(move |r| (l, *r)))
        .collect()
}

// @tg: implements:: [[typing-rules#^domain]]
// @tg: implements:: [[openspec:typing#Domain rule]]
pub mod domain {
    use super::*;
    pub fn violations_t(ext: ExtJudge, s: &Ps, m: Id, t: &Table) -> Vec<Violation> {
        viol_if(
            link_rule_pairs(s, m, t),
            |p| domain_fails(ext, s, m, p.0, &p.1),
            |p| tv(R::Domain, p.0.id, [p.1.link], Some(m)),
        )
    }
    pub fn violations(ext: ExtJudge, s: &Ps, m: Id) -> Vec<Violation> {
        violations_t(ext, s, m, &table(s, m))
    }
    pub fn check(ext: ExtJudge, s: &Ps, m: Id) -> bool {
        violations(ext, s, m).is_empty()
    }
}

// @tg: implements:: [[typing-rules#^range]]
// @tg: implements:: [[openspec:typing#Range rule]]
pub mod range {
    use super::*;
    pub fn violations_t(ext: ExtJudge, s: &Ps, m: Id, t: &Table) -> Vec<Violation> {
        viol_if(
            link_rule_pairs(s, m, t),
            |p| range_fails(ext, s, m, p.0, &p.1),
            |p| tv(R::Range, p.0.id, [p.1.link], Some(m)),
        )
    }
    pub fn violations(ext: ExtJudge, s: &Ps, m: Id) -> Vec<Violation> {
        violations_t(ext, s, m, &table(s, m))
    }
    pub fn check(ext: ExtJudge, s: &Ps, m: Id) -> bool {
        violations(ext, s, m).is_empty()
    }
}

/* ---------- `card` ---------- */

/// `linkCount`: the Member Links of `m` at or below `l` with subject `x`.
pub fn link_count(s: &Ps, m: Id, l: Id, x: Id) -> u128 {
    member_links(s, m)
        .into_iter()
        .filter(|e| descends(s, e.ty, l) && e.subject() == Some(x))
        .count() as u128
}

/// `domainTypes`: the types of the `domain` rules of `t` applicable to `l`.
pub fn domain_types(s: &Ps, t: &Table, l: Id) -> Vec<Id> {
    app_of(domain_of, s, t, l)
        .into_iter()
        .map(|p| p.1)
        .collect()
}

/// `checkedSet`: the subjects a `card` rule on `l` checks.
pub fn checked_set(ext: ExtJudge, s: &Ps, m: Id, t: &Table, l: Id) -> Vec<Id> {
    let mut v: Vec<Id> = member_links(s, m)
        .into_iter()
        .filter(|e| descends(s, e.ty, l))
        .filter_map(|e| e.subject())
        .collect();
    let ds = domain_types(s, t, l);
    if !ds.is_empty() {
        v.extend(
            members(s, m)
                .iter()
                .copied()
                .filter(|x| ds.iter().all(|d| typed(ext, s, m, *x, &Term::Ref(*x), *d))),
        );
    }
    dedup_ids(v)
}

pub fn card_fails(s: &Ps, m: Id, r: &SigRule, x: Id) -> bool {
    match card_of(r) {
        Some((lo, hi)) => !in_card(link_count(s, m, r.lt, x), lo, hi),
        None => false,
    }
}

/// `cardPairs`: each `card` rule of `t` paired with each subject it checks.
pub fn card_pairs(ext: ExtJudge, s: &Ps, m: Id, t: &Table) -> Vec<(SigRule, Id)> {
    t.rules
        .iter()
        .filter(|r| card_of(r).is_some())
        .flat_map(|r| {
            checked_set(ext, s, m, t, r.lt)
                .into_iter()
                .map(move |x| (*r, x))
        })
        .collect()
}

// @tg: implements:: [[typing-rules#^card]]
// @tg: implements:: [[openspec:typing#Cardinality rule]]
// @tg: implements:: [[openspec:typing#Adding rules only adds violations]]
pub mod card {
    use super::*;
    pub fn violations_t(ext: ExtJudge, s: &Ps, m: Id, t: &Table) -> Vec<Violation> {
        viol_if(
            card_pairs(ext, s, m, t),
            |p| card_fails(s, m, &p.0, p.1),
            |p| tv(R::Card, p.1, [p.0.link], Some(m)),
        )
    }
    pub fn violations(ext: ExtJudge, s: &Ps, m: Id) -> Vec<Violation> {
        violations_t(ext, s, m, &table(s, m))
    }
    pub fn check(ext: ExtJudge, s: &Ps, m: Id) -> bool {
        violations(ext, s, m).is_empty()
    }
}

/* ---------- `member-card` ---------- */

/// `memberCount`: the number of Members of `m` typed by `ty` (carrier: the Member).
pub fn member_count(ext: ExtJudge, s: &Ps, m: Id, ty: Id) -> u128 {
    members(s, m)
        .iter()
        .filter(|x| typed(ext, s, m, **x, &Term::Ref(**x), ty))
        .count() as u128
}

// @tg: implements:: [[typing-rules#^member-card]]
// @tg: implements:: [[openspec:typing#Member cardinality]]
pub mod member_card {
    use super::*;
    pub fn violations_t(ext: ExtJudge, s: &Ps, m: Id, t: &Table) -> Vec<Violation> {
        viol_if(
            t.member_cards.iter(),
            |mc| !in_card(member_count(ext, s, m, mc.ty), mc.lo, mc.hi),
            |mc| tv(R::MemberCard, mc.link, [], Some(m)),
        )
    }
    pub fn violations(ext: ExtJudge, s: &Ps, m: Id) -> Vec<Violation> {
        violations_t(ext, s, m, &table(s, m))
    }
    pub fn check(ext: ExtJudge, s: &Ps, m: Id) -> bool {
        violations(ext, s, m).is_empty()
    }
}

/* ---------- `allowed-type` ---------- */

pub fn allowed_ok(s: &Ps, m: Id, e: &Element) -> bool {
    is_prelude_id(e.ty)
        || is_param(s, e.ty)
        || conformances(s, m)
            .iter()
            .all(|cs| allowed(s, m, cs.0).iter().any(|a| le_b(s, e.ty, *a)))
}

// @tg: implements:: [[typing-rules#^allowed-type]]
// @tg: implements:: [[openspec:typing#Allowed member types]]
pub mod allowed_type {
    use super::*;
    pub fn violations(s: &Ps, m: Id) -> Vec<Violation> {
        viol_if(
            s.elems().iter().filter(|e| member_fast(s, m, e.id)),
            |e| !allowed_ok(s, m, e),
            |e| tv(R::AllowedType, e.id, [e.ty], Some(m)),
        )
    }
    pub fn check(s: &Ps, m: Id) -> bool {
        violations(s, m).is_empty()
    }
}

/* ---------- `binding` ---------- */

pub fn bindings_of_type<'a>(s: &Ps<'a>, c: Id, p: Id) -> Vec<&'a Element> {
    bindings(s, c).into_iter().filter(|l| l.ty == p).collect()
}

/// `bindingObjOk`: a Binding's object is a type that is not a Parameter.
pub fn binding_obj_ok(s: &Ps, l: &Element) -> bool {
    match l.object() {
        Some(Term::Ref(a)) => !is_param(s, *a),
        _ => false,
    }
}

pub fn obj_ids(l: &Element) -> Vec<Id> {
    match l.object() {
        Some(Term::Ref(a)) => vec![*a],
        _ => vec![],
    }
}

/// `allParams`: the Parameters of every conformance of `m`.
pub fn all_params(s: &Ps, m: Id) -> Vec<Id> {
    dedup_ids(conformances(s, m).iter().flat_map(|cs| params(s, cs.1)))
}

/// `boundTo`: the objects `m`'s `conforms_to` Links bind `p` to.
pub fn bound_to(s: &Ps, m: Id, p: Id) -> Vec<Id> {
    conformances(s, m)
        .iter()
        .filter_map(|cs| binding_of(s, cs.0, p))
        .collect()
}

pub fn binding_links_on(s: &Ps, m: Id, p: Id) -> Vec<Id> {
    conformances(s, m)
        .iter()
        .flat_map(|cs| bindings_of_type(s, cs.0, p).into_iter().map(|l| l.id))
        .collect()
}

pub fn param_pairs(s: &Ps, m: Id) -> Vec<(Id, Id)> {
    conformances(s, m)
        .iter()
        .flat_map(|cs| {
            dedup_ids(params(s, cs.1))
                .into_iter()
                .map(move |p| (cs.0, p))
        })
        .collect()
}

pub fn binding_pairs<'a>(s: &Ps<'a>, m: Id) -> Vec<(Id, &'a Element)> {
    conformances(s, m)
        .iter()
        .flat_map(|cs| bindings(s, cs.0).into_iter().map(move |l| (cs.1, l)))
        .collect()
}

// @tg: implements:: [[typing-rules#^binding]]
// @tg: implements:: [[openspec:typing#Parameters and bindings]]
// @tg: implements:: [[openspec:typing#Rebinding a parameter]]
pub mod binding {
    use super::*;
    pub fn violations(s: &Ps, m: Id) -> Vec<Violation> {
        let mut v = viol_if(
            param_pairs(s, m),
            |cp| bindings_of_type(s, cp.0, cp.1).len() != 1,
            |cp| {
                let mut rel = vec![cp.1];
                rel.extend(bindings_of_type(s, cp.0, cp.1).iter().map(|l| l.id));
                tv(R::Binding, cp.0, rel, Some(m))
            },
        );
        v.extend(viol_if(
            binding_pairs(s, m),
            |sl| !(params(s, sl.0).contains(&sl.1.ty) && binding_obj_ok(s, sl.1)),
            |sl| tv(R::Binding, sl.1.id, obj_ids(sl.1), Some(m)),
        ));
        v.extend(viol_if(
            all_params(s, m),
            |p| {
                let b = bound_to(s, m, *p);
                !b.iter().all(|a| b.iter().all(|x| x == a))
            },
            |p| tv(R::Binding, *p, binding_links_on(s, m, *p), Some(m)),
        ));
        v
    }
    pub fn check(s: &Ps, m: Id) -> bool {
        violations(s, m).is_empty()
    }
}

/* ---------- `rule-conflict` ---------- */

/// `typeSetOkB`: a set of applicable `domain` (or `range`) types is consistent.
pub fn type_set_ok_b(s: &Ps, skip: bool, rs: &[(Id, Id)]) -> bool {
    rs.is_empty()
        || (skip && rs.iter().any(|p| is_param(s, p.1)))
        || s.elems()
            .iter()
            .any(|e| s.s.is_type(e.id) && rs.iter().all(|p| le_b(s, e.id, p.1)))
}

/// `exactCards`: the `card` rules of `t` whose subject is exactly `l`.
pub fn exact_cards(t: &Table, l: Id) -> Vec<(Id, u128, Option<u128>)> {
    t.rules
        .iter()
        .filter_map(|r| card_of(r).and_then(|c| (r.lt == l).then_some((r.link, c.0, c.1))))
        .collect()
}

/// `memberCardsOn`: the member cardinalities of `t` on `ty`.
pub fn member_cards_on(t: &Table, ty: Id) -> Vec<(Id, u128, Option<u128>)> {
    t.member_cards
        .iter()
        .filter(|m| m.ty == ty)
        .map(|m| (m.link, m.lo, m.hi))
        .collect()
}

pub fn card_types(t: &Table) -> Vec<Id> {
    dedup_ids(t.member_cards.iter().map(|m| m.ty))
}

/// `cardsMeetB`: every lower bound is at most every upper bound.
pub fn cards_meet_b(cs: &[(Id, u128, Option<u128>)]) -> bool {
    cs.iter()
        .all(|a| cs.iter().all(|b| b.2.is_none_or(|h| a.1 <= h)))
}

/// `ownTable`: the rules and member cardinalities of the extension closure of `s`, unresolved.
pub fn own_table(st: &Ps, s: Id) -> Table {
    let cl = closure(st, s);
    Table {
        rules: cl
            .iter()
            .flat_map(|x| decode_sig(st, *x).rules.clone())
            .collect(),
        member_cards: cl
            .iter()
            .flat_map(|x| decode_sig(st, *x).member_cards.clone())
            .collect::<Vec<MemberCard>>(),
    }
}

// @tg: implements:: [[typing-rules#^rule-conflict]]
// @tg: implements:: [[openspec:typing#Rule conflicts]]
pub mod rule_conflict {
    use super::*;
    pub fn violations_t(s: &Ps, skip: bool, ctx: Id, t: &Table) -> Vec<Violation> {
        let lts = link_types(s);
        let mut v = viol_if(
            lts.iter(),
            |l| !type_set_ok_b(s, skip, &app_of(domain_of, s, t, **l)),
            |l| {
                tv(
                    R::RuleConflict,
                    **l,
                    app_of(domain_of, s, t, **l).iter().map(|p| p.0),
                    Some(ctx),
                )
            },
        );
        v.extend(viol_if(
            lts.iter(),
            |l| !type_set_ok_b(s, skip, &app_of(range_of, s, t, **l)),
            |l| {
                tv(
                    R::RuleConflict,
                    **l,
                    app_of(range_of, s, t, **l).iter().map(|p| p.0),
                    Some(ctx),
                )
            },
        ));
        v.extend(viol_if(
            lts.iter(),
            |l| !cards_meet_b(&exact_cards(t, **l)),
            |l| {
                tv(
                    R::RuleConflict,
                    **l,
                    exact_cards(t, **l).iter().map(|p| p.0),
                    Some(ctx),
                )
            },
        ));
        v.extend(viol_if(
            card_types(t),
            |ty| !((skip && is_param(s, *ty)) || cards_meet_b(&member_cards_on(t, *ty))),
            |ty| {
                tv(
                    R::RuleConflict,
                    *ty,
                    member_cards_on(t, *ty).iter().map(|p| p.0),
                    Some(ctx),
                )
            },
        ));
        v
    }
    /// At a closed Context `m`: its rule table, Parameters resolved.
    pub fn violations(s: &Ps, m: Id) -> Vec<Violation> {
        violations_t(s, false, m, &table(s, m))
    }
    pub fn check(s: &Ps, m: Id) -> bool {
        violations(s, m).is_empty()
    }
    /// At a Signature `sg`: its closure's own rules; a set naming a Parameter is skipped.
    pub fn sig_violations(s: &Ps, sg: Id) -> Vec<Violation> {
        violations_t(s, true, sg, &own_table(s, sg))
    }
    pub fn sig_check(s: &Ps, sg: Id) -> bool {
        sig_violations(s, sg).is_empty()
    }
}

/* ---------- `foreign-parameter` ---------- */

/// `namedType`: the type a `domain` or `range` rule names.
pub fn named_type(r: &SigRule) -> Option<Id> {
    match r.body {
        RuleBody::Domain(d) | RuleBody::Range(d) => Some(d),
        RuleBody::Card(..) => None,
    }
}

pub fn foreign_rule(st: &Ps, s: Id, r: &SigRule) -> bool {
    match named_type(r) {
        Some(d) => is_param(st, d) && !params(st, s).contains(&d),
        None => false,
    }
}

// @tg: implements:: [[typing-rules#^foreign-parameter]]
// @tg: implements:: [[openspec:typing#Foreign parameters]]
pub mod foreign_parameter {
    use super::*;
    pub fn violations(st: &Ps, s: Id) -> Vec<Violation> {
        let sig = decode_sig(st, s);
        let mut v = viol_if(
            sig.rules.iter(),
            |r| foreign_rule(st, s, r),
            |r| tv(R::ForeignParameter, r.link, named_type(r), Some(s)),
        );
        v.extend(viol_if(
            sig.member_cards.iter(),
            |m| is_param(st, m.ty) && !params(st, s).contains(&m.ty),
            |m| tv(R::ForeignParameter, m.link, [m.ty], Some(s)),
        ));
        v
    }
    pub fn check(st: &Ps, s: Id) -> bool {
        violations(st, s).is_empty()
    }
}

/* ---------- `refinement` and `refined-instance` ---------- */

/// `refSubjects`: subjects of present `refines` or predicate Links.
pub fn ref_subjects(s: &Ps) -> Vec<Id> {
    dedup_ids(s.elems().iter().filter_map(|e| {
        if e.ty == p::REFINES || PREDICATE_LINK_TYPES.contains(&e.ty) || e.ty == EXT_LINK_TYPE {
            e.subject()
        } else {
            None
        }
    }))
}

/// `fitsB`: the predicate Links on `r` fit the base primitive `pr`.
pub fn fits_b(s: &Ps, r: Id, pr: Id) -> bool {
    s.elems().iter().all(|e| {
        e.subject() != Some(r)
            || ((![p::MIN_VALUE, p::MAX_VALUE, p::ONE_OF].contains(&e.ty)
                || matches!(e.object(), Some(Term::Val(w)) if prim_type(w) == pr))
                && (e.ty != p::LENGTH || [STR, IRI, BYTES].contains(&pr))
                && (e.ty != p::PATTERN || [STR, IRI].contains(&pr)))
    })
}

/// `refOkB`: `r`, the subject of a `refines` or predicate Link, is well formed.
pub fn ref_ok_b(s: &Ps, r: Id) -> bool {
    !is_primitive(r)
        && match term_of(s, r) {
            Some(pr) => fits_b(s, r, pr),
            None => false,
        }
        && !bases(s, r)
            .iter()
            .any(|b| reach_refines(s, *b).contains(&r))
}

/// `subOfOkB`: a `sub_of` Link into a Primitive or a refined type has a subject that refines it.
pub fn sub_of_ok_b(s: &Ps, a: Id, r: Id) -> bool {
    !(is_primitive(r) || term_of(s, r).is_some()) || reach_refines(s, a).contains(&r)
}

// @tg: implements:: [[typing-rules#^refinement]]
// @tg: implements:: [[openspec:typing#Refinement well-formedness]]
// @tg: implements:: [[openspec:typing#Subtyping into a value type]]
pub mod refinement {
    use super::*;
    pub fn violations(s: &Ps) -> Vec<Violation> {
        let mut v = viol_if(
            ref_subjects(s),
            |r| !ref_ok_b(s, *r),
            |r| tv(R::Refinement, *r, [], None),
        );
        v.extend(viol_if(
            sub_of_edges(s).iter().copied(),
            |p| !sub_of_ok_b(s, p.0, p.1),
            |p| tv(R::Refinement, p.0, [], None),
        ));
        v
    }
    pub fn check(s: &Ps) -> bool {
        violations(s).is_empty()
    }
}

// @tg: implements:: [[typing-rules#^refined-instance]]
// @tg: implements:: [[openspec:typing#Refined types classify values]]
pub mod refined_instance {
    use super::*;
    pub fn violations(s: &Ps) -> Vec<Violation> {
        viol_if(
            s.elems().iter(),
            |e| is_primitive(e.ty) || base_of(s, e.ty).is_some(),
            |e| tv(R::RefinedInstance, e.id, [e.ty], None),
        )
    }
    pub fn check(s: &Ps) -> bool {
        violations(s).is_empty()
    }
}

/* ---------- conformance (design D4) ---------- */

/// `closedB`: `m` is the subject of a present `conforms_to` Link.
pub fn closed_b(s: &Ps, m: Id) -> bool {
    !conformances(s, m).is_empty()
}

/// `isSignatureB`.
pub fn is_signature_b(s: &Ps, x: Id) -> bool {
    type_is(s, x, p::SIGNATURE)
}

// @tg: implements:: [[openspec:typing#Conformance]]
// @tg: implements:: [[openspec:typing#Closed contexts are the only typed contexts]]
/// `contextViolations`: the violations of a closed Context.
pub fn context_violations(ext: ExtJudge, s: &Ps, m: Id) -> Vec<Violation> {
    let t = table(s, m);
    let mut v = rule_conflict::violations_t(s, false, m, &t);
    v.extend(domain::violations_t(ext, s, m, &t));
    v.extend(range::violations_t(ext, s, m, &t));
    v.extend(card::violations_t(ext, s, m, &t));
    v.extend(member_card::violations_t(ext, s, m, &t));
    v.extend(binding::violations(s, m));
    v.extend(allowed_type::violations(s, m));
    v
}

// @tg: implements:: [[openspec:typing#Signature consistency]]
/// `sigViolations`: the violations of a Signature.
pub fn sig_violations(s: &Ps, sg: Id) -> Vec<Violation> {
    let mut v = rule_conflict::sig_violations(s, sg);
    v.extend(foreign_parameter::violations(s, sg));
    v
}

// @tg: implements:: [[openspec:typing#Refinement judgment]]
/// `refinementViolations`: the violations of the refinements, with no Context.
pub fn refinement_violations(s: &Ps) -> Vec<Violation> {
    let mut v = refinement::violations(s);
    v.extend(refined_instance::violations(s));
    v
}

pub fn conforms_b(ext: ExtJudge, s: &Ps, m: Id) -> bool {
    context_violations(ext, s, m).is_empty()
}
pub fn sig_consistent_b(s: &Ps, sg: Id) -> bool {
    sig_violations(s, sg).is_empty()
}
pub fn refinements_ok_b(s: &Ps) -> bool {
    refinement_violations(s).is_empty()
}

/* ---------- External obligations (design D8) ---------- */

/// `termObligations`: the Obligations met while typing `t` against `ty` with carrier `k`: one per
/// External predicate of each refined type that a derivation of `ty` uses. A type `src` with `ty` in
/// its `sub_of` and Binding reach is a source, and every refined type on the `refines` chain of a
/// source is used (it is a base, which a refined type requires typed).
pub fn term_obligations(s: &Ps, m: Id, k: Id, t: &Term, ty: Id) -> Vec<Obligation> {
    match t {
        Term::Val(v) => {
            let ts = val_types(&holds_all, s, m, k, v);
            let srcs: Vec<Id> = ts
                .iter()
                .copied()
                .filter(|x| type_reach(s, m, *x).contains(&ty))
                .collect();
            ts.iter()
                .copied()
                .filter(|r| {
                    !bases(s, *r).is_empty()
                        && srcs.iter().any(|x| reach_refines(s, *x).contains(r))
                })
                .flat_map(|r| {
                    preds(s, r)
                        .into_iter()
                        .filter_map(|pr| match pr {
                            Pred::External(q, mode) => Some(Obligation {
                                pred: q,
                                mode,
                                ctx: m,
                                carrier: k,
                                subject: t.clone(),
                                refined: r,
                            }),
                            _ => None,
                        })
                        .collect::<Vec<_>>()
                })
                .collect()
        }
        Term::Ref(x) => match find(s, *x) {
            Some(e) => {
                let ts = elem_types(&holds_all, s, m, *x, e.ty);
                let srcs: Vec<Id> = ts
                    .iter()
                    .copied()
                    .filter(|y| type_reach(s, m, *y).contains(&ty))
                    .collect();
                ts.iter()
                    .copied()
                    .filter(|r| {
                        refined_atom_b(s, *r)
                            && srcs.iter().any(|y| reach_refines(s, *y).contains(r))
                    })
                    .flat_map(|r| element_obligations(s, m, *x, r))
                    .collect()
            }
            None => Vec::new(),
        },
    }
}

/// `memberObligations`: the Obligations the Members of the closed Context `m` raise by their own
/// declared type: one per External predicate of each refined atom type on the `refines` chain of an
/// Element's type, with the Element as carrier and subject.
// @tg: implements:: [[openspec:certified-checking#Element obligations]]
pub fn member_obligations(s: &Ps, m: Id) -> Vec<Obligation> {
    members(s, m)
        .iter()
        .flat_map(|x| match find(s, *x) {
            Some(e) if refined_atom_b(s, e.ty) => reach_refines(s, e.ty)
                .iter()
                .copied()
                .filter(|r| refined_atom_b(s, *r))
                .flat_map(|r| element_obligations(s, m, *x, r))
                .collect::<Vec<_>>(),
            _ => Vec::new(),
        })
        .collect()
}

/// `contextObligations`: the Obligations met by the `domain` and `range` rules of `m`.
pub fn context_obligations(s: &Ps, m: Id) -> Vec<Obligation> {
    let t = table(s, m);
    let mut out: Vec<Obligation> = Vec::new();
    for (l, r) in link_rule_pairs(s, m, &t) {
        let Some((sj, o)) = &l.link else { continue };
        if !descends(s, l.ty, r.lt) {
            continue;
        }
        if let Some(d) = domain_of(&r) {
            out.extend(term_obligations(s, m, l.id, &Term::Ref(*sj), d));
        }
        if let Some(d) = range_of(&r) {
            out.extend(term_obligations(s, m, l.id, o, d));
        }
    }
    out.extend(member_obligations(s, m));
    let mut seen = std::collections::HashSet::new();
    out.retain(|o| seen.insert(o.clone()));
    out
}

/* ---------- the whole judgment ---------- */

/// `closedContexts`: the subjects of present `conforms_to` Links.
pub fn closed_contexts(s: &Ps) -> Vec<Id> {
    dedup_ids(s.elems().iter().filter_map(|e| {
        if e.ty == p::CONFORMS_TO {
            match &e.link {
                Some((m, Term::Ref(_))) => Some(*m),
                _ => None,
            }
        } else {
            None
        }
    }))
}

/// `signatures`: the present Signatures.
pub fn signatures(s: &Ps) -> Vec<Id> {
    dedup_ids(
        s.elems()
            .iter()
            .filter(|e| e.ty == p::SIGNATURE)
            .map(|e| e.id),
    )
}

/// `allTypingViolations`: every typing violation of the present set, sorted.
pub fn all_typing_violations(ext: ExtJudge, s: &Ps) -> Vec<Violation> {
    let mut v: Vec<Violation> = closed_contexts(s)
        .into_iter()
        .flat_map(|m| context_violations(ext, s, m))
        .collect();
    v.extend(signatures(s).into_iter().flat_map(|x| sig_violations(s, x)));
    v.extend(refinement_violations(s));
    sort_violations(v)
}
