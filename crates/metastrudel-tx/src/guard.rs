//! The tx guard (`txGuard` in `lean/Metastrudel/Check/Tx.lean` and `LedgerIsolation.lean`): the
//! writer's Ledger rule, the shape rule of `external` Links and the loading rule.

use metastrudel_core::check::{parse_mode, LiveView};
use metastrudel_core::kernel::{sort_violations, Cand, Present, Rule, Source, TxRuleId, Violation};
use metastrudel_core::query::Codec;
use metastrudel_core::reason::rulebase::{rule_base, CollectFailure};
use metastrudel_core::reason::Goal;
use metastrudel_core::store::CheckError;
use metastrudel_core::vocab::{
    CHK_CARRIER, CHK_CERTIFICATE, CHK_CONTEXT, CHK_ENGINE, CHK_FRAME_DIGEST, CHK_JUDGED_AT,
    CHK_LEDGER, CHK_LF_SOURCE, CHK_MODE, CHK_NOTE, CHK_OUTCOME, CHK_PREDICATE, CHK_REFINED,
    CHK_STEPS, CHK_STEP_LIMIT, CHK_SUBJECT, CHK_VERDICT,
};
use metastrudel_core::{AsOf, Element, Id, Term, Value};
use metastrudel_types::typed::EXT_LINK_TYPE;

/// The `q:arity` Attribute type (id 32823).
pub const Q_ARITY: Id = Id(32823);

/// The source every tx-guard violation names (`txSource`).
pub fn tx_source() -> Source {
    Source::Checker("tx".to_string())
}

/// A violation of the tx guard: no Context.
fn viol(rule: TxRuleId, elements: Vec<Id>) -> Violation {
    Violation {
        source: tx_source(),
        rule: Rule::Tx(rule),
        elements,
        context: None,
    }
}

/// The Elements `e` refers to: its subject and its object when that is a reference (`krefs`).
fn krefs(e: &Element) -> Vec<Id> {
    match &e.link {
        None => vec![],
        Some((s, Term::Ref(o))) => vec![*s, *o],
        Some((s, Term::Val(_))) => vec![*s],
    }
}

/// `homedLedger`: some live Element of `s` with id `x` is homed in `chk:Ledger`.
fn homed_ledger(s: &Present, x: Id) -> bool {
    s.find(x).is_some_and(|e| e.home == CHK_LEDGER)
}

/// `ledgerWrite` (CC-04): a client commit asserts nothing homed in the Ledger and no Link with a
/// Ledger-homed subject or object, retracts no Ledger-homed Atom, and retracts a Ledger-homed Link
/// only with its subject and object. A cascade is not an explicit retract, so it is allowed.
// @tg: implements:: [[openspec:certified-checking#The Ledger is written only by the offline checker]]
pub fn ledger_write(c: &Cand) -> Vec<Violation> {
    let mut v: Vec<Violation> =
        c.n.iter()
            .filter(|e| e.home == CHK_LEDGER || krefs(e).iter().any(|x| homed_ledger(&c.pp, *x)))
            .map(|e| viol(TxRuleId::LedgerWrite, vec![e.id]))
            .collect();
    v.extend(
        c.r.iter()
            .filter(|r| {
                c.gg.find(**r).is_some_and(|e| {
                    e.home == CHK_LEDGER
                        && (e.is_atom() || !krefs(e).iter().all(|x| c.r.contains(x)))
                })
            })
            .map(|r| viol(TxRuleId::LedgerWrite, vec![*r])),
    );
    v
}

/// The link types of a Verdict's own Links (`verdictLinkTypes`).
const VERDICT_LINK_TYPES: [Id; 13] = [
    CHK_CARRIER,
    CHK_SUBJECT,
    CHK_CONTEXT,
    CHK_REFINED,
    CHK_PREDICATE,
    CHK_JUDGED_AT,
    CHK_OUTCOME,
    CHK_STEPS,
    CHK_STEP_LIMIT,
    CHK_ENGINE,
    CHK_CERTIFICATE,
    CHK_NOTE,
    CHK_FRAME_DIGEST,
];

/// `ledgerShape`: a Verdict Atom, or a Verdict's own Link on a subject homed in the Ledger. Any
/// other Element homed there could change the judging view of another Context.
fn ledger_shape(s: &Present, e: &Element) -> bool {
    match &e.link {
        None => e.ty == CHK_VERDICT,
        Some((x, _)) => VERDICT_LINK_TYPES.contains(&e.ty) && homed_ledger(s, *x),
    }
}

/// `ledgerScope`: a Ledger commit asserts only Verdict Atoms and a Verdict's own Links, homed in
/// `chk:Ledger` with a subject homed there, and retracts only Elements homed there.
// @tg: implements:: [[openspec:certified-checking#Ledger commits keep Verdicts current]]
// @tg: implements:: [[openspec:certified-checking#The Ledger is written only by the offline checker]]
pub fn ledger_scope(c: &Cand) -> Vec<Violation> {
    let mut v: Vec<Violation> =
        c.n.iter()
            .filter(|e| e.home != CHK_LEDGER || !ledger_shape(&c.pp, e))
            .map(|e| viol(TxRuleId::LedgerScope, vec![e.id]))
            .collect();
    v.extend(
        c.r.iter()
            .filter(|r| !c.gg.find(**r).is_some_and(|e| e.home == CHK_LEDGER))
            .map(|r| viol(TxRuleId::LedgerScope, vec![*r])),
    );
    v
}

/// The live `chk:mode` Links on the External Link `l`.
fn mode_links<'a>(s: &'a Present, l: &Element) -> Vec<&'a Element> {
    s.elems
        .iter()
        .filter(|m| m.ty == CHK_MODE && m.subject() == Some(l.id))
        .collect()
}

/// A `chk:mode` Link whose object is a Str that parses as a mode (`modeOk`).
fn mode_ok(m: &Element) -> bool {
    match m.object() {
        Some(Term::Val(v)) => parse_mode(v).is_some(),
        _ => false,
    }
}

/// The delta touches `l`: it asserts `l` or one of its `chk:mode` Links, or retracts one.
fn touches(c: &Cand, l: &Element) -> bool {
    c.n.iter()
        .any(|m| m.id == l.id || (m.ty == CHK_MODE && m.subject() == Some(l.id)))
        || c.gg.elems.iter().any(|m| {
            c.c.binary_search(&m.id).is_ok() && m.ty == CHK_MODE && m.subject() == Some(l.id)
        })
}

/// `externalShapeViolations`: each touched `external` Link has exactly one `chk:mode` Link, and its
/// mode parses.
// @tg: implements:: [[openspec:certified-checking#External predicate mode]]
pub fn external_shape(c: &Cand) -> Vec<Violation> {
    c.pp.elems
        .iter()
        .filter(|l| l.ty == EXT_LINK_TYPE && l.is_link() && touches(c, l))
        .filter(|l| match mode_links(&c.pp, l).as_slice() {
            [m] => !mode_ok(m),
            _ => true,
        })
        .map(|l| viol(TxRuleId::ExternalShape, vec![l.id]))
        .collect()
}

/// The `external` Links the candidate asserts, with the predicate each names.
fn externals_asserted(c: &Cand) -> Vec<(Id, Id)> {
    c.n.iter()
        .filter(|l| l.ty == EXT_LINK_TYPE)
        .filter_map(|l| match &l.link {
            Some((_, Term::Ref(p))) => Some((l.id, *p)),
            _ => None,
        })
        .collect()
}

/// The word `not` occurs in the LF source: the LF fragment excludes negation, so a derivation stays
/// valid in any larger fact set (design D8). Mirrors `usesNot` in `Check/RefServe.lean`.
pub fn lf_uses_not(src: &str) -> bool {
    src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '\''))
        .any(|w| w == "not")
}

/// Whether the checking predicate `p` loads: it takes two arguments (a `q:arity` Link of 2), its
/// rule base collects into a program lean-elpi accepts, and, if it is declared in an LF signature
/// (a `chk:lfSource` Link), that source does not use `not`. The Lean reference reads the arity and
/// the `not` check alone.
// @tg: implements:: [[openspec:certified-checking#Checking predicates load]]
pub fn loads(live: &Present, codec: &dyn Codec, p: Id, as_of: AsOf) -> Result<bool, CheckError> {
    let two = live.elems.iter().any(|e| {
        e.ty == Q_ARITY && matches!(&e.link, Some((s, Term::Val(Value::Int(2)))) if *s == p)
    });
    if !two {
        return Ok(false);
    }
    let negated = live.elems.iter().any(|e| {
        e.ty == CHK_LF_SOURCE
            && matches!(&e.link, Some((s, Term::Val(Value::Str(t)))) if *s == p && lf_uses_not(&t.to_string()))
    });
    if negated {
        return Ok(false);
    }
    let view = LiveView::new(live, as_of);
    match rule_base(
        &view,
        codec,
        Goal {
            pred: p,
            args: vec![],
        }
        .clause(),
    ) {
        Ok(_) => Ok(true),
        Err(CollectFailure::Error(_)) => Ok(false),
        Err(CollectFailure::Failed(e)) => Err(CheckError::Store(e)),
    }
}

/// `externalPredicate`: each asserted `external` Link names a checking predicate that loads, or, with
/// no reasoner, is reported unavailable (CC-10).
// @tg: implements:: [[openspec:certified-checking#Missing ElpiChecker fails closed]]
pub fn external_predicate(
    c: &Cand,
    reasoner: bool,
    codec: &dyn Codec,
    as_of: AsOf,
) -> Result<Vec<Violation>, CheckError> {
    let mut v = Vec::new();
    for (l, p) in externals_asserted(c) {
        if !reasoner {
            v.push(viol(TxRuleId::ExternalUnavailable, vec![l, p]));
        } else if !loads(&c.pp, codec, p, as_of)? {
            v.push(viol(TxRuleId::ExternalPredicate, vec![l, p]));
        }
    }
    Ok(v)
}

/// The tx guard: the writer's ledger rule, the shape rule and the loading rule, sorted.
pub fn tx_guard(
    ledger_writer: bool,
    c: &Cand,
    reasoner: bool,
    codec: &dyn Codec,
    as_of: AsOf,
) -> Result<Vec<Violation>, CheckError> {
    let mut v = if ledger_writer {
        ledger_scope(c)
    } else {
        ledger_write(c)
    };
    v.extend(external_shape(c));
    v.extend(external_predicate(c, reasoner, codec, as_of)?);
    Ok(sort_violations(v))
}
