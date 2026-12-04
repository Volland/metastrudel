//! Safety and the front door (design D3, D4), mirroring `Eval.lean` (`Bound`,
//! `boundSet`, `Goal.safeB`) and `Plan.lean` (`Goal.unsafeV`,
//! `Query.firstUnsafe`, `Query.prepare`) name for name.
//!
//! [`prepare`] is what a run does before it opens a view: annotate, instantiate
//! the arguments (`unknown-argument`), refuse a Call (`call-needs-reasoner`)
//! when no Reasoner is supplied, then refuse an unsafe query naming its first
//! unsafe variable (`unsafe-variable`): the answer variables first, then the
//! goals in order. With a Reasoner ([`prepare_with`]), a Call is safe: its
//! solve binds every variable among its arguments (the `query` delta of
//! add-reasoning).

use metastrudel_core::query::engine::{goals_vars, Answer, CmpOp, EngineError, Goal, Query, ScopeRef, Slot, Var};
use metastrudel_core::Id;

pub(crate) fn slot_vars(s: &Slot) -> Vec<Var> {
    s.var().into_iter().collect()
}

pub(crate) fn scope_vars(r: &ScopeRef) -> Vec<Var> {
    match r {
        ScopeRef::All => vec![],
        ScopeRef::Slot(s) => slot_vars(s),
    }
}

fn vars_l(gs: &[Goal]) -> Vec<Var> {
    let mut out = Vec::new();
    goals_vars(gs, &mut out);
    out
}

/// A slot is known under `b`: a Term, or a bound variable (`Slot.known`).
pub fn known(b: &[Var], s: &Slot) -> bool {
    match s {
        Slot::Var(v) => b.contains(v),
        Slot::Term(_) => true,
        Slot::Any => false,
    }
}

/// The variables the Matches and Calls of a goal bind, through scoped
/// bodies, not through negations (`Goal.binds`). A Call binds its argument
/// variables: its solve's answers are ground.
fn binds(g: &Goal, out: &mut Vec<Var>) {
    match g {
        Goal::Match(m) => {
            for s in m.slots() {
                out.extend(slot_vars(s));
            }
        }
        Goal::Call(_, args) => args.iter().for_each(|s| out.extend(slot_vars(s))),
        Goal::Scoped(_, b) => b.iter().for_each(|g| binds(g, out)),
        _ => {}
    }
}

/// The `=` comparisons of a goal, through scoped bodies (`Goal.eqs`).
fn eqs<'a>(g: &'a Goal, out: &mut Vec<(&'a Slot, &'a Slot)>) {
    match g {
        Goal::Cmp(CmpOp::Eq, a, b) => out.push((a, b)),
        Goal::Scoped(_, b) => b.iter().for_each(|g| eqs(g, out)),
        _ => {}
    }
}

/// One round of `=` binding (`eqRound`).
fn eq_round(mut b: Vec<Var>, es: &[(&Slot, &Slot)]) -> Vec<Var> {
    for (x, y) in es {
        match (x, y) {
            (Slot::Var(v), y) => {
                if known(&b, y) && !b.contains(v) {
                    b.push(*v);
                } else if let Slot::Var(w) = y {
                    if b.contains(v) && !b.contains(w) {
                        b.push(*w);
                    }
                }
            }
            (x, Slot::Var(w)) if known(&b, x) && !b.contains(w) => b.push(*w),
            _ => {}
        }
    }
    b
}

/// The bound set of a conjunction given the variables `outer` bound around it
/// (`boundSet`, the Bool check of `Bound`).
// @tg: implements:: [[openspec:query#Bound variables]]
pub fn bound_set(outer: &[Var], gs: &[Goal]) -> Vec<Var> {
    let mut es = Vec::new();
    gs.iter().for_each(|g| eqs(g, &mut es));
    let mut b = outer.to_vec();
    gs.iter().for_each(|g| binds(g, &mut b));
    for _ in 0..es.len() + 1 {
        b = eq_round(b, &es);
    }
    b
}

/// The safety of one goal of a conjunction (`Goal.safeB`): `b` is the
/// conjunction's bound set, `others` that of the conjunction without it.
fn safe_b(b: &[Var], others: &[Var], g: &Goal) -> bool {
    match g {
        Goal::Match(m) => {
            scope_vars(&m.scope).iter().all(|v| others.contains(v))
                && (!m.with_subtypes || (m.ty != Slot::Any && slot_vars(&m.ty).iter().all(|v| others.contains(v))))
        }
        Goal::Cmp(_, x, y) => {
            slot_vars(x).iter().chain(&slot_vars(y)).all(|v| b.contains(v)) && *x != Slot::Any && *y != Slot::Any
        }
        Goal::Not { locals, body } => {
            vars_l(body).iter().all(|v| locals.contains(v) || b.contains(v)) && safe_conj(b, body)
        }
        // a scoped body sees only what the other goals bind
        Goal::Scoped(s, body) => {
            slot_vars(s).iter().all(|v| others.contains(v)) && *s != Slot::Any && safe_conj(others, body)
        }
        // a Call's solve binds its arguments; without a Reasoner `check`
        // refuses it before safety
        Goal::Call(..) => true,
    }
}

/// The conjunctions `gs` without goal `i`.
fn without(gs: &[Goal], i: usize) -> Vec<Goal> {
    gs.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, g)| g.clone()).collect()
}

fn safe_conj(outer: &[Var], gs: &[Goal]) -> bool {
    let b = bound_set(outer, gs);
    (0..gs.len()).all(|i| safe_b(&b, &bound_set(outer, &without(gs, i)), &gs[i]))
}

/// The variables a goal waits for under `b` (`Goal.waitsFor`).
fn waits_for(b: &[Var], g: &Goal) -> Vec<Var> {
    let mut vs = match g {
        Goal::Match(m) => {
            let mut v = scope_vars(&m.scope);
            if m.with_subtypes {
                v.extend(slot_vars(&m.ty));
            }
            v
        }
        Goal::Cmp(_, x, y) => slot_vars(x).into_iter().chain(slot_vars(y)).collect(),
        Goal::Not { locals, body } => vars_l(body).into_iter().filter(|v| !locals.contains(v)).collect(),
        // a Call in a scope, after `plan::flatten`
        Goal::Scoped(s, _) => slot_vars(s),
        _ => vec![],
    };
    vs.retain(|v| !b.contains(v));
    vs
}

/// The eligibility closure over one level (`stuckGoals`): the first variable
/// the first goal that never becomes eligible waits for.
fn stuck_level(outer: &[Var], gs: &[Goal]) -> Option<Var> {
    let mut b = outer.to_vec();
    let mut pending: Vec<&Goal> = gs.iter().collect();
    while !pending.is_empty() {
        let Some(i) = pending.iter().position(|g| crate::plan::eligible(&b, g)) else {
            return waits_for(&b, pending[0]).first().copied();
        };
        let g = pending.remove(i);
        match g {
            Goal::Not { body, .. } => {
                if let Some(v) = stuck_level(&b, body) {
                    return Some(v);
                }
            }
            _ => b.extend(crate::plan::run_binds(g)),
        }
    }
    None
}

/// The first variable that no order of the flattened body binds in time
/// (`Query.stuck`): a cycle of scopes.
pub fn stuck(q: &Query) -> Option<Var> {
    stuck_level(&[], &crate::plan::flatten(q).body)
}

/// The Bool check of `Safe` (`Query.safe`).
// @tg: implements:: [[openspec:query#Safe queries]]
pub fn safe(q: &Query) -> bool {
    let b = bound_set(&[], &q.body);
    q.answer.iter().all(|v| b.contains(v)) && safe_conj(&[], &q.body) && stuck(q).is_none()
}

/// The variables that make one goal unsafe (`Goal.unsafeV`).
fn unsafe_v(b: &[Var], others: &[Var], g: &Goal) -> Vec<Var> {
    match g {
        Goal::Match(m) => {
            let mut out: Vec<Var> = scope_vars(&m.scope).into_iter().filter(|v| !others.contains(v)).collect();
            if m.with_subtypes {
                out.extend(slot_vars(&m.ty).into_iter().filter(|v| !others.contains(v)));
            }
            out
        }
        Goal::Cmp(_, x, y) => slot_vars(x).into_iter().chain(slot_vars(y)).filter(|v| !b.contains(v)).collect(),
        Goal::Not { locals, body } => {
            let mut out: Vec<Var> = vars_l(body).into_iter().filter(|v| !locals.contains(v) && !b.contains(v)).collect();
            out.extend(unsafe_conj(b, body));
            out
        }
        Goal::Scoped(s, body) => {
            let mut out: Vec<Var> = slot_vars(s).into_iter().filter(|v| !others.contains(v)).collect();
            out.extend(unsafe_conj(others, body));
            out
        }
        Goal::Call(..) => vec![],
    }
}

fn unsafe_conj(outer: &[Var], gs: &[Goal]) -> Vec<Var> {
    let b = bound_set(outer, gs);
    (0..gs.len()).flat_map(|i| unsafe_v(&b, &bound_set(outer, &without(gs, i)), &gs[i])).collect()
}

/// The first variable that makes `q` unsafe (`Query.firstUnsafe`).
pub fn first_unsafe(q: &Query) -> Option<Var> {
    let b = bound_set(&[], &q.body);
    q.answer.iter().copied().filter(|v| !b.contains(v)).chain(unsafe_conj(&[], &q.body)).chain(stuck(q)).next()
}

/// The predicates of the Calls of a conjunction, in order (`Goal.callsL`).
fn calls(gs: &[Goal], out: &mut Vec<Id>) {
    for g in gs {
        match g {
            Goal::Call(p, _) => out.push(*p),
            Goal::Not { body, .. } | Goal::Scoped(_, body) => calls(body, out),
            _ => {}
        }
    }
}

/// The query a run plans and evaluates, or the error that refuses it
/// (`Query.prepare`), with no Reasoner supplied: a Call is refused with
/// `call-needs-reasoner`. It opens no view.
// @tg: implements:: [[openspec:query#Unknown arguments are refused]]
// @tg: implements:: [[openspec:query#Subtype closure in a Match]] {confidence: partial}
pub fn prepare(rho: &Answer, q: &Query) -> Result<Query, EngineError> {
    prepare_with(rho, q, false)
}

/// [`prepare`], with `reasoner` saying whether a Reasoner is supplied: with
/// one, a Call is planned as a Call step and is not refused.
pub fn prepare_with(rho: &Answer, q: &Query, reasoner: bool) -> Result<Query, EngineError> {
    let q = q.clone().annotate().instantiate(rho)?;
    check_with(&q, reasoner)?;
    Ok(q)
}

/// The checks of [`prepare`] after instantiation, with no Reasoner: Calls,
/// then safety.
pub fn check(q: &Query) -> Result<(), EngineError> {
    check_with(q, false)
}

/// The checks of [`prepare_with`] after instantiation: the first Call when no
/// Reasoner is supplied (`call-needs-reasoner` naming its predicate, `of`
/// included), then safety.
// @tg: implements:: [[openspec:query#Calls need a reasoner]]
pub fn check_with(q: &Query, reasoner: bool) -> Result<(), EngineError> {
    let mut cs = Vec::new();
    calls(&q.body, &mut cs);
    if let (Some(p), false) = (cs.first(), reasoner) {
        return Err(EngineError::CallNeedsReasoner(*p));
    }
    if let Some(v) = first_unsafe(q) {
        return Err(EngineError::UnsafeVariable(v));
    }
    if !safe(q) {
        return Err(EngineError::UnsupportedGoal("a comparison or closure type slot that is _".into()));
    }
    Ok(())
}
