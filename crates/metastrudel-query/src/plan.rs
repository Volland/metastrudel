//! Plans and the planner (design D5, D6), mirroring `Plan.lean`'s `Access`,
//! `Step` and `Plan`. The planner is free in its choices: `metastrudel-ref`
//! checks each plan with `planOk`.

use crate::safe::{known, scope_vars, slot_vars};
use metastrudel_core::query::engine::{CmpOp, EngineError, Goal, Match, Query, ScopeRef, Slot, Var};
use metastrudel_core::{IndexKey, ScanPattern, Stats, Term, TyFilter};
use std::collections::HashMap;

/// A slot a scan may push into its pattern.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SlotName {
    Home,
    Type,
    Subject,
    Object,
}

pub const SLOT_NAMES: [SlotName; 4] = [SlotName::Home, SlotName::Type, SlotName::Subject, SlotName::Object];

/// How a Match step reads the view: a lookup by its bound id, or a scan with
/// the bound slots pushed into the pattern (the scope and the closure always are).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Access {
    Lookup,
    Scan(Vec<SlotName>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
#[allow(clippy::large_enum_variant)] // a plan holds a few steps; boxing buys nothing
pub enum Step {
    Match { goal: usize, m: Match, access: Access },
    Cmp { goal: usize, op: CmpOp, a: Slot, b: Slot },
    Not { goal: usize, locals: Vec<Var>, steps: Vec<Step> },
}

impl Step {
    pub fn goal(&self) -> usize {
        match self {
            Step::Match { goal, .. } | Step::Cmp { goal, .. } | Step::Not { goal, .. } => *goal,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Plan {
    pub answer: Vec<Var>,
    pub steps: Vec<Step>,
}

pub fn slot_of(m: &Match, n: SlotName) -> &Slot {
    match n {
        SlotName::Home => &m.home,
        SlotName::Type => &m.ty,
        SlotName::Subject => &m.subject,
        SlotName::Object => &m.object,
    }
}

/// A goal can run once `b` is bound (`eligible`).
pub fn eligible(b: &[Var], g: &Goal) -> bool {
    match g {
        Goal::Match(m) => scope_vars(&m.scope).iter().all(|v| b.contains(v)) && (!m.with_subtypes || known(b, &m.ty)),
        Goal::Cmp(CmpOp::Eq, x, y) => known(b, x) || known(b, y),
        Goal::Cmp(_, x, y) => known(b, x) && known(b, y),
        Goal::Not { locals, body } => {
            let mut vs = Vec::new();
            metastrudel_core::query::engine::goals_vars(body, &mut vs);
            vs.iter().all(|v| locals.contains(v) || b.contains(v))
        }
        _ => false,
    }
}

/// What a goal binds when it runs (`Goal.runBinds`).
pub fn run_binds(g: &Goal) -> Vec<Var> {
    match g {
        Goal::Match(m) => m.slots().iter().flat_map(|s| slot_vars(s)).collect(),
        Goal::Cmp(_, a, b) => slot_vars(a).into_iter().chain(slot_vars(b)).collect(),
        _ => vec![],
    }
}

/// The index key of a slot bound by a variable.
fn key_of(n: SlotName) -> IndexKey {
    match n {
        SlotName::Home => IndexKey::Home,
        SlotName::Type => IndexKey::Type,
        SlotName::Subject => IndexKey::Subject,
        SlotName::Object => IndexKey::Object,
    }
}

fn const_id(s: &Slot) -> Option<metastrudel_core::Id> {
    match s {
        Slot::Term(Term::Ref(x)) => Some(*x),
        _ => None,
    }
}

/// The pattern of a Match's constants: its constant fields, shape, closure and
/// constant scope.
pub fn constant_pattern(m: &Match) -> ScanPattern {
    ScanPattern {
        shape: m.shape,
        home: const_id(&m.home),
        ty: const_id(&m.ty).map(|t| if m.with_subtypes { TyFilter::WithSubtypes(t) } else { TyFilter::Exact(t) }),
        subject: const_id(&m.subject),
        object: match &m.object {
            Slot::Term(t) => Some(t.clone()),
            _ => None,
        },
        member_of: match &m.scope {
            ScopeRef::Slot(s) => const_id(s),
            ScopeRef::All => None,
        },
    }
}

/// The planner: greedy over each flattened conjunction (design D6). It asks
/// each Match's estimate and each key's distinct count at most once.
// @tg: implements:: [[openspec:query#Planner order]]
// @tg: implements:: [[openspec:query#Planner cost and access paths]]
// @tg: implements:: [[openspec:query#Planning cost is bounded]]
// @tg: implements:: [[openspec:query#Safe queries have plans]]
// @tg: implements:: [[openspec:query#Scope of a goal]]
pub struct Planner<'s> {
    stats: &'s dyn Stats,
    estimates: HashMap<ScanPattern, u64>,
    distinct: HashMap<IndexKey, u64>,
}

impl<'s> Planner<'s> {
    pub fn new(stats: &'s dyn Stats) -> Self {
        Planner { stats, estimates: HashMap::new(), distinct: HashMap::new() }
    }

    /// The estimates asked of the store so far.
    pub fn estimates_asked(&self) -> usize {
        self.estimates.len()
    }

    /// The distinct counts asked of the store so far.
    pub fn distinct_asked(&self) -> usize {
        self.distinct.len()
    }

    fn estimate(&mut self, p: ScanPattern) -> u64 {
        let stats = self.stats;
        *self.estimates.entry(p).or_insert_with_key(|p| stats.estimate(p))
    }

    fn distinct(&mut self, k: IndexKey) -> u64 {
        let stats = self.stats;
        *self.distinct.entry(k).or_insert_with(|| stats.distinct(k).max(1))
    }

    /// The cost of a Match once `b` is bound (spec `Planner cost and access paths`).
    pub fn cost(&mut self, b: &[Var], m: &Match) -> u64 {
        if known(b, &m.id) {
            return 1;
        }
        let e = self.estimate(constant_pattern(m));
        let mut c = e;
        let mut bound: Vec<IndexKey> = SLOT_NAMES
            .iter()
            .filter(|n| matches!(slot_of(m, **n), Slot::Var(v) if b.contains(v)))
            .map(|n| key_of(*n))
            .collect();
        if matches!(&m.scope, ScopeRef::Slot(Slot::Var(v)) if b.contains(v)) {
            bound.push(IndexKey::Member);
        }
        for k in bound {
            c = c.min((e / self.distinct(k)).max(1));
        }
        c
    }

    /// Plan an annotated, instantiated query, refusing a Call and an unsafe
    /// query as [`crate::prepare`] does.
    pub fn plan(&mut self, q: &Query) -> Result<Plan, EngineError> {
        crate::safe::check(q)?;
        let body = q.flatten().body;
        Ok(Plan { answer: q.answer.clone(), steps: self.level(&[], &body)? })
    }

    /// One conjunction: filters (comparisons, negations) as soon as they are
    /// eligible, otherwise the eligible Match of least cost, ties by position.
    /// A goal that never becomes eligible is an error, never a dropped step:
    /// for a safe query it does not happen (`safe_has_plan`).
    fn level(&mut self, outer: &[Var], gs: &[Goal]) -> Result<Vec<Step>, EngineError> {
        let mut b = outer.to_vec();
        let mut pending: Vec<usize> = (0..gs.len()).collect();
        let mut steps = Vec::new();
        while !pending.is_empty() {
            let filter = pending.iter().copied().find(|&i| !matches!(gs[i], Goal::Match(_)) && eligible(&b, &gs[i]));
            let pick = match filter {
                Some(i) => Some(i),
                None => {
                    let mut best: Option<(u64, usize)> = None;
                    for &i in &pending {
                        if let Goal::Match(m) = &gs[i] {
                            if eligible(&b, &gs[i]) {
                                let c = self.cost(&b, m);
                                if best.is_none_or(|(bc, _)| c < bc) {
                                    best = Some((c, i));
                                }
                            }
                        }
                    }
                    best.map(|(_, i)| i)
                }
            };
            let Some(i) = pick else {
                return Err(EngineError::UnsupportedGoal("a goal that no order of its conjunction can run".into()));
            };
            pending.retain(|&j| j != i);
            match &gs[i] {
                Goal::Match(m) => {
                    let access = if known(&b, &m.id) {
                        Access::Lookup
                    } else {
                        Access::Scan(SLOT_NAMES.iter().copied().filter(|n| known(&b, slot_of(m, *n))).collect())
                    };
                    steps.push(Step::Match { goal: i, m: m.clone(), access });
                    b.extend(run_binds(&gs[i]));
                }
                Goal::Cmp(op, x, y) => {
                    steps.push(Step::Cmp { goal: i, op: *op, a: x.clone(), b: y.clone() });
                    b.extend(run_binds(&gs[i]));
                }
                Goal::Not { locals, body } => {
                    let sub = self.level(&b, body)?;
                    steps.push(Step::Not { goal: i, locals: locals.clone(), steps: sub });
                }
                // a checked, flattened query has neither
                Goal::Scoped(..) | Goal::Call(..) => {}
            }
        }
        Ok(steps)
    }
}
