//! The executor (design D7): pull-based nested loops over one read view,
//! mirroring `Plan.lean`'s `runSteps`. Each Match step is a cursor on a stack;
//! a negation runs its sub-plan to the first witness; Answers are projected
//! and deduplicated. A run ends with one [`Outcome`], with the precedence of
//! [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]].

use crate::plan::{slot_of, Access, Plan, SlotName, Step};
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{Answer, CmpOp, Match, ScopeRef, Slot, Var};
use metastrudel_core::{Element, Id, ReadView, Scan, ScanPattern, Scope, Shape, StoreError, Term, TyFilter};
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Instant;

/// The default version limit of a run (spec `Default run limits`).
pub const DEFAULT_VERSION_LIMIT: u64 = 10_000_000;

/// How often, in versions received, a run checks its flag and deadline.
pub const CHECK_EVERY: u64 = 1_024;

/// The limits of a run. Arguments are not an option: the caller instantiates
/// the query before planning (design D4).
#[derive(Clone, Debug)]
pub struct RunOptions {
    pub answer_limit: Option<u64>,
    pub version_limit: Option<u64>,
    pub deadline: Option<Instant>,
    pub cancel: Arc<AtomicBool>,
}

impl Default for RunOptions {
    // @tg: implements:: [[openspec:query#Default run limits]]
    fn default() -> Self {
        RunOptions {
            answer_limit: None,
            version_limit: Some(DEFAULT_VERSION_LIMIT),
            deadline: None,
            cancel: Arc::new(AtomicBool::new(false)),
        }
    }
}

/// How a run ended.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Outcome {
    Complete,
    Truncated,
    Exhausted,
    Cancelled,
    Failed(StoreError),
}

/* ---------- substitutions ---------- */

/// A substitution: the Terms of the variables bound so far.
type Subst = Vec<(Var, Term)>;

fn get(s: &Subst, v: Var) -> Option<&Term> {
    s.iter().find(|(w, _)| *w == v).map(|(_, t)| t)
}

fn slot_get<'a>(s: &'a Subst, x: &'a Slot) -> Option<&'a Term> {
    match x {
        Slot::Var(v) => get(s, *v),
        Slot::Term(t) => Some(t),
        Slot::Any => None,
    }
}

/// Bind a slot to a field (`bindSlot`).
fn bind_slot(s: &mut Subst, x: &Slot, t: &Term) -> bool {
    match x {
        Slot::Var(v) => match get(s, *v) {
            None => {
                s.push((*v, t.clone()));
                true
            }
            Some(u) => u == t,
        },
        Slot::Term(u) => u == t,
        Slot::Any => true,
    }
}

/// Bind the slots of a Match to an Element (`bindMatch`, with `matchesEl`'s
/// shape and Atom checks); the closure type slot is checked apart.
fn bind_match(s: &Subst, m: &Match, e: &Element) -> Option<Subst> {
    match m.shape {
        Some(Shape::Atom) if !e.is_atom() => return None,
        Some(Shape::Link) if e.is_atom() => return None,
        _ => {}
    }
    let mut s = s.clone();
    let ok = bind_slot(&mut s, &m.id, &Term::Ref(e.id))
        && bind_slot(&mut s, &m.home, &Term::Ref(e.home))
        && (m.with_subtypes || bind_slot(&mut s, &m.ty, &Term::Ref(e.ty)))
        && match &e.link {
            None => m.subject == Slot::Any && m.object == Slot::Any,
            Some((sub, ob)) => bind_slot(&mut s, &m.subject, &Term::Ref(*sub)) && bind_slot(&mut s, &m.object, ob),
        };
    ok.then_some(s)
}

/// Comparisons (`cmp`): `<` and `=<` only between Values of one Primitive.
// @tg: implements:: [[openspec:query#Comparisons]]
pub fn cmp(op: CmpOp, x: &Term, y: &Term) -> bool {
    use std::cmp::Ordering::*;
    match (op, x, y) {
        (CmpOp::Eq, a, b) => a == b,
        (CmpOp::Ne, a, b) => a != b,
        (CmpOp::Lt, Term::Val(a), Term::Val(b)) => a.prim() == b.prim() && a.cmp_spec(b) == Less,
        (CmpOp::Le, Term::Val(a), Term::Val(b)) => a.prim() == b.prim() && a.cmp_spec(b) != Greater,
        _ => false,
    }
}

/// A comparison step (`cmpStep`): check it, or bind the free side of an `=`.
// @tg: implements:: [[openspec:query#Equality binds]]
fn cmp_step(s: &Subst, op: CmpOp, a: &Slot, b: &Slot) -> Option<Subst> {
    match (slot_get(s, a), slot_get(s, b)) {
        (Some(x), Some(y)) => cmp(op, x, y).then(|| s.clone()),
        (Some(x), None) => match (op, b) {
            (CmpOp::Eq, Slot::Var(w)) => {
                let mut s = s.clone();
                s.push((*w, x.clone()));
                Some(s)
            }
            _ => None,
        },
        (None, Some(y)) => match (op, a) {
            (CmpOp::Eq, Slot::Var(w)) => {
                let mut s = s.clone();
                s.push((*w, y.clone()));
                Some(s)
            }
            _ => None,
        },
        (None, None) => None,
    }
}

/// The Answer of a substitution: the answer variables, sorted (`restrict`).
fn restrict(s: &Subst, answer: &[Var]) -> Option<Answer> {
    let mut vs = answer.to_vec();
    vs.sort_unstable();
    vs.dedup();
    vs.into_iter().map(|v| get(s, v).map(|t| (v, t.clone()))).collect()
}

/* ---------- the run context ---------- */

/// What a run shares between its steps and its negation probes: the view,
/// the outer scope, the counters and limits, and the closures walked.
struct Ctx<'v> {
    view: &'v dyn ReadView,
    scope: Scope,
    received: u64,
    opts: RunOptions,
    closures: HashMap<Id, HashSet<Id>>,
}

impl Ctx<'_> {
    /// The cancellation flag, then the deadline (checked before each Answer
    /// and every [`CHECK_EVERY`] versions).
    fn interrupt(&self) -> Option<Outcome> {
        if self.opts.cancel.load(Ordering::SeqCst) {
            return Some(Outcome::Cancelled);
        }
        if self.opts.deadline.is_some_and(|d| Instant::now() >= d) {
            return Some(Outcome::Exhausted);
        }
        None
    }

    /// Receive one version: refused beyond the version limit.
    // @tg: implements:: [[openspec:query#Versions received]]
    // @tg: implements:: [[openspec:query#Run budgets]]
    // @tg: implements:: [[openspec:query#Cancellation]]
    fn receive(&mut self) -> Result<(), Outcome> {
        if self.opts.version_limit.is_some_and(|l| self.received >= l) {
            return Err(self.interrupt().unwrap_or(Outcome::Exhausted));
        }
        self.received += 1;
        if self.received.is_multiple_of(CHECK_EVERY) {
            if let Some(o) = self.interrupt() {
                return Err(o);
            }
        }
        Ok(())
    }

    /// Every visible version of a scan, each received.
    fn scan_all(&mut self, p: &ScanPattern) -> Result<Vec<Element>, Outcome> {
        let mut out = Vec::new();
        for r in self.view.scan(p) {
            let e = r.map_err(Outcome::Failed)?;
            self.receive()?;
            out.push(e);
        }
        Ok(out)
    }

    /// The types that are `t` or descend from it through visible `sub_of`
    /// Links, walked once per run (`PS.descends`).
    fn closure(&mut self, t: Id) -> Result<&HashSet<Id>, Outcome> {
        if !self.closures.contains_key(&t) {
            let mut seen: HashSet<Id> = [t].into();
            let mut stack = vec![t];
            while let Some(x) = stack.pop() {
                let p = ScanPattern {
                    ty: Some(TyFilter::Exact(p::SUB_OF)),
                    object: Some(Term::Ref(x)),
                    ..Default::default()
                };
                for l in self.scan_all(&p)? {
                    if let Some(s) = l.subject() {
                        if seen.insert(s) {
                            stack.push(s);
                        }
                    }
                }
            }
            self.closures.insert(t, seen);
        }
        Ok(&self.closures[&t])
    }

    /// `x` is a member of the Context `m` (`memberB`): homed there, or the
    /// object of a visible Membership Link from `m`.
    fn member(&mut self, m: Id, e: &Element) -> Result<bool, Outcome> {
        if e.home == m {
            return Ok(true);
        }
        let p = ScanPattern {
            subject: Some(m),
            object: Some(Term::Ref(e.id)),
            ty: Some(TyFilter::WithSubtypes(p::MEMBERSHIP)),
            ..Default::default()
        };
        Ok(!self.scan_all(&p)?.is_empty())
    }
}

/* ---------- the cursor stack ---------- */

/// Where a step's candidates come from.
enum Source<'v> {
    Scan(Scan<'v>),
    Lookup(Option<Element>),
    /// A comparison's or negation's result, or a solution (at the end of the steps).
    Once(Option<Subst>),
}

struct Frame<'v> {
    depth: usize,
    sigma: Subst,
    /// The resolved scope of a Match step.
    scope: Option<Scope>,
    src: Source<'v>,
}

/// The nested loops over one level's steps.
struct Machine<'p, 'v> {
    steps: &'p [Step],
    stack: Vec<Frame<'v>>,
}

/// The scope a Match is judged in (`ScopeRef.resolve`): `None` has no members.
fn resolve(s: &Subst, outer: Scope, r: &ScopeRef) -> Option<Scope> {
    match r {
        ScopeRef::All => Some(outer),
        ScopeRef::Slot(x) => match slot_get(s, x) {
            Some(Term::Ref(m)) => Some(Scope::Ctx(*m)),
            _ => None,
        },
    }
}

/// The pattern of a scan step (`scanPattern`): `None` when a pushed id slot
/// holds a Value, so the step reads nothing.
fn scan_pattern(s: &Subst, scope: Scope, m: &Match, pushed: &[SlotName]) -> Option<ScanPattern> {
    let id_slot = |n: SlotName| -> Option<Option<Id>> {
        if !pushed.contains(&n) {
            return Some(None);
        }
        match slot_get(s, slot_of(m, n)) {
            Some(Term::Ref(x)) => Some(Some(*x)),
            _ => None,
        }
    };
    let ty = id_slot(SlotName::Type)?;
    Some(ScanPattern {
        shape: m.shape,
        home: id_slot(SlotName::Home)?,
        ty: ty.map(|t| if m.with_subtypes { TyFilter::WithSubtypes(t) } else { TyFilter::Exact(t) }),
        subject: id_slot(SlotName::Subject)?,
        object: if pushed.contains(&SlotName::Object) { Some(slot_get(s, &m.object)?.clone()) } else { None },
        member_of: match scope {
            Scope::Ctx(x) => Some(x),
            Scope::All => None,
        },
    })
}

impl<'p, 'v> Machine<'p, 'v> {
    fn new(ctx: &mut Ctx<'v>, steps: &'p [Step], sigma: Subst) -> Result<Self, Outcome> {
        let mut m = Machine { steps, stack: Vec::new() };
        let f = m.open(ctx, 0, sigma)?;
        m.stack.push(f);
        Ok(m)
    }

    /// The frame of step `depth` under `sigma`: a lookup, or one scan with
    /// every slot the plan pushed, so the store's index bound holds per probe.
    // @tg: implements:: [[openspec:query#Index nested-loop bound]]
    fn open(&self, ctx: &mut Ctx<'v>, depth: usize, sigma: Subst) -> Result<Frame<'v>, Outcome> {
        let Some(step) = self.steps.get(depth) else {
            return Ok(Frame { depth, scope: None, src: Source::Once(Some(sigma.clone())), sigma });
        };
        let (scope, src) = match step {
            Step::Match { m, access, .. } => {
                let scope = resolve(&sigma, ctx.scope, &m.scope);
                let src = match (scope, access) {
                    (None, _) => Source::Lookup(None),
                    (Some(_), Access::Lookup) => match slot_get(&sigma, &m.id) {
                        Some(Term::Ref(x)) => Source::Lookup(ctx.view.get(*x).map_err(Outcome::Failed)?),
                        _ => Source::Lookup(None),
                    },
                    (Some(sc), Access::Scan(pushed)) => match scan_pattern(&sigma, sc, m, pushed) {
                        Some(p) => Source::Scan(ctx.view.scan(&p)),
                        None => Source::Lookup(None),
                    },
                };
                (scope, src)
            }
            Step::Cmp { op, a, b, .. } => (None, Source::Once(cmp_step(&sigma, *op, a, b))),
            // @tg: implements:: [[openspec:query#Negation is scoped absence]]
            Step::Not { locals, steps, .. } => {
                let cleared: Subst = sigma.iter().filter(|(v, _)| !locals.contains(v)).cloned().collect();
                let mut probe = Machine::new(ctx, steps, cleared)?;
                let witness = probe.next_solution(ctx)?.is_some();
                (None, Source::Once((!witness).then(|| sigma.clone())))
            }
        };
        Ok(Frame { depth, sigma, scope, src })
    }

    /// The checks a scan's pattern did not make (`matchesEl`): for a lookup,
    /// the scope and the closure; for a scan without the type pushed, the closure.
    fn residual(&self, ctx: &mut Ctx<'v>, f: &Frame<'v>, e: &Element) -> Result<Option<Subst>, Outcome> {
        let Some(Step::Match { m, access, .. }) = self.steps.get(f.depth) else {
            return Ok(None);
        };
        let Some(s) = bind_match(&f.sigma, m, e) else {
            return Ok(None);
        };
        let lookup = *access == Access::Lookup;
        let type_pushed = matches!(access, Access::Scan(p) if p.contains(&SlotName::Type));
        if m.with_subtypes && (lookup || !type_pushed) {
            let Some(Term::Ref(t)) = slot_get(&s, &m.ty).cloned() else {
                return Ok(None);
            };
            if !ctx.closure(t)?.contains(&e.ty) {
                return Ok(None);
            }
        }
        if lookup {
            if let Some(Scope::Ctx(x)) = f.scope {
                if !ctx.member(x, e)? {
                    return Ok(None);
                }
            }
        }
        Ok(Some(s))
    }

    /// The next substitution of the steps, or `None` when there is none.
    fn next_solution(&mut self, ctx: &mut Ctx<'v>) -> Result<Option<Subst>, Outcome> {
        loop {
            let Some(top) = self.stack.last_mut() else {
                return Ok(None);
            };
            if top.depth == self.steps.len() {
                let f = self.stack.pop();
                if let Some(Frame { src: Source::Once(Some(s)), .. }) = f {
                    return Ok(Some(s));
                }
                continue;
            }
            let candidate: Option<Element> = match &mut top.src {
                Source::Scan(it) => match it.next() {
                    None => None,
                    Some(Err(e)) => return Err(Outcome::Failed(e)),
                    Some(Ok(e)) => Some(e),
                },
                Source::Lookup(opt) => opt.take(),
                Source::Once(opt) => match opt.take() {
                    None => {
                        self.stack.pop();
                        continue;
                    }
                    Some(s) => {
                        let d = top.depth + 1;
                        let f = self.open(ctx, d, s)?;
                        self.stack.push(f);
                        continue;
                    }
                },
            };
            let Some(e) = candidate else {
                self.stack.pop();
                continue;
            };
            ctx.receive()?;
            let Some(top) = self.stack.last() else { continue };
            if let Some(s) = self.residual(ctx, top, &e)? {
                let d = top.depth + 1;
                let f = self.open(ctx, d, s)?;
                self.stack.push(f);
            }
        }
    }
}

/* ---------- runs ---------- */

/// A run of a plan over one view: an iterator of Answers, then an [`Outcome`].
// @tg: implements:: [[openspec:query#Executor streams answers]]
// @tg: implements:: [[openspec:query#Run outcomes]]
// @tg: implements:: [[openspec:query#Outcome precedence]]
// @tg: implements:: [[openspec:query#Store faults end runs]]
// @tg: implements:: [[openspec:query#Answers are sets]]
// @tg: implements:: [[openspec:query#Match semantics]]
// @tg: implements:: [[openspec:query#Match field equality]]
// @tg: implements:: [[openspec:query#Members in a scope]]
// @tg: implements:: [[openspec:query#Scope terms]]
// @tg: implements:: [[openspec:query#Query time]]
pub struct Run<'p, 'v> {
    plan: &'p Plan,
    ctx: Ctx<'v>,
    main: Option<Machine<'p, 'v>>,
    seen: HashSet<Answer>,
    returned: u64,
    outcome: Option<Outcome>,
}

impl Run<'_, '_> {
    /// How the run ended; `None` while it may still return an Answer.
    pub fn outcome(&self) -> Option<&Outcome> {
        self.outcome.as_ref()
    }

    /// The versions received from the view so far, negation probes included.
    pub fn received(&self) -> u64 {
        self.ctx.received
    }

    fn end(&mut self, o: Outcome) -> Option<Answer> {
        self.outcome = Some(o);
        self.main = None;
        None
    }
}

impl Iterator for Run<'_, '_> {
    type Item = Answer;
    fn next(&mut self) -> Option<Answer> {
        if self.outcome.is_some() {
            return None;
        }
        if self.ctx.opts.answer_limit == Some(self.returned) {
            let o = self.ctx.interrupt().unwrap_or(Outcome::Truncated);
            return self.end(o);
        }
        if self.main.is_none() {
            match Machine::new(&mut self.ctx, &self.plan.steps, Vec::new()) {
                Ok(m) => self.main = Some(m),
                Err(o) => return self.end(o),
            }
        }
        loop {
            let m = self.main.as_mut()?;
            match m.next_solution(&mut self.ctx) {
                Err(o) => return self.end(o),
                Ok(None) => return self.end(Outcome::Complete),
                Ok(Some(s)) => {
                    let Some(a) = restrict(&s, &self.plan.answer) else { continue };
                    if self.seen.contains(&a) {
                        continue;
                    }
                    if let Some(o) = self.ctx.interrupt() {
                        return self.end(o);
                    }
                    self.seen.insert(a.clone());
                    self.returned += 1;
                    return Some(a);
                }
            }
        }
    }
}

/// Runs plans.
pub struct Executor;

impl Executor {
    /// Run `plan` over `view`, the run's one view, in `scope`.
    pub fn run<'p, 'v>(plan: &'p Plan, view: &'v dyn ReadView, scope: Scope, opts: RunOptions) -> Run<'p, 'v> {
        Run {
            plan,
            ctx: Ctx { view, scope, received: 0, opts, closures: HashMap::new() },
            main: None,
            seen: HashSet::new(),
            returned: 0,
            outcome: None,
        }
    }
}
