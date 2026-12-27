//! The executor (design D7): pull-based nested loops over one read view,
//! mirroring `Plan.lean`'s `runSteps`. Each Match step is a cursor on a stack;
//! a negation runs its sub-plan to the first witness; Answers are projected
//! and deduplicated. A run ends with one [`Outcome`], with the precedence of
//! [[tg.md/adr/0075-outcomes-compose-and-faults-end-runs]].
//!
//! With a [`Reasoning`] supplied (add-reasoning design D14), a Call step asks
//! the Reasoner for one solve per (Call, scope), with the Call's variables
//! unbound, and joins its answers with the run. Every solve draws on the
//! run's [`BudgetMeter`], which also counts the versions the run receives.

use crate::plan::{slot_of, Access, Plan, SlotName, Step};
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{Answer, CmpOp, EngineError, Match, ScopeRef, Slot, Var};
use metastrudel_core::query::{Clause, Codec, Goal as DGoal, Term as DTerm};
use metastrudel_core::reason::{
    rule_base_with, Budget, BudgetMeter, CancelToken, CollectFailure, Goal as RGoal, RClause, Reasoner, RuleBase, GOAL_HEAD,
};
use metastrudel_core::{Element, Id, ReadView, Scan, ScanPattern, Scope, Shape, StoreError, Term, TyFilter};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Instant;

/// The default version limit of a run (spec `Default run limits`).
pub const DEFAULT_VERSION_LIMIT: u64 = 10_000_000;

/// The default step limit of a run, shared by all the solves of its Calls
/// (spec `Call budgets`).
pub const DEFAULT_STEP_LIMIT: u64 = metastrudel_core::reason::DEFAULT_STEPS;

/// How often, in versions received, a run checks its flag and deadline.
pub const CHECK_EVERY: u64 = 1_024;

/// `extUnderNegHit` over a view, injected because this crate cannot read a
/// Schema (`metastrudel_types::external_under_negation` has this shape): the
/// predicate holding a `not` that reaches an `of` whose type has an External
/// refinement, and that type.
pub type ExtCheck = dyn Fn(&RuleBase, &dyn ReadView) -> Result<Option<(Id, Id)>, StoreError> + Send + Sync;

/// What a run needs to answer Calls: the Reasoner, the codec that collects a
/// Call's rule base from the run's view, and the check that refuses an `of`
/// with an External refinement under a query-level `not` (`None`: not
/// checked). This crate depends on the core only, so all three are injected.
/// `supplied` holds decoded clauses in no view, passed to every Call's solve
/// with the view's rule base (a front-end's Compiled program; empty: none).
#[derive(Clone)]
pub struct Reasoning {
    pub reasoner: Arc<dyn Reasoner>,
    pub codec: Arc<dyn Codec + Send + Sync>,
    pub ext_check: Option<Arc<ExtCheck>>,
    pub supplied: Arc<Vec<RClause>>,
}

impl std::fmt::Debug for Reasoning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Reasoning")
            .field("capabilities", &self.reasoner.capabilities())
            .field("ext_check", &self.ext_check.is_some())
            .field("supplied", &self.supplied.len())
            .finish()
    }
}

/// The limits of a run. Arguments are not an option: the caller instantiates
/// the query before planning (design D4). The step limit bounds the solves
/// of the run's Calls only, together; the version limit counts the versions
/// the run and its solves receive.
#[derive(Clone, Debug)]
pub struct RunOptions {
    pub answer_limit: Option<u64>,
    pub version_limit: Option<u64>,
    pub step_limit: Option<u64>,
    pub deadline: Option<Instant>,
    pub cancel: Arc<AtomicBool>,
    /// The Reasoner and what it needs; `None`: a Call is refused.
    pub reasoning: Option<Reasoning>,
}

impl Default for RunOptions {
    // @tg: implements:: [[openspec:query#Default run limits]]
    fn default() -> Self {
        RunOptions {
            answer_limit: None,
            version_limit: Some(DEFAULT_VERSION_LIMIT),
            step_limit: Some(DEFAULT_STEP_LIMIT),
            deadline: None,
            cancel: Arc::new(AtomicBool::new(false)),
            reasoning: None,
        }
    }
}

impl RunOptions {
    /// The run's budget: its step and version limits (none: no limit) and its
    /// deadline, and no answer limit (a Call's solve has none).
    pub fn budget(&self) -> Budget {
        Budget {
            steps: self.step_limit.unwrap_or(u64::MAX),
            deadline: self.deadline,
            max_answers: None,
            max_versions: self.version_limit.unwrap_or(u64::MAX),
        }
    }
}

/// Why a run stopped before its steps ran out: an outcome, or an error of a
/// Call (a reasoning error, `external-under-negation`, or a Call with no
/// Reasoner to answer it).
#[derive(Debug)]
enum Halt {
    Outcome(Outcome),
    Error(EngineError),
}

impl From<Outcome> for Halt {
    fn from(o: Outcome) -> Halt {
        Halt::Outcome(o)
    }
}

/// How a run ended, and the comparisons of `Eval.lean`: both live in
/// `metastrudel_core::query::engine` since add-reasoning design D5 and D9, so
/// that the reasoners share them while depending on the core only.
pub use metastrudel_core::query::engine::{cmp, Outcome};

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

/// The positions of the answers that hold the same Terms at some argument positions.
type AnswerIndex = HashMap<Vec<Term>, Vec<usize>>;

/// The answers of one solve, each a tuple over the Call's arguments, with an
/// index per set of argument positions a run had bound when it joined them.
struct Solved {
    tuples: Vec<Vec<Term>>,
    /// Every answer has one Term per argument, so columns are argument positions.
    by_argument: bool,
    indexes: RefCell<HashMap<Vec<usize>, AnswerIndex>>,
}

type Relation = Rc<Solved>;

impl Solved {
    /// The joins of `s` with the answers that agree with it, in their order.
    // @tg: implements:: [[decisions#Calls join through an index on their bound arguments]]
    fn joins(&self, s: &Subst, args: &[Slot]) -> Vec<Subst> {
        let (cols, key): (Vec<usize>, Vec<Term>) =
            args.iter().enumerate().filter_map(|(i, a)| slot_get(s, a).map(|t| (i, t.clone()))).unzip();
        if cols.is_empty() || !self.by_argument {
            return self.tuples.iter().filter_map(|t| join(s, args, t)).collect();
        }
        let mut indexes = self.indexes.borrow_mut();
        let ix = indexes.entry(cols).or_insert_with_key(|cols| {
            let mut ix = AnswerIndex::new();
            for (i, t) in self.tuples.iter().enumerate() {
                ix.entry(cols.iter().map(|&c| t[c].clone()).collect()).or_default().push(i);
            }
            ix
        });
        ix.get(&key).into_iter().flatten().filter_map(|&i| join(s, args, &self.tuples[i])).collect()
    }
}

/// What a run shares between its steps and its negation probes: the view
/// (and, for Calls, the same view as `Sync`), the outer scope, the budget
/// meter and limits, the closures walked, and the solves made.
struct Ctx<'v> {
    view: &'v dyn ReadView,
    sync_view: Option<&'v (dyn ReadView + Sync)>,
    scope: Scope,
    meter: BudgetMeter,
    cancel: CancelToken,
    opts: RunOptions,
    closures: HashMap<Id, HashSet<Id>>,
    rules: HashMap<RGoal, Rc<RuleBase>>,
    solved: HashMap<(RGoal, Scope), Relation>,
}

/// The goal of a Call: its predicate and arguments, as written.
fn call_goal(pred: Id, args: &[Slot]) -> RGoal {
    RGoal { pred, args: args.to_vec() }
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

    /// Receive one version: refused beyond the version limit, which the
    /// run's solves draw on too.
    // @tg: implements:: [[openspec:query#Versions received]]
    // @tg: implements:: [[openspec:query#Run budgets]]
    // @tg: implements:: [[openspec:query#Cancellation]]
    fn receive(&mut self) -> Result<(), Outcome> {
        if !self.meter.try_versions(1) {
            return Err(self.interrupt().unwrap_or(Outcome::Exhausted));
        }
        if self.meter.versions_used().is_multiple_of(CHECK_EVERY) {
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

impl<'v> Ctx<'v> {
    /// The Reasoning and the `Sync` view, or the refusal of a Call of `pred`.
    fn reasoning(&self, pred: Id) -> Result<(Reasoning, &'v (dyn ReadView + Sync)), Halt> {
        match (&self.opts.reasoning, self.sync_view) {
            (Some(r), Some(v)) => Ok((r.clone(), v)),
            _ => Err(Halt::Error(EngineError::CallNeedsReasoner(pred))),
        }
    }

    /// The relation of a Call in `scope`: one solve per (Call, scope), with
    /// the Call's variables unbound, drawing on the run's meter and token. A
    /// solve that does not complete ends the run with its outcome, composed
    /// with the run's own; a reasoning error ends it with that error.
    // @tg: implements:: [[openspec:query#Call steps]]
    // @tg: implements:: [[openspec:query#Calls have a scope-indexed interpretation]] {confidence: partial}
    // @tg: implements:: [[openspec:query#Call budgets]]
    // @tg: implements:: [[openspec:query#Run outcomes compose with solve outcomes]]
    // @tg: implements:: [[openspec:query#Calls under negation]]
    // @tg: implements:: [[openspec:query#Runs with a supplied rule base]]
    fn solve(&mut self, pred: Id, args: &[Slot], scope: Scope) -> Result<Relation, Halt> {
        let goal = call_goal(pred, args);
        if let Some(r) = self.solved.get(&(goal.clone(), scope)) {
            return Ok(r.clone());
        }
        let (reasoning, view) = self.reasoning(pred)?;
        let rules = match self.rules.get(&goal) {
            Some(rb) => rb.clone(),
            None => {
                let rb = match rule_base_with(self.view, reasoning.codec.as_ref(), goal.clause(), &reasoning.supplied) {
                    Ok(rb) => Rc::new(rb),
                    Err(CollectFailure::Failed(f)) => return Err(Halt::Outcome(Outcome::Failed(f))),
                    Err(CollectFailure::Error(e)) => return Err(Halt::Error(EngineError::Reason(e))),
                };
                self.rules.insert(goal.clone(), rb.clone());
                rb
            }
        };
        let sol = reasoning
            .reasoner
            .solve(&rules, &goal, scope, view, &self.meter, &self.cancel)
            .map_err(|e| Halt::Error(EngineError::Reason(e)))?;
        if sol.outcome != Outcome::Complete {
            let own = self.interrupt().unwrap_or(Outcome::Complete);
            return Err(Halt::Outcome(own.compose(sol.outcome)));
        }
        let by_argument = sol.answers.iter().all(|t| t.len() == args.len());
        let r: Relation = Rc::new(Solved { tuples: sol.answers, by_argument, indexes: RefCell::default() });
        self.solved.insert((goal, scope), r.clone());
        Ok(r)
    }
}

/// The substitution that joins one answer of a Call's solve with `s`, if
/// they agree. An answer holds one Term per argument; an answer that holds
/// one Term per distinct variable (in order of first occurrence) is read so too.
fn join(s: &Subst, args: &[Slot], tuple: &[Term]) -> Option<Subst> {
    let mut s = s.clone();
    if tuple.len() == args.len() {
        return args.iter().zip(tuple).all(|(a, t)| bind_slot(&mut s, a, t)).then_some(s);
    }
    let mut vars: Vec<Var> = Vec::new();
    args.iter().filter_map(Slot::var).for_each(|v| {
        if !vars.contains(&v) {
            vars.push(v)
        }
    });
    (vars.len() == tuple.len() && vars.iter().zip(tuple).all(|(v, t)| bind_slot(&mut s, &Slot::Var(*v), t)))
        .then_some(s)
}

/// The clause `extUnderNegHit` reads for a plan: one `not` per negation step
/// that holds Calls, with those Calls (scopes dropped, `_` a fresh variable).
/// `None` when no negation holds a Call.
fn negated_calls(plan: &Plan) -> Option<Clause> {
    let mut next = 0u32;
    fn vars(steps: &[Step], next: &mut u32) {
        for st in steps {
            match st {
                Step::Call { args, .. } => args.iter().filter_map(Slot::var).for_each(|v| *next = (*next).max(v + 1)),
                Step::Not { steps, .. } => vars(steps, next),
                _ => {}
            }
        }
    }
    vars(&plan.steps, &mut next);
    fn goals(steps: &[Step], neg: bool, next: &mut u32, out: &mut Vec<DGoal>) {
        for st in steps {
            match st {
                Step::Call { pred, args, .. } if neg => {
                    let a = args
                        .iter()
                        .map(|s| match s {
                            Slot::Var(v) => DTerm::Var(*v),
                            Slot::Term(Term::Ref(x)) => DTerm::Const(*x),
                            Slot::Term(Term::Val(v)) => DTerm::Val(v.clone()),
                            Slot::Any => {
                                *next += 1;
                                DTerm::Var(*next - 1)
                            }
                        })
                        .collect();
                    out.push(DGoal::Call(*pred, a));
                }
                Step::Not { steps, .. } => {
                    let mut body = Vec::new();
                    goals(steps, true, next, &mut body);
                    if !body.is_empty() {
                        out.push(DGoal::Not(body));
                    }
                }
                _ => {}
            }
        }
    }
    let mut body = Vec::new();
    goals(&plan.steps, false, &mut next, &mut body);
    (!body.is_empty()).then_some(Clause { pred: GOAL_HEAD, args: vec![], body })
}

/// The first Call of a plan, if any.
fn first_call(steps: &[Step]) -> Option<Id> {
    steps.iter().find_map(|st| match st {
        Step::Call { pred, .. } => Some(*pred),
        Step::Not { steps, .. } => first_call(steps),
        _ => None,
    })
}

/* ---------- the cursor stack ---------- */

/// Where a step's candidates come from.
enum Source<'v> {
    Scan(Scan<'v>),
    Lookup(Option<Element>),
    /// A comparison's or negation's result, or a solution (at the end of the steps).
    Once(Option<Subst>),
    /// The joins of a Call step.
    Many(std::vec::IntoIter<Subst>),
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
    fn new(ctx: &mut Ctx<'v>, steps: &'p [Step], sigma: Subst) -> Result<Self, Halt> {
        let mut m = Machine { steps, stack: Vec::new() };
        let f = m.open(ctx, 0, sigma)?;
        m.stack.push(f);
        Ok(m)
    }

    /// The frame of step `depth` under `sigma`: a lookup, or one scan with
    /// every slot the plan pushed, so the store's index bound holds per probe.
    // @tg: implements:: [[openspec:query#Index nested-loop bound]]
    fn open(&self, ctx: &mut Ctx<'v>, depth: usize, sigma: Subst) -> Result<Frame<'v>, Halt> {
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
            Step::Call { pred, args, scope, .. } => match resolve(&sigma, ctx.scope, scope) {
                None => (None, Source::Lookup(None)),
                Some(sc) => {
                    let rel = ctx.solve(*pred, args, sc)?;
                    let joins = rel.joins(&sigma, args);
                    (None, Source::Many(joins.into_iter()))
                }
            },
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
    fn next_solution(&mut self, ctx: &mut Ctx<'v>) -> Result<Option<Subst>, Halt> {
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
                    Some(Err(e)) => return Err(Outcome::Failed(e).into()),
                    Some(Ok(e)) => Some(e),
                },
                Source::Lookup(opt) => opt.take(),
                Source::Many(it) => match it.next() {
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
    error: Option<EngineError>,
}

impl Run<'_, '_> {
    /// How the run ended; `None` while it may still return an Answer, and
    /// when an error ended it ([`Run::error`]).
    pub fn outcome(&self) -> Option<&Outcome> {
        self.outcome.as_ref()
    }

    /// The error that ended the run, if one did: a Call's reasoning error,
    /// `external-under-negation`, or `call-needs-reasoner` for a plan with a
    /// Call run without a Reasoner.
    pub fn error(&self) -> Option<&EngineError> {
        self.error.as_ref()
    }

    /// The versions received so far, by the run (negation probes included)
    /// and by the solves of its Calls.
    pub fn received(&self) -> u64 {
        self.ctx.meter.versions_used()
    }

    /// The steps the solves of the run's Calls took so far.
    pub fn steps_used(&self) -> u64 {
        self.ctx.meter.steps_used()
    }

    /// The solves made so far: one per (Call, scope) that completed.
    pub fn solves(&self) -> usize {
        self.ctx.solved.len()
    }

    fn end(&mut self, o: Outcome) -> Option<Answer> {
        self.outcome = Some(o);
        self.main = None;
        None
    }

    fn halt(&mut self, h: Halt) -> Option<Answer> {
        match h {
            Halt::Outcome(o) => self.end(o),
            Halt::Error(e) => {
                self.error = Some(e);
                self.main = None;
                None
            }
        }
    }

    /// Before the first Answer: refuse a query-level `not` that reaches an
    /// `of` with an External refinement in the view.
    // @tg: implements:: [[openspec:query#External typing under query negation is refused]]
    fn check_negated_calls(&mut self) -> Result<(), Halt> {
        let Some(goal) = negated_calls(self.plan) else { return Ok(()) };
        let pred = first_call(&self.plan.steps).unwrap_or(GOAL_HEAD);
        let (reasoning, _) = self.ctx.reasoning(pred)?;
        let Some(check) = reasoning.ext_check else { return Ok(()) };
        let rb = match rule_base_with(self.ctx.view, reasoning.codec.as_ref(), goal, &reasoning.supplied) {
            Ok(rb) => rb,
            Err(CollectFailure::Failed(f)) => return Err(Halt::Outcome(Outcome::Failed(f))),
            Err(CollectFailure::Error(e)) => return Err(Halt::Error(EngineError::Reason(e))),
        };
        match check(&rb, self.ctx.view) {
            Ok(Some((_, ty))) => Err(Halt::Error(EngineError::ExternalUnderNegation(ty))),
            Ok(None) => Ok(()),
            Err(f) => Err(Halt::Outcome(Outcome::Failed(f))),
        }
    }
}

impl Iterator for Run<'_, '_> {
    type Item = Answer;
    fn next(&mut self) -> Option<Answer> {
        if self.outcome.is_some() || self.error.is_some() {
            return None;
        }
        if self.ctx.opts.answer_limit == Some(self.returned) {
            let o = self.ctx.interrupt().unwrap_or(Outcome::Truncated);
            return self.end(o);
        }
        if self.main.is_none() {
            if self.returned == 0 {
                if let Err(h) = self.check_negated_calls() {
                    return self.halt(h);
                }
            }
            match Machine::new(&mut self.ctx, &self.plan.steps, Vec::new()) {
                Ok(m) => self.main = Some(m),
                Err(h) => return self.halt(h),
            }
        }
        loop {
            let m = self.main.as_mut()?;
            match m.next_solution(&mut self.ctx) {
                Err(h) => return self.halt(h),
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
    /// Run `plan` over `view`, the run's one view, in `scope`. A Call step
    /// needs a `Sync` view ([`Executor::run_with_calls`]): here it ends the
    /// run with `call-needs-reasoner`.
    pub fn run<'p, 'v>(plan: &'p Plan, view: &'v dyn ReadView, scope: Scope, opts: RunOptions) -> Run<'p, 'v> {
        Self::start(plan, view, None, scope, opts)
    }

    /// Run `plan` over `view` in `scope`, answering its Calls with the
    /// Reasoner of `opts.reasoning` over the same view.
    pub fn run_with_calls<'p, 'v>(
        plan: &'p Plan,
        view: &'v (dyn ReadView + Sync),
        scope: Scope,
        opts: RunOptions,
    ) -> Run<'p, 'v> {
        Self::start(plan, view, Some(view), scope, opts)
    }

    fn start<'p, 'v>(
        plan: &'p Plan,
        view: &'v dyn ReadView,
        sync_view: Option<&'v (dyn ReadView + Sync)>,
        scope: Scope,
        opts: RunOptions,
    ) -> Run<'p, 'v> {
        let ctx = Ctx {
            view,
            sync_view,
            scope,
            meter: BudgetMeter::new(opts.budget()),
            cancel: CancelToken::from_flag(opts.cancel.clone()),
            opts,
            closures: HashMap::new(),
            rules: HashMap::new(),
            solved: HashMap::new(),
        };
        Run { plan, ctx, main: None, seen: HashSet::new(), returned: 0, outcome: None, error: None }
    }
}
