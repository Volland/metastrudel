//! The reasoning interface of change `add-reasoning` (design D4, D5, D10 and
//! D13): the [`Reasoner`] trait both engines implement, the [`Typer`] that
//! computes the builtin `of`, the [`CallHandler`] the lean-elpi reasoner calls
//! back through, rule bases, budgets, cancellation, solutions, errors and the
//! router's routes and notes.
//!
//! The submodules mirror the Bool functions of `lean/Metastrudel/Datalog.lean`
//! and `lean/Metastrudel/Datalog/Route.lean` (the Lean source is normative,
//! ADR 0027): [`fragment`] (`lower`, ordered safety and the fragment reason),
//! [`stratify`] (the dependency graph, SCCs, strata and negative cycles),
//! [`route`] (routes, router notes and the External-under-negation check) and
//! [`rulebase`] (rule-base collection through [`crate::query::Codec`]).
//!
//! The reasoning crates depend on this module only, never on a store, a query
//! crate or each other ([[tg.md/adr/0015-two-reasoning-engines]]).

pub mod fragment;
pub mod route;
pub mod rulebase;
pub mod stratify;

pub use crate::query::engine::Outcome;
pub use fragment::FragmentReason;
pub use route::{Note, Route};
pub use rulebase::{rule_base, rule_base_with, CollectFailure, RClause, RuleBase, Skipped, SUPPLIED};

use crate::query::engine::Slot;
use crate::query::{Clause, Goal as DGoal, Term as DTerm};
use crate::store::{ReadView, StoreError};
use crate::types::{Id, Scope, Term};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::Instant;

/* ---------- goals ---------- */

/// The head of the root clause that [`Goal::clause`] builds; not a predicate.
pub const GOAL_HEAD: Id = Id(0);

/// One Call: a predicate and its arguments, each a variable, a Term or `_`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Goal {
    pub pred: Id,
    pub args: Vec<Slot>,
}

impl Goal {
    /// The root clause of the goal, `goal Vs :- pred args.`: its head holds
    /// the goal's variables in order of first occurrence, and each `_` becomes
    /// a fresh variable. This is the `goal` a rule base is collected from.
    pub fn clause(&self) -> Clause {
        let mut next = self
            .args
            .iter()
            .filter_map(Slot::var)
            .max()
            .map_or(0, |v| v + 1);
        let mut head: Vec<u32> = Vec::new();
        let args = self
            .args
            .iter()
            .map(|a| match a {
                Slot::Var(v) => {
                    if !head.contains(v) {
                        head.push(*v);
                    }
                    DTerm::Var(*v)
                }
                Slot::Term(Term::Ref(x)) => DTerm::Const(*x),
                Slot::Term(Term::Val(v)) => DTerm::Val(v.clone()),
                Slot::Any => {
                    next += 1;
                    DTerm::Var(next - 1)
                }
            })
            .collect();
        Clause {
            pred: GOAL_HEAD,
            args: head.into_iter().map(DTerm::Var).collect(),
            body: vec![DGoal::Call(self.pred, args)],
        }
    }
}

/* ---------- budgets and cancellation (design D10, ADR 0074) ---------- */

/// The default step limit of a solve.
pub const DEFAULT_STEPS: u64 = 1_000_000;
/// The default version limit of a solve.
pub const DEFAULT_VERSIONS: u64 = 10_000_000;
/// The default lean-elpi slice size. Reasoner configuration, not part of a [`Budget`].
pub const DEFAULT_SLICE: u64 = 10_000;
/// A Datalog solve checks the deadline and the token at least this often, in steps.
pub const CHECK_EVERY_STEPS: u64 = 4_096;
/// A Datalog solve checks the deadline and the token at least this often, in versions received.
pub const CHECK_EVERY_VERSIONS: u64 = 1_024;

/// The limits of one solve: no slice size and no token (those are reasoner
/// configuration and a separate argument).
// @tg: implements:: [[openspec:reasoning#Budgets]]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Budget {
    pub steps: u64,
    pub deadline: Option<Instant>,
    pub max_answers: Option<u64>,
    pub max_versions: u64,
}

impl Default for Budget {
    /// 1,000,000 steps, no deadline, no answer limit, 10,000,000 versions.
    fn default() -> Self {
        Budget {
            steps: DEFAULT_STEPS,
            deadline: None,
            max_answers: None,
            max_versions: DEFAULT_VERSIONS,
        }
    }
}

/// A [`Budget`] with the counters of steps used and versions received,
/// shared by reference: a nested Call, or a Call's solve inside a query run,
/// draws on the enclosing meter.
#[derive(Debug)]
pub struct BudgetMeter {
    budget: Budget,
    steps: AtomicU64,
    versions: AtomicU64,
}

/// Charge `n` units against `limit`, all or none; never past the limit.
fn charge(c: &AtomicU64, limit: u64, n: u64) -> bool {
    c.fetch_update(Ordering::AcqRel, Ordering::Acquire, |u| {
        u.checked_add(n).filter(|&m| m <= limit)
    })
    .is_ok()
}

impl BudgetMeter {
    pub fn new(budget: Budget) -> BudgetMeter {
        BudgetMeter {
            budget,
            steps: AtomicU64::new(0),
            versions: AtomicU64::new(0),
        }
    }

    pub fn budget(&self) -> &Budget {
        &self.budget
    }

    pub fn steps_used(&self) -> u64 {
        self.steps.load(Ordering::Acquire)
    }

    pub fn versions_used(&self) -> u64 {
        self.versions.load(Ordering::Acquire)
    }

    /// The steps left before the limit.
    pub fn steps_left(&self) -> u64 {
        self.budget.steps.saturating_sub(self.steps_used())
    }

    /// Take `n` steps if they fit under the limit; otherwise take none and
    /// return false (the solve is exhausted: it never steps past its limit).
    pub fn try_steps(&self, n: u64) -> bool {
        charge(&self.steps, self.budget.steps, n)
    }

    /// Receive `n` versions if they fit under the version limit; otherwise
    /// receive none and return false.
    pub fn try_versions(&self, n: u64) -> bool {
        charge(&self.versions, self.budget.max_versions, n)
    }

    /// The deadline has passed at `now` (the core reads no clock: the caller passes it).
    pub fn expired(&self, now: Instant) -> bool {
        self.budget.deadline.is_some_and(|d| now >= d)
    }

    /// `n` answers reach the answer limit.
    pub fn answers_full(&self, n: u64) -> bool {
        self.budget.max_answers.is_some_and(|m| n >= m)
    }
}

impl Default for BudgetMeter {
    fn default() -> Self {
        BudgetMeter::new(Budget::default())
    }
}

/// A cancellation token: the `Arc<AtomicBool>` that M3's `RunOptions::cancel`
/// carries, so a run and its solves share one flag.
#[derive(Clone, Debug, Default)]
pub struct CancelToken(Arc<AtomicBool>);

impl CancelToken {
    pub fn new() -> CancelToken {
        CancelToken::default()
    }

    /// A token on an existing flag (a run's `RunOptions::cancel`).
    pub fn from_flag(flag: Arc<AtomicBool>) -> CancelToken {
        CancelToken(flag)
    }

    /// The shared flag.
    pub fn flag(&self) -> &Arc<AtomicBool> {
        &self.0
    }

    pub fn cancel(&self) {
        self.0.store(true, Ordering::Release)
    }

    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }
}

/* ---------- solutions and errors ---------- */

/// What a solve returns: each answer once (in no specified order), the
/// outcome, the steps used, and the router's routes and notes.
// @tg: implements:: [[openspec:reasoning#Answers are sets]] {confidence: partial}
// @tg: implements:: [[openspec:reasoning#Solve outcomes]] {confidence: partial}
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Solutions {
    pub answers: Vec<Vec<Term>>,
    pub outcome: Outcome,
    pub steps_used: u64,
    pub notes: Vec<Note>,
    pub routes: Vec<(Vec<Id>, Route)>,
}

/// The closed list of reasoning errors. A store fault is not one: it ends the
/// solve with [`Outcome::Failed`].
// @tg: implements:: [[openspec:reasoning#Reasoning errors]]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ReasonError {
    /// A Call names an element with no visible clause.
    UnknownPredicate(Id),
    /// The argument count differs from the predicate's.
    Arity { pred: Id, expected: usize, got: usize },
    /// An answer of `pred` with an unbound variable.
    NonGroundAnswer(Id),
    /// A scoped goal reached on lean-elpi with its scope unbound, in a clause of `pred`.
    ScopeUnbound(Id),
    /// A `not` in a clause of `pred` (or the goal) reaches an `of` of `ty`,
    /// which has an External refinement.
    ExternalUnderNegation { pred: Id, ty: Id },
    /// A lean-elpi error, or a stored clause that does not decode (the codec
    /// error code and the clause id are in the message).
    Engine(String),
    /// A host predicate failed or panicked.
    Host(String),
    /// The Lean runtime failed.
    Runtime(String),
}

impl ReasonError {
    /// The kebab-case name of the error kind.
    pub fn kind(&self) -> &'static str {
        match self {
            ReasonError::UnknownPredicate(_) => "unknown-predicate",
            ReasonError::Arity { .. } => "arity",
            ReasonError::NonGroundAnswer(_) => "non-ground-answer",
            ReasonError::ScopeUnbound(_) => "scope-unbound",
            ReasonError::ExternalUnderNegation { .. } => "external-under-negation",
            ReasonError::Engine(_) => "engine",
            ReasonError::Host(_) => "host",
            ReasonError::Runtime(_) => "runtime",
        }
    }
}

impl std::fmt::Display for ReasonError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ReasonError::UnknownPredicate(p)
            | ReasonError::NonGroundAnswer(p)
            | ReasonError::ScopeUnbound(p) => write!(f, "{}: {p:?}", self.kind()),
            ReasonError::Arity { pred, expected, got } => {
                write!(f, "arity: {pred:?} takes {expected} arguments, got {got}")
            }
            ReasonError::ExternalUnderNegation { pred, ty } => {
                write!(f, "external-under-negation: {pred:?} negates `of` of {ty:?}")
            }
            ReasonError::Engine(m) | ReasonError::Host(m) | ReasonError::Runtime(m) => {
                write!(f, "{}: {m}", self.kind())
            }
        }
    }
}
impl std::error::Error for ReasonError {}

/* ---------- the reasoner ---------- */

/// How a reasoner treats negation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Negation {
    /// Stratified negation (the Datalog engine).
    Stratified,
    /// Negation as failure (lean-elpi).
    AsFailure,
}

/// What a reasoner can run.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Caps {
    pub route: Route,
    pub negation: Negation,
    pub hypothetical: bool,
    pub higher_order: bool,
}

/// A reasoner: one of the two engines, or the router over both. Stored facts
/// are read only through `view`; the view is `Sync` because lean-elpi's host
/// predicates call it from a Lean worker thread (design D8).
// @tg: implements:: [[openspec:reasoning#Reasoner interface]]
// @tg: implements:: [[openspec:reasoning#Exactly two engines]] {confidence: partial}
pub trait Reasoner: Send + Sync {
    fn capabilities(&self) -> Caps;
    fn solve(
        &self,
        rules: &RuleBase,
        goal: &Goal,
        scope: Scope,
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Solutions, ReasonError>;
}

/// Why a nested Call produced no relation. Never an empty `Ok`: a host
/// predicate raises an error on any of these.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CallFailure {
    Exhausted,
    Cancelled,
    Failed(StoreError),
    Error(ReasonError),
}

/// Serves `metastrudel.call` for the lean-elpi reasoner (injected, X-06):
/// the relation of `pred` in `scope`, filtered by the bound arguments.
pub trait CallHandler: Send + Sync {
    fn call(
        &self,
        pred: Id,
        scope: Scope,
        args: &[Option<Term>],
        view: &(dyn ReadView + Sync),
        budget: &BudgetMeter,
        cancel: &CancelToken,
    ) -> Result<Vec<Vec<Term>>, CallFailure>;
}

/* ---------- typing (design D13) ---------- */

/// The External judgment passed to M1's `typed` (the core cannot name
/// `metastrudel-types`' `Obligation`, so it is a plain choice).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ExtJudgment {
    /// No External predicate holds: `of`'s judgment, always (ADR 0071).
    HoldsNone,
    /// Every External predicate holds: the FastChecker's, with deferral.
    HoldsAll,
}

/// M1's derived typing over a read view: `ctx ⊢ t : ty`, External predicates
/// judged by `ext`. Implemented by `metastrudel-types`; a store fault is an
/// `Err`, never `false`.
// @tg: implements:: [[openspec:reasoning#Typing predicate evaluation]] {confidence: partial}
// @tg: implements:: [[openspec:reasoning#Typer takes an explicit External judgment]] {confidence: partial}
pub trait Typer: Send + Sync {
    /// A solve starts: forget what was read for another one. An implementation
    /// that keeps Elements of a view between calls must drop them here, since a
    /// later view may stand at the address of one that is gone.
    fn begin_solve(&self) {}

    fn typed(
        &self,
        view: &(dyn ReadView + Sync),
        ctx: Id,
        t: &Term,
        ty: Id,
        ext: ExtJudgment,
    ) -> Result<bool, StoreError>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::PostDeltaView;

    fn read_view_sync<T: ReadView + Sync + ?Sized>() {}

    // The view bound of `solve`: the kernel's post-delta view meets it (the
    // in-memory store's view is checked in `metastrudel-store-mem`).
    #[test]
    fn post_delta_view_is_a_sync_read_view() {
        read_view_sync::<PostDeltaView<'static>>();
        read_view_sync::<dyn ReadView + Sync>();
    }

    // @tg: verifies:: [[openspec:reasoning#Budgets#Default budget]] {level: unit}
    #[test]
    fn default_budget() {
        let b = Budget::default();
        assert_eq!((b.steps, b.max_versions), (1_000_000, 10_000_000));
        assert_eq!((b.deadline, b.max_answers), (None, None));
    }

    // kills `BudgetMeter::steps_left` → 0: the steps left count down from the limit
    #[test]
    fn steps_left_counts_down() {
        let m = BudgetMeter::new(Budget { steps: 10, ..Budget::default() });
        assert_eq!(m.steps_left(), 10);
        assert!(m.try_steps(7));
        assert_eq!(m.steps_left(), 3);
    }

    // kills `CancelToken::flag` → a fresh flag: the token shares its flag with its clones and its source
    #[test]
    fn cancel_token_shares_its_flag() {
        let flag = Arc::new(AtomicBool::new(false));
        let t = CancelToken::from_flag(flag.clone());
        assert!(Arc::ptr_eq(t.flag(), &flag));
        assert!(Arc::ptr_eq(t.clone().flag(), &flag));
        t.cancel();
        assert!(flag.load(Ordering::Acquire) && t.is_cancelled());
    }

    #[test]
    fn meter_never_steps_past_the_limit() {
        let m = BudgetMeter::new(Budget { steps: 10, max_versions: 3, ..Budget::default() });
        assert!(m.try_steps(7));
        assert!(!m.try_steps(4));
        assert_eq!(m.steps_used(), 7);
        assert!(m.try_steps(3));
        assert!(!m.try_steps(1));
        assert_eq!((m.steps_used(), m.steps_left()), (10, 0));
        assert!(m.try_versions(3) && !m.try_versions(1));
        assert_eq!(m.versions_used(), 3);
        let now = Instant::now();
        assert!(!m.expired(now));
        let d = BudgetMeter::new(Budget { deadline: Some(now), max_answers: Some(2), ..Budget::default() });
        assert!(d.expired(now) && d.answers_full(2) && !d.answers_full(1));
    }

    #[test]
    fn cancel_token_shares_the_flag() {
        let flag = Arc::new(AtomicBool::new(false));
        let t = CancelToken::from_flag(flag.clone());
        let u = t.clone();
        assert!(!t.is_cancelled());
        u.cancel();
        assert!(t.is_cancelled() && flag.load(Ordering::Acquire));
    }

    #[test]
    fn outcome_precedence() {
        use Outcome::*;
        let f = Failed(StoreError::Poisoned);
        let order = [f.clone(), Cancelled, Exhausted, Truncated, Complete];
        for (i, a) in order.iter().enumerate() {
            for (j, b) in order.iter().enumerate() {
                let w = a.clone().compose(b.clone());
                assert_eq!(w, order[i.min(j)].clone());
            }
        }
    }

    #[test]
    fn error_kinds_are_the_closed_list() {
        let es = [
            ReasonError::UnknownPredicate(Id(1)),
            ReasonError::Arity { pred: Id(1), expected: 1, got: 2 },
            ReasonError::NonGroundAnswer(Id(1)),
            ReasonError::ScopeUnbound(Id(1)),
            ReasonError::ExternalUnderNegation { pred: Id(1), ty: Id(2) },
            ReasonError::Engine(String::new()),
            ReasonError::Host(String::new()),
            ReasonError::Runtime(String::new()),
        ];
        let ks: Vec<&str> = es.iter().map(ReasonError::kind).collect();
        assert_eq!(
            ks,
            [
                "unknown-predicate",
                "arity",
                "non-ground-answer",
                "scope-unbound",
                "external-under-negation",
                "engine",
                "host",
                "runtime"
            ]
        );
    }

    #[test]
    fn goal_clause_names_its_variables() {
        let g = Goal {
            pred: Id(70202),
            args: vec![Slot::Term(Term::Ref(Id(5))), Slot::Var(3), Slot::Any, Slot::Var(3)],
        };
        let c = g.clause();
        assert_eq!(c.pred, GOAL_HEAD);
        assert_eq!(c.args, vec![DTerm::Var(3)]);
        assert_eq!(
            c.body,
            vec![DGoal::Call(
                Id(70202),
                vec![DTerm::Const(Id(5)), DTerm::Var(3), DTerm::Var(4), DTerm::Var(3)]
            )]
        );
    }
}
