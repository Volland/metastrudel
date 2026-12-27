//! The semi-naive, demand-driven evaluation of one solve (design D6), over
//! the IR of `metastrudel_core::reason::fragment`. It mirrors `tp`, `evalLit`,
//! `matchEl`, `cmpLit`, `evalOf` and `answers` of
//! `lean/Metastrudel/Datalog/Semantics.lean`, with the relation of each
//! (predicate, scope) pair computed at most once per solve.
//!
//! Evaluation is driven by demand at run time: a pair is evaluated when a
//! Call, or a Call inside `M |- G`, reads it. A pair of a lower SCC is
//! evaluated to completion before it is read; the pairs of one SCC demanded
//! while it runs join that SCC's fixpoint. The pairs read are a subset of
//! Lean's `demanded`, and on each of them the relation is the perfect
//! model's (`answers_demand`).

use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::{cmp, CmpOp};
use metastrudel_core::reason::fragment::{lits_vars, DClause, DMatch, DTerm, Lit};
use metastrudel_core::reason::{BudgetMeter, CancelToken, ExtJudgment, Typer, CHECK_EVERY_STEPS, CHECK_EVERY_VERSIONS};
use metastrudel_core::query::Shape as QShape;
use metastrudel_core::{Element, Id, ReadView, ScanPattern, Scope, Shape, StoreError, Term, TyFilter};
use metastrudel_core::query::engine::builtin;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::Instant;

/// One relation: a (predicate, scope) pair.
pub type Pair = (Id, Scope);

/// Why evaluation stopped before its end.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Stop {
    Exhausted,
    Cancelled,
    Failed(StoreError),
}

type Res = Result<bool, Stop>;

/// A substitution: one slot per variable of the clause.
type Subst = Vec<Option<Term>>;

/* ---------- relations ---------- */

/// Relations with fewer tuples are read whole: an index would cost more.
const INDEX_FROM: usize = 16;

/// The positions of the tuples that hold the same Terms in some columns.
type Index = HashMap<Vec<Term>, Rc<Vec<usize>>>;

/// A relation: its tuples in insertion order, and the same as a set.
#[derive(Default, Debug)]
pub struct Rel {
    pub tuples: Vec<Vec<Term>>,
    set: HashSet<Vec<Term>>,
    /// An index per arity and set of bound columns that a Call asked for,
    /// made on first use and kept up to date by `insert`.
    indexes: RefCell<HashMap<(usize, Vec<usize>), Index>>,
}

/// The Terms of `t` in the columns `cols`.
fn project(t: &[Term], cols: &[usize]) -> Vec<Term> {
    cols.iter().map(|&c| t[c].clone()).collect()
}

impl Rel {
    fn insert(&mut self, t: Vec<Term>) -> bool {
        if self.set.contains(&t) {
            return false;
        }
        self.set.insert(t.clone());
        for ((arity, cols), ix) in self.indexes.get_mut() {
            if *arity == t.len() {
                Rc::make_mut(ix.entry(project(&t, cols)).or_default()).push(self.tuples.len());
            }
        }
        self.tuples.push(t);
        true
    }

    /// The positions, ascending, of the tuples that agree with the bound
    /// arguments of a Call; `None`: every tuple is a candidate. The caller
    /// still binds each tuple, which checks repeated variables.
    // @tg: implements:: [[decisions#Calls join through an index on their bound arguments]]
    fn candidates(&self, s: Scope, args: &[DTerm], sg: &Subst) -> Option<Rc<Vec<usize>>> {
        if self.tuples.len() < INDEX_FROM {
            return None;
        }
        let (cols, key): (Vec<usize>, Vec<Term>) =
            args.iter().enumerate().filter_map(|(i, a)| get(s, sg, a).map(|t| (i, t))).unzip();
        if cols.is_empty() {
            return None;
        }
        let mut indexes = self.indexes.borrow_mut();
        let ix = indexes.entry((args.len(), cols)).or_insert_with_key(|(arity, cols)| {
            let mut ix = Index::new();
            for (i, t) in self.tuples.iter().enumerate().filter(|(_, t)| t.len() == *arity) {
                Rc::make_mut(ix.entry(project(t, cols)).or_default()).push(i);
            }
            ix
        });
        Some(ix.get(&key).cloned().unwrap_or_default())
    }

    fn contains(&self, t: &[Term]) -> bool {
        self.set.contains(t)
    }
}

/* ---------- the compiled program ---------- */

/// A literal with the positive Calls of the clause's own SCC numbered: the
/// occurrences a semi-naive round reads the delta through, one at a time.
#[derive(Debug)]
enum ELit {
    Match(DMatch),
    Call { pred: Id, args: Vec<DTerm>, occ: Option<usize> },
    /// A Call of the builtin `of`: no rule is read.
    Of(Vec<DTerm>),
    Neg(Vec<ELit>),
    Or(Vec<ELit>, Vec<ELit>),
    Cmp(CmpOp, DTerm, DTerm),
    Scoped(DTerm, Vec<ELit>),
}

#[derive(Debug)]
struct EClause {
    args: Vec<DTerm>,
    body: Vec<ELit>,
    /// The number of numbered occurrences.
    occs: usize,
    /// One more than the largest variable.
    width: usize,
}

fn compile(ls: &[Lit], same: &dyn Fn(Id) -> bool, neg: bool, n: &mut usize) -> Vec<ELit> {
    ls.iter()
        .map(|l| match l {
            Lit::Match(m) => ELit::Match(m.clone()),
            Lit::Call(q, args) if *q == builtin::OF => ELit::Of(args.clone()),
            Lit::Call(q, args) => {
                let occ = (!neg && same(*q)).then(|| {
                    *n += 1;
                    *n - 1
                });
                ELit::Call { pred: *q, args: args.clone(), occ }
            }
            Lit::Neg(b) => ELit::Neg(compile(b, same, true, n)),
            Lit::Or(l, r) => ELit::Or(compile(l, same, neg, n), compile(r, same, neg, n)),
            Lit::Cmp(op, a, b) => ELit::Cmp(*op, a.clone(), b.clone()),
            Lit::Scoped(m, b) => ELit::Scoped(m.clone(), compile(b, same, neg, n)),
        })
        .collect()
}

fn width(c: &DClause) -> usize {
    c.head_vars()
        .into_iter()
        .chain(lits_vars(&c.body))
        .max()
        .map_or(0, |v| v as usize + 1)
}

fn eclause(c: &DClause, same: &dyn Fn(Id) -> bool) -> EClause {
    let mut n = 0;
    let body = compile(&c.body, same, false, &mut n);
    EClause { args: c.args.clone(), body, occs: n, width: width(c) }
}

/* ---------- the active domain (`adom`) ---------- */

fn push_const(t: &DTerm, out: &mut Vec<Term>) {
    match t {
        DTerm::Ref(x) => out.push(Term::Ref(*x)),
        DTerm::Val(v) => out.push(Term::Val(v.clone())),
        DTerm::Var(_) | DTerm::Here => {}
    }
}

fn lit_consts(l: &Lit, out: &mut Vec<Term>) {
    match l {
        Lit::Match(m) => {
            for t in [&m.id, &m.home, &m.ty, &m.subject, &m.object].into_iter().flatten() {
                push_const(t, out)
            }
        }
        Lit::Call(_, a) => a.iter().for_each(|t| push_const(t, out)),
        Lit::Neg(b) => b.iter().for_each(|l| lit_consts(l, out)),
        Lit::Or(l, r) => l.iter().chain(r).for_each(|l| lit_consts(l, out)),
        Lit::Cmp(_, a, b) => {
            push_const(a, out);
            push_const(b, out)
        }
        Lit::Scoped(m, b) => {
            push_const(m, out);
            b.iter().for_each(|l| lit_consts(l, out))
        }
    }
}

/// The constants of a program (`DClause.consts`), in order.
pub fn program_consts(p: &[DClause]) -> Vec<Term> {
    let mut out = Vec::new();
    for c in p {
        c.args.iter().for_each(|t| push_const(t, &mut out));
        c.body.iter().for_each(|l| lit_consts(l, &mut out));
    }
    out
}

/* ---------- terms and substitutions ---------- */

/// `DTerm.get`: `here` is the scope's id, and has none in All.
fn get(s: Scope, sg: &Subst, x: &DTerm) -> Option<Term> {
    match x {
        DTerm::Var(i) => sg.get(*i as usize).cloned().flatten(),
        DTerm::Ref(x) => Some(Term::Ref(*x)),
        DTerm::Val(v) => Some(Term::Val(v.clone())),
        DTerm::Here => match s {
            Scope::Ctx(m) => Some(Term::Ref(m)),
            Scope::All => None,
        },
    }
}

/// `DTerm.bindTo`: a free variable takes `t`, anything else must equal it.
fn bind_to(s: Scope, sg: &mut Subst, x: &DTerm, t: &Term) -> bool {
    match x {
        DTerm::Var(i) => match &sg[*i as usize] {
            None => {
                sg[*i as usize] = Some(t.clone());
                true
            }
            Some(u) => u == t,
        },
        x => get(s, sg, x).as_ref() == Some(t),
    }
}

fn opt_bind(s: Scope, sg: &mut Subst, x: &Option<DTerm>, t: &Term) -> bool {
    match x {
        None => true,
        Some(x) => bind_to(s, sg, x, t),
    }
}

/// `bindArgs`.
fn bind_args(s: Scope, args: &[DTerm], ts: &[Term], sg: &Subst) -> Option<Subst> {
    if args.len() != ts.len() {
        return None;
    }
    let mut sg = sg.clone();
    args.iter().zip(ts).all(|(x, t)| bind_to(s, &mut sg, x, t)).then_some(sg)
}

/// `scopeCtx`: the Context a scope judges typing in.
fn scope_ctx(s: Scope) -> Id {
    match s {
        Scope::Ctx(m) => m,
        Scope::All => p::ROOT,
    }
}

/* ---------- the session of one solve ---------- */

/// The step counting of design D10 over a shared [`BudgetMeter`].
pub struct Meter<'a> {
    pub budget: &'a BudgetMeter,
    pub cancel: &'a CancelToken,
    since_steps: u64,
    since_versions: u64,
}

impl<'a> Meter<'a> {
    pub fn new(budget: &'a BudgetMeter, cancel: &'a CancelToken) -> Meter<'a> {
        Meter { budget, cancel, since_steps: 0, since_versions: 0 }
    }

    /// The token, then the deadline.
    pub fn check(&mut self) -> Result<(), Stop> {
        if self.cancel.is_cancelled() {
            return Err(Stop::Cancelled);
        }
        if self.budget.expired(Instant::now()) {
            return Err(Stop::Exhausted);
        }
        Ok(())
    }

    /// One step, never past the limit.
    pub fn step(&mut self) -> Result<(), Stop> {
        if !self.budget.try_steps(1) {
            return Err(Stop::Exhausted);
        }
        self.since_steps += 1;
        if self.since_steps >= CHECK_EVERY_STEPS {
            self.since_steps = 0;
            self.check()?;
        }
        Ok(())
    }

    /// One version received from the view: a step, and one of the version limit.
    pub fn version(&mut self) -> Result<(), Stop> {
        self.step()?;
        if !self.budget.try_versions(1) {
            return Err(Stop::Exhausted);
        }
        self.since_versions += 1;
        if self.since_versions >= CHECK_EVERY_VERSIONS {
            self.since_versions = 0;
            self.check()?;
        }
        Ok(())
    }
}

/// What a solve counts beside its steps, for tests and diagnostics.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Stats {
    /// Rule firings: head tuples produced by clause bodies, duplicates included.
    pub firings: u64,
    /// The pairs evaluated, in the order their evaluation started (each once).
    pub evaluated: Vec<Pair>,
    /// `Typer` calls.
    pub typer_calls: u64,
}

/// The state of one SCC's fixpoint: the full relations of its pairs and the
/// previous round's new facts.
struct Run {
    scc: usize,
    order: Vec<Pair>,
    full: HashMap<Pair, Rel>,
    delta: HashMap<Pair, Rel>,
    /// Pairs of this SCC read in this round but not yet in it.
    demand: RefCell<Vec<Pair>>,
}

/// How a body reads Calls of the running SCC: the run, and the occurrence
/// that reads the delta (none: every occurrence reads the full relation).
#[derive(Clone, Copy)]
struct Cx<'r> {
    run: Option<&'r Run>,
    delta: Option<usize>,
}

type K<'k> = dyn FnMut(&mut Session<'_>, Subst) -> Res + 'k;

/// One solve's evaluation: the program, the view, the meter and the caches.
pub struct Session<'a> {
    view: &'a (dyn ReadView + Sync),
    typer: &'a dyn Typer,
    pub meter: Meter<'a>,
    clauses: HashMap<Id, Rc<Vec<EClause>>>,
    scc_of: HashMap<Id, usize>,
    consts: Vec<Term>,
    done: HashMap<Pair, Rc<Rel>>,
    is_ctx: HashMap<Id, bool>,
    supers: HashMap<Id, Rc<Vec<Id>>>,
    typed: HashMap<(Id, Term, Id), bool>,
    adom: Option<Rc<Vec<Term>>>,
    pub stats: Stats,
}

impl<'a> Session<'a> {
    /// A session over a stratified program whose SCCs, in dependency order, are `sccs`.
    pub fn new(
        program: &[DClause],
        sccs: &[Vec<Id>],
        view: &'a (dyn ReadView + Sync),
        typer: &'a dyn Typer,
        meter: Meter<'a>,
    ) -> Session<'a> {
        let scc_of: HashMap<Id, usize> =
            sccs.iter().enumerate().flat_map(|(i, c)| c.iter().map(move |&q| (q, i))).collect();
        let mut by_head: HashMap<Id, Vec<EClause>> = HashMap::new();
        for c in program.iter().filter(|c| c.head != builtin::OF) {
            let own = scc_of.get(&c.head).copied();
            let same = |q: Id| own.is_some() && scc_of.get(&q).copied() == own;
            by_head.entry(c.head).or_default().push(eclause(c, &same));
        }
        Session {
            view,
            typer,
            meter,
            clauses: by_head.into_iter().map(|(k, v)| (k, Rc::new(v))).collect(),
            scc_of,
            consts: program_consts(program),
            done: HashMap::new(),
            is_ctx: HashMap::new(),
            supers: HashMap::new(),
            typed: HashMap::new(),
            adom: None,
            stats: Stats::default(),
        }
    }

    /* ----- reading the view ----- */

    fn scan(&mut self, pat: &ScanPattern) -> Result<Vec<Element>, Stop> {
        let mut out = Vec::new();
        for r in self.view.scan(pat) {
            let e = r.map_err(Stop::Failed)?;
            self.meter.version()?;
            out.push(e);
        }
        Ok(out)
    }

    fn get_el(&mut self, x: Id) -> Result<Option<Element>, Stop> {
        let e = self.view.get(x).map_err(Stop::Failed)?;
        if e.is_some() {
            self.meter.version()?;
        }
        Ok(e)
    }

    /// `x` and every supertype of `x` through visible `sub_of` Links (`PS.supers`).
    fn supers(&mut self, x: Id) -> Result<Rc<Vec<Id>>, Stop> {
        if let Some(s) = self.supers.get(&x) {
            return Ok(s.clone());
        }
        let mut seen = vec![x];
        let mut i = 0;
        while i < seen.len() {
            let pat = ScanPattern { ty: Some(TyFilter::Exact(p::SUB_OF)), subject: Some(seen[i]), ..Default::default() };
            for l in self.scan(&pat)? {
                if let Some(Term::Ref(o)) = l.object() {
                    if !seen.contains(o) {
                        seen.push(*o);
                    }
                }
            }
            i += 1;
        }
        let s = Rc::new(seen);
        self.supers.insert(x, s.clone());
        Ok(s)
    }

    /// `PS.isContext`: `x` is visible and its type descends from Context.
    fn is_context(&mut self, x: Id) -> Result<bool, Stop> {
        if let Some(&b) = self.is_ctx.get(&x) {
            return Ok(b);
        }
        let b = match self.get_el(x)? {
            Some(e) => self.supers(e.ty)?.contains(&p::CONTEXT),
            None => false,
        };
        self.is_ctx.insert(x, b);
        Ok(b)
    }

    /// `isContextB`: All, or a Context of the view.
    pub fn is_context_scope(&mut self, s: Scope) -> Result<bool, Stop> {
        match s {
            Scope::All => Ok(true),
            Scope::Ctx(m) => self.is_context(m),
        }
    }

    /// `memberB`: homed in `m`, or the object of a visible Membership Link from `m`.
    fn member(&mut self, m: Id, e: &Element) -> Result<bool, Stop> {
        if e.home == m {
            return Ok(true);
        }
        let pat = ScanPattern {
            subject: Some(m),
            object: Some(Term::Ref(e.id)),
            ty: Some(TyFilter::WithSubtypes(p::MEMBERSHIP)),
            ..Default::default()
        };
        Ok(!self.scan(&pat)?.is_empty())
    }

    /// The active domain (`adom`): the Terms of the visible Elements and the
    /// program's constants, each once; read on first use.
    fn adom(&mut self) -> Result<Rc<Vec<Term>>, Stop> {
        if let Some(d) = &self.adom {
            return Ok(d.clone());
        }
        let mut seen: HashSet<Term> = HashSet::new();
        let mut out = Vec::new();
        let mut push = |t: Term| {
            if seen.insert(t.clone()) {
                out.push(t)
            }
        };
        for e in self.scan(&ScanPattern::default())? {
            push(Term::Ref(e.id));
            push(Term::Ref(e.home));
            push(Term::Ref(e.ty));
            if let Some((s, o)) = &e.link {
                push(Term::Ref(*s));
                push(o.clone());
            }
        }
        for t in self.consts.clone() {
            push(t);
        }
        let d = Rc::new(out);
        self.adom = Some(d.clone());
        Ok(d)
    }

    /// `ofBV`: through the `Typer` under `HoldsNone`, once per (Context, Term, type), each call a step.
    fn of_holds(&mut self, s: Scope, x: &Term, ty: Id) -> Result<bool, Stop> {
        if !self.is_context_scope(s)? {
            return Ok(false);
        }
        let key = (scope_ctx(s), x.clone(), ty);
        if let Some(&b) = self.typed.get(&key) {
            return Ok(b);
        }
        self.meter.step()?;
        self.stats.typer_calls += 1;
        let b = self.typer.typed(self.view, key.0, x, ty, ExtJudgment::HoldsNone).map_err(Stop::Failed)?;
        self.typed.insert(key, b);
        Ok(b)
    }

    /* ----- relations ----- */

    /// The complete relation of a pair outside any running SCC, evaluating
    /// its SCC for that pair first when needed.
    pub fn relation(&mut self, pair: Pair) -> Result<Rc<Rel>, Stop> {
        if let Some(r) = self.done.get(&pair) {
            return Ok(r.clone());
        }
        match self.scc_of.get(&pair.0).copied() {
            Some(scc) if self.clauses.contains_key(&pair.0) => self.run_scc(scc, pair)?,
            _ => {
                self.done.insert(pair, Rc::new(Rel::default()));
            }
        }
        Ok(self.done[&pair].clone())
    }

    /// The semi-naive fixpoint of one SCC from one demanded pair; pairs of
    /// the SCC demanded while it runs join it. Each new pair is evaluated
    /// in full once; afterwards each clause is evaluated once per numbered
    /// occurrence, that occurrence reading the previous round's delta.
    // @tg: implements:: [[openspec:reasoning#Semi-naive Datalog engine]] {confidence: partial}
    // @tg: implements:: [[openspec:reasoning#Least-fixpoint semantics]] {confidence: partial}
    fn run_scc(&mut self, scc: usize, start: Pair) -> Result<(), Stop> {
        let mut run = Run { scc, order: Vec::new(), full: HashMap::new(), delta: HashMap::new(), demand: RefCell::new(Vec::new()) };
        let mut fresh: Vec<Pair> = vec![start];
        loop {
            for &pr in &fresh {
                run.order.push(pr);
                run.full.insert(pr, Rel::default());
                self.stats.evaluated.push(pr);
            }
            let mut new: HashMap<Pair, Rel> = HashMap::new();
            for &pr in &run.order {
                let Some(cs) = self.clauses.get(&pr.0).cloned() else { continue };
                let is_new = fresh.contains(&pr);
                for c in cs.iter() {
                    let passes: Vec<Option<usize>> = if is_new { vec![None] } else { (0..c.occs).map(Some).collect() };
                    for d in passes {
                        let cx = Cx { run: Some(&run), delta: d };
                        let full = &run.full[&pr];
                        let mut k = |se: &mut Session<'_>, sg: Subst| -> Res {
                            let Some(t) = c.args.iter().map(|a| get(pr.1, &sg, a)).collect::<Option<Vec<Term>>>() else {
                                return Ok(true);
                            };
                            se.meter.step()?;
                            se.stats.firings += 1;
                            if !full.contains(&t) {
                                new.entry(pr).or_default().insert(t);
                            }
                            Ok(true)
                        };
                        self.lits(cx, pr.1, &c.body, vec![None; c.width], &mut k)?;
                    }
                }
            }
            let mut demanded: Vec<Pair> = Vec::new();
            for pr in run.demand.borrow_mut().drain(..) {
                if !run.full.contains_key(&pr) && !self.done.contains_key(&pr) && !demanded.contains(&pr) {
                    demanded.push(pr);
                }
            }
            fresh = demanded;
            if new.values().all(|r| r.tuples.is_empty()) && fresh.is_empty() {
                break;
            }
            for (pr, r) in &new {
                let f = run.full.get_mut(pr).expect("a pair of the run");
                for t in &r.tuples {
                    f.insert(t.clone());
                }
            }
            run.delta = new;
        }
        for (pr, r) in run.full {
            self.done.insert(pr, Rc::new(r));
        }
        Ok(())
    }

    /* ----- bodies ----- */

    fn lits(&mut self, cx: Cx<'_>, s: Scope, ls: &[ELit], sg: Subst, k: &mut K<'_>) -> Res {
        match ls.split_first() {
            None => k(self, sg),
            Some((l, rest)) => self.lit(cx, s, l, sg, &mut |se: &mut Session<'_>, sg2| se.lits(cx, s, rest, sg2, k)),
        }
    }

    /// `evalLit`: each extension of `sg` that satisfies `l` in scope `s`, passed to `k`.
    // @tg: implements:: [[openspec:reasoning#Rule sets read the caller's scope]] {confidence: partial}
    // @tg: implements:: [[openspec:reasoning#Negation is scoped absence in rule sets]] {confidence: partial}
    fn lit(&mut self, cx: Cx<'_>, s: Scope, l: &ELit, sg: Subst, k: &mut K<'_>) -> Res {
        match l {
            ELit::Match(m) => self.match_lit(s, m, sg, k),
            ELit::Call { pred, args, occ } => self.call(cx, s, *pred, args, *occ, sg, k),
            ELit::Of(args) => self.eval_of(s, args, sg, k),
            ELit::Cmp(op, a, b) => match cmp_lit(s, &sg, *op, a, b) {
                Some(sg2) => k(self, sg2),
                None => Ok(true),
            },
            ELit::Neg(body) => {
                let mut found = false;
                self.lits(cx, s, body, sg.clone(), &mut |_: &mut Session<'_>, _| {
                    found = true;
                    Ok(false)
                })?;
                if found {
                    Ok(true)
                } else {
                    k(self, sg)
                }
            }
            ELit::Or(l, r) => {
                if !self.lits(cx, s, l, sg.clone(), k)? {
                    return Ok(false);
                }
                self.lits(cx, s, r, sg, k)
            }
            ELit::Scoped(m, body) => {
                let s2 = match m {
                    DTerm::Here => Some(s),
                    DTerm::Ref(x) => Some(Scope::Ctx(*x)),
                    DTerm::Var(i) => match &sg[*i as usize] {
                        Some(Term::Ref(x)) => Some(Scope::Ctx(*x)),
                        _ => None,
                    },
                    DTerm::Val(_) => None,
                };
                match s2 {
                    Some(s2) if self.is_context_scope(s2)? => self.lits(cx, s2, body, sg, k),
                    _ => Ok(true),
                }
            }
        }
    }

    /// A Call of a rule-defined predicate in scope `s`: its relation there.
    #[allow(clippy::too_many_arguments)]
    fn call(&mut self, cx: Cx<'_>, s: Scope, q: Id, args: &[DTerm], occ: Option<usize>, sg: Subst, k: &mut K<'_>) -> Res {
        let pair = (q, s);
        if let Some(run) = cx.run {
            if !self.done.contains_key(&pair) && self.scc_of.get(&q) == Some(&run.scc) {
                let src = if occ.is_some() && occ == cx.delta { run.delta.get(&pair) } else { run.full.get(&pair) };
                if !run.full.contains_key(&pair) {
                    run.demand.borrow_mut().push(pair);
                }
                let Some(rel) = src else { return Ok(true) };
                return self.join(s, args, rel, &sg, k);
            }
        }
        let rel = self.relation(pair)?;
        self.join(s, args, &rel, &sg, k)
    }

    /// Each extension of `sg` by a tuple of `rel` that agrees with it, in the
    /// relation's order.
    fn join(&mut self, s: Scope, args: &[DTerm], rel: &Rel, sg: &Subst, k: &mut K<'_>) -> Res {
        let mut each = |t: &[Term]| match bind_args(s, args, t, sg) {
            Some(sg2) => k(self, sg2),
            None => Ok(true),
        };
        match rel.candidates(s, args, sg) {
            Some(at) => {
                for &i in at.iter() {
                    if !each(&rel.tuples[i])? {
                        return Ok(false);
                    }
                }
            }
            None => {
                for t in &rel.tuples {
                    if !each(t)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// A Match: one scan with `member_of` set to the scope and the bound
    /// slots filled in (a lookup when the id is bound), then `matchEl`.
    fn match_lit(&mut self, s: Scope, m: &DMatch, sg: Subst, k: &mut K<'_>) -> Res {
        // A bound slot's Term; `Err(())` when the slot can match nothing (`here` in All).
        let slot = |x: &Option<DTerm>| -> Result<Option<Term>, ()> {
            match x {
                None => Ok(None),
                Some(DTerm::Var(i)) => Ok(sg[*i as usize].clone()),
                Some(x) => get(s, &sg, x).map(Some).ok_or(()),
            }
        };
        let (Ok(id), Ok(home), Ok(ty), Ok(subject), Ok(object)) =
            (slot(&m.id), slot(&m.home), slot(&m.ty), slot(&m.subject), slot(&m.object))
        else {
            return Ok(true);
        };
        let as_id = |t: &Option<Term>| -> Result<Option<Id>, ()> {
            match t {
                None => Ok(None),
                Some(Term::Ref(x)) => Ok(Some(*x)),
                Some(Term::Val(_)) => Err(()),
            }
        };
        let (Ok(id), Ok(home), Ok(ty_id), Ok(subject)) = (as_id(&id), as_id(&home), as_id(&ty), as_id(&subject)) else {
            return Ok(true);
        };
        let shape = m.shape.map(|sh| match sh {
            QShape::Atom => Shape::Atom,
            QShape::Link => Shape::Link,
        });
        let candidates: Vec<Element> = match id {
            Some(x) => {
                let Some(e) = self.get_el(x)? else { return Ok(true) };
                let in_scope = match s {
                    Scope::All => true,
                    Scope::Ctx(c) => self.member(c, &e)?,
                };
                if in_scope {
                    vec![e]
                } else {
                    vec![]
                }
            }
            None => {
                let pat = ScanPattern {
                    shape,
                    home,
                    ty: ty_id.map(|t| if m.with_subtypes { TyFilter::WithSubtypes(t) } else { TyFilter::Exact(t) }),
                    subject,
                    object: object.clone(),
                    member_of: match s {
                        Scope::Ctx(c) => Some(c),
                        Scope::All => None,
                    },
                };
                self.scan(&pat)?
            }
        };
        // the closure check a typed scan already made
        let scanned_closure = id.is_none() && ty_id.is_some();
        for e in candidates {
            if shape.is_some_and(|sh| (sh == Shape::Atom) != e.is_atom()) {
                continue;
            }
            for sg2 in self.match_el(s, &sg, m, &e, scanned_closure)? {
                if !k(self, sg2)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// `matchEl`: the extensions of `sg` under which `e` satisfies the Match.
    fn match_el(&mut self, s: Scope, sg: &Subst, m: &DMatch, e: &Element, scanned_closure: bool) -> Result<Vec<Subst>, Stop> {
        let mut sg = sg.clone();
        let ok = opt_bind(s, &mut sg, &m.id, &Term::Ref(e.id))
            && opt_bind(s, &mut sg, &m.home, &Term::Ref(e.home))
            && match &e.link {
                None => m.subject.is_none() && m.object.is_none(),
                Some((sub, ob)) => opt_bind(s, &mut sg, &m.subject, &Term::Ref(*sub)) && opt_bind(s, &mut sg, &m.object, ob),
            };
        if !ok {
            return Ok(vec![]);
        }
        if !m.with_subtypes {
            return Ok(if opt_bind(s, &mut sg, &m.ty, &Term::Ref(e.ty)) { vec![sg] } else { vec![] });
        }
        let Some(x) = &m.ty else { return Ok(vec![sg]) };
        if scanned_closure {
            // the type slot is bound and the scan kept only its subtypes
            return Ok(vec![sg]);
        }
        let sup = self.supers(e.ty)?;
        Ok(sup
            .iter()
            .filter_map(|t| {
                let mut sg2 = sg.clone();
                bind_to(s, &mut sg2, x, &Term::Ref(*t)).then_some(sg2)
            })
            .collect())
    }

    /// `termCands`: an argument's Term when known, else every Term of the active domain.
    fn term_cands(&mut self, s: Scope, sg: &Subst, x: &DTerm) -> Result<Vec<(Term, Subst)>, Stop> {
        Ok(match (get(s, sg, x), x) {
            (Some(t), _) => vec![(t, sg.clone())],
            (None, DTerm::Var(i)) => self
                .adom()?
                .iter()
                .map(|t| {
                    let mut sg2 = sg.clone();
                    sg2[*i as usize] = Some(t.clone());
                    (t.clone(), sg2)
                })
                .collect(),
            (None, _) => vec![],
        })
    }

    /// `evalOf`: a Call `of S X T` reads no rule; it holds when `ofBV` does,
    /// unbound arguments ranging over the active domain; `here` as S is the
    /// current scope.
    // @tg: implements:: [[openspec:reasoning#Derived typing predicate]]
    // @tg: implements:: [[openspec:reasoning#Typing predicate evaluation]]
    // @tg: implements:: [[openspec:reasoning#Typing predicate scope and domain]]
    fn eval_of(&mut self, s: Scope, args: &[DTerm], sg: Subst, k: &mut K<'_>) -> Res {
        let [sc, x, t] = args else { return Ok(true) };
        let scopes: Vec<(Scope, Subst)> = match sc {
            DTerm::Here => vec![(s, sg)],
            sc => self
                .term_cands(s, &sg, sc)?
                .into_iter()
                .filter_map(|(u, sg2)| match u {
                    Term::Ref(m) => Some((Scope::Ctx(m), sg2)),
                    Term::Val(_) => None,
                })
                .collect(),
        };
        for (s2, sg1) in scopes {
            for (xt, sg2) in self.term_cands(s, &sg1, x)? {
                for (tt, sg3) in self.term_cands(s, &sg2, t)? {
                    let Term::Ref(ty) = tt else { continue };
                    if self.of_holds(s2, &xt, ty)? && !k(self, sg3)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// The head tuples of the goal clause in scope `s` (`evalClause` over the
    /// complete relations), at most `limit` of them, each once.
    pub fn goal_answers(&mut self, goal: &DClause, s: Scope, limit: Option<u64>) -> Result<Vec<Vec<Term>>, Stop> {
        let ec = eclause(goal, &|_| false);
        let mut out = Rel::default();
        let mut k = |_: &mut Session<'_>, sg: Subst| -> Res {
            if let Some(t) = ec.args.iter().map(|a| get(s, &sg, a)).collect::<Option<Vec<Term>>>() {
                out.insert(t);
            }
            Ok(limit.is_none_or(|m| (out.tuples.len() as u64) < m))
        };
        let cx = Cx { run: None, delta: None };
        if limit != Some(0) {
            self.lits(cx, s, &ec.body, vec![None; ec.width], &mut k)?;
        }
        Ok(out.tuples)
    }
}

/// `cmpLit`: a test with both sides known; `X = t` binds a free X.
// @tg: implements:: [[openspec:reasoning#Value comparisons agree across engines]] {confidence: partial}
fn cmp_lit(s: Scope, sg: &Subst, op: CmpOp, a: &DTerm, b: &DTerm) -> Option<Subst> {
    let bind = |w: u32, v: Term| {
        let mut sg2 = sg.clone();
        sg2[w as usize] = Some(v);
        sg2
    };
    match (get(s, sg, a), get(s, sg, b)) {
        (Some(x), Some(y)) => cmp(op, &x, &y).then(|| sg.clone()),
        (Some(x), None) => match (op, b) {
            (CmpOp::Eq, DTerm::Var(w)) => Some(bind(*w, x)),
            _ => None,
        },
        (None, Some(y)) => match (op, a) {
            (CmpOp::Eq, DTerm::Var(w)) => Some(bind(*w, y)),
            _ => None,
        },
        (None, None) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn t(xs: &[u128]) -> Vec<Term> {
        xs.iter().map(|&x| Term::Ref(Id(x))).collect()
    }

    /// The tuples a Call reads through the index bind exactly as all tuples
    /// do, in the same order, also after the relation grew under an index.
    #[test]
    fn indexed_candidates_bind_as_the_whole_relation_does() {
        let v = DTerm::Var;
        let c = |x| DTerm::Ref(Id(x));
        let calls: Vec<Vec<DTerm>> = vec![
            vec![v(0), v(1)],
            vec![c(3), v(1)],
            vec![v(0), c(2)],
            vec![c(3), c(2)],
            vec![v(0), v(0)],
            vec![DTerm::Here, v(1)],
            vec![v(2), v(1)],
            vec![c(99), v(1)],
            vec![c(3)],
        ];
        let mut rel = Rel::default();
        let mut next = 0u128;
        for round in 0..4 {
            for _ in 0..20 {
                rel.insert(t(&[next % 7, next % 5]));
                rel.insert(t(&[next % 7, next % 5 + next / 35]));
                rel.insert(t(&[next % 7]));
                next += 1;
            }
            assert!(rel.tuples.len() >= INDEX_FROM);
            for args in &calls {
                for s in [Scope::Ctx(Id(3)), Scope::All] {
                    // variable 2 is bound before the Call
                    let sg: Subst = vec![None, None, Some(Term::Ref(Id(4)))];
                    let all: Vec<Subst> = rel.tuples.iter().filter_map(|x| bind_args(s, args, x, &sg)).collect();
                    let got: Vec<Subst> = match rel.candidates(s, args, &sg) {
                        Some(at) => at.iter().filter_map(|&i| bind_args(s, args, &rel.tuples[i], &sg)).collect(),
                        None => all.clone(),
                    };
                    assert_eq!(got, all, "round {round}, {args:?} in {s:?}");
                }
            }
        }
        let sg: Subst = vec![None, None, None];
        let one = rel.candidates(Scope::All, &[c(3), c(2)], &sg).expect("bound columns are indexed");
        assert!(one.len() < rel.tuples.len() / 7, "{} of {}", one.len(), rel.tuples.len());
    }
}
