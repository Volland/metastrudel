//! The Datalog IR, `lower`, ordered safety and the fragment reason: the Bool
//! functions of `lean/Metastrudel/Datalog.lean` (design D1), name for name.
//!
//! `lower h c` maps one decoded clause homed in `h` into the IR, or reports the
//! first lowering reason in precedence order found anywhere in the clause.
//! The walk of ordered safety keeps Lean's lists (with their order and
//! duplicates), so the unsafe variables it reports are Lean's.

use crate::query::engine::{builtin, CmpOp};
use crate::query::{Clause, Goal, MatchPat, Shape, Slot, Term};
use crate::types::{Id, Value};

/* ---------- the IR ---------- */

/// An argument: a variable, an id, a Value, or `q.here`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum DTerm {
    Var(u32),
    Ref(Id),
    Val(Value),
    Here,
}

/// A Match with `DTerm` slots.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct DMatch {
    pub id: Option<DTerm>,
    pub home: Option<DTerm>,
    pub ty: Option<DTerm>,
    pub subject: Option<DTerm>,
    pub object: Option<DTerm>,
    pub with_subtypes: bool,
    pub shape: Option<Shape>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Lit {
    Match(DMatch),
    Call(Id, Vec<DTerm>),
    /// `not`; variables only inside are existential.
    Neg(Vec<Lit>),
    Or(Vec<Lit>, Vec<Lit>),
    Cmp(CmpOp, DTerm, DTerm),
    /// `M |- G`.
    Scoped(DTerm, Vec<Lit>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct DClause {
    pub head: Id,
    pub args: Vec<DTerm>,
    pub body: Vec<Lit>,
    pub home: Id,
}

/* ---------- fragment reasons ---------- */

/// The closed list of fragment reasons, in precedence order.
// @tg: implements:: [[openspec:reasoning#Fragment reasons]]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FragmentReason {
    HigherOrder,
    Hypothetical,
    Cut,
    /// Kept for the closed list; the decoded AST has no CHR form, so `lower` never produces it.
    Chr,
    FunctionSymbol,
    UnsafeVariable,
    UnsafeHead,
}

impl FragmentReason {
    /// The reasons in precedence order.
    pub const PRECEDENCE: [FragmentReason; 7] = [
        FragmentReason::HigherOrder,
        FragmentReason::Hypothetical,
        FragmentReason::Cut,
        FragmentReason::Chr,
        FragmentReason::FunctionSymbol,
        FragmentReason::UnsafeVariable,
        FragmentReason::UnsafeHead,
    ];

    /// The kebab-case name used in reports and test vectors.
    pub fn name(self) -> &'static str {
        match self {
            FragmentReason::HigherOrder => "higher-order",
            FragmentReason::Hypothetical => "hypothetical",
            FragmentReason::Cut => "cut",
            FragmentReason::Chr => "chr",
            FragmentReason::FunctionSymbol => "function-symbol",
            FragmentReason::UnsafeVariable => "unsafe-variable",
            FragmentReason::UnsafeHead => "unsafe-head",
        }
    }
}

/// The reasons `lower` reports, in precedence order (`lowerReasons`).
const LOWER_REASONS: [FragmentReason; 5] = [
    FragmentReason::HigherOrder,
    FragmentReason::Hypothetical,
    FragmentReason::Cut,
    FragmentReason::Chr,
    FragmentReason::FunctionSymbol,
];

/* ---------- scanning a clause for lowering reasons ---------- */

fn is_arith(p: Id) -> bool {
    builtin::ARITHMETIC.contains(&p)
}

fn term_reasons(t: &Term, out: &mut Vec<FragmentReason>) {
    match t {
        Term::Var(_) | Term::Const(_) | Term::Val(_) => {}
        Term::App(_, args) => {
            out.push(FragmentReason::FunctionSymbol);
            args.iter().for_each(|a| term_reasons(a, out));
        }
        Term::Lam(_, b) => {
            out.push(FragmentReason::HigherOrder);
            term_reasons(b, out);
        }
    }
}

fn goal_reasons(g: &Goal, out: &mut Vec<FragmentReason>) {
    match g {
        Goal::Match(_) => {}
        Goal::Call(p, args) => {
            if *p == builtin::CUT {
                out.push(FragmentReason::Cut);
            } else if is_arith(*p) {
                out.push(FragmentReason::FunctionSymbol);
            }
            args.iter().for_each(|a| term_reasons(a, out));
        }
        Goal::Or(l, r) => {
            goals_reasons(l, out);
            goals_reasons(r, out);
        }
        Goal::Not(b) | Goal::Within(_, b) => goals_reasons(b, out),
        Goal::Pi(_, b) | Goal::Sigma(_, b) => {
            out.push(FragmentReason::HigherOrder);
            goals_reasons(b, out);
        }
        Goal::Hyp(a, b) => {
            out.push(FragmentReason::Hypothetical);
            a.iter().for_each(|c| clause_reasons(c, out));
            goals_reasons(b, out);
        }
    }
}

fn goals_reasons(gs: &[Goal], out: &mut Vec<FragmentReason>) {
    gs.iter().for_each(|g| goal_reasons(g, out));
}

fn clause_reasons(c: &Clause, out: &mut Vec<FragmentReason>) {
    c.args.iter().for_each(|a| term_reasons(a, out));
    goals_reasons(&c.body, out);
}

/// The first lowering reason, in precedence order, found anywhere in the clause (`lowerReason?`).
pub fn lower_reason(c: &Clause) -> Option<FragmentReason> {
    let mut found = Vec::new();
    clause_reasons(c, &mut found);
    LOWER_REASONS.into_iter().find(|r| found.contains(r))
}

/* ---------- lowering ---------- */

fn lower_const(x: Id) -> DTerm {
    if x == builtin::HERE {
        DTerm::Here
    } else {
        DTerm::Ref(x)
    }
}

fn lower_slot(s: &Slot) -> DTerm {
    match s {
        Slot::Var(i) => DTerm::Var(*i),
        Slot::Const(x) => lower_const(*x),
        Slot::Val(v) => DTerm::Val(v.clone()),
    }
}

fn lower_term(t: &Term) -> Result<DTerm, FragmentReason> {
    match t {
        Term::Var(i) => Ok(DTerm::Var(*i)),
        Term::Const(x) => Ok(lower_const(*x)),
        Term::Val(v) => Ok(DTerm::Val(v.clone())),
        Term::App(..) => Err(FragmentReason::FunctionSymbol),
        Term::Lam(..) => Err(FragmentReason::HigherOrder),
    }
}

fn lower_match(m: &MatchPat) -> DMatch {
    DMatch {
        id: m.id.as_ref().map(lower_slot),
        home: m.home.as_ref().map(lower_slot),
        ty: m.ty.as_ref().map(lower_slot),
        subject: m.subject.as_ref().map(lower_slot),
        object: m.object.as_ref().map(lower_slot),
        with_subtypes: m.with_subtypes,
        shape: m.shape,
    }
}

/// A comparison builtin of two arguments becomes `cmp` (`>` and `>=` with
/// their sides swapped, as M3's `ofCall`); every other predicate, `of`
/// included, stays a Call.
fn lower_call(p: Id, args: &[Term]) -> Result<Lit, FragmentReason> {
    let as_: Vec<DTerm> = args.iter().map(lower_term).collect::<Result<_, _>>()?;
    if p == builtin::CUT {
        return Err(FragmentReason::Cut);
    }
    if is_arith(p) {
        return Err(FragmentReason::FunctionSymbol);
    }
    let op = if p == builtin::EQ {
        Some((CmpOp::Eq, false))
    } else if p == builtin::NE {
        Some((CmpOp::Ne, false))
    } else if p == builtin::LT {
        Some((CmpOp::Lt, false))
    } else if p == builtin::LE {
        Some((CmpOp::Le, false))
    } else if p == builtin::GT {
        Some((CmpOp::Lt, true))
    } else if p == builtin::GE {
        Some((CmpOp::Le, true))
    } else {
        None
    };
    Ok(match (op, <[DTerm; 2]>::try_from(as_)) {
        (Some((op, false)), Ok([a, b])) => Lit::Cmp(op, a, b),
        (Some((op, true)), Ok([a, b])) => Lit::Cmp(op, b, a),
        (_, Ok(two)) => Lit::Call(p, two.into()),
        (_, Err(as_)) => Lit::Call(p, as_),
    })
}

fn lower_goal(g: &Goal) -> Result<Lit, FragmentReason> {
    Ok(match g {
        Goal::Match(m) => Lit::Match(lower_match(m)),
        Goal::Call(p, args) => lower_call(*p, args)?,
        Goal::Or(l, r) => Lit::Or(lower_goals(l)?, lower_goals(r)?),
        Goal::Not(b) => Lit::Neg(lower_goals(b)?),
        Goal::Pi(..) | Goal::Sigma(..) => return Err(FragmentReason::HigherOrder),
        Goal::Hyp(..) => return Err(FragmentReason::Hypothetical),
        Goal::Within(s, b) => Lit::Scoped(lower_slot(s), lower_goals(b)?),
    })
}

fn lower_goals(gs: &[Goal]) -> Result<Vec<Lit>, FragmentReason> {
    gs.iter().map(lower_goal).collect()
}

/// Lower a clause homed in `h`. The whole clause is scanned for each lowering
/// reason in precedence order before one is reported.
// @tg: implements:: [[openspec:reasoning#Datalog fragment]]
pub fn lower(h: Id, c: &Clause) -> Result<DClause, FragmentReason> {
    if let Some(r) = lower_reason(c) {
        return Err(r);
    }
    Ok(DClause {
        head: c.pred,
        args: c.args.iter().map(lower_term).collect::<Result<_, _>>()?,
        body: lower_goals(&c.body)?,
        home: h,
    })
}

/* ---------- ordered safety ---------- */

impl DTerm {
    fn push_vars(&self, out: &mut Vec<u32>) {
        if let DTerm::Var(i) = self {
            out.push(*i);
        }
    }

    fn vars(&self) -> Vec<u32> {
        let mut v = Vec::new();
        self.push_vars(&mut v);
        v
    }

    /// A non-variable term is always bound.
    fn bound_in(&self, b: &[u32]) -> bool {
        match self {
            DTerm::Var(i) => b.contains(i),
            _ => true,
        }
    }
}

impl DMatch {
    fn vars(&self) -> Vec<u32> {
        let mut v = Vec::new();
        for t in [&self.id, &self.home, &self.ty, &self.subject, &self.object].into_iter().flatten() {
            t.push_vars(&mut v);
        }
        v
    }
}

fn terms_vars(ts: &[DTerm]) -> Vec<u32> {
    let mut v = Vec::new();
    ts.iter().for_each(|t| t.push_vars(&mut v));
    v
}

impl Lit {
    /// The variables of the literal, in order, with repeats (`Lit.vars`).
    pub fn vars(&self) -> Vec<u32> {
        match self {
            Lit::Match(m) => m.vars(),
            Lit::Call(_, a) => terms_vars(a),
            Lit::Neg(b) => lits_vars(b),
            Lit::Or(l, r) => [lits_vars(l), lits_vars(r)].concat(),
            Lit::Cmp(_, a, b) => [a.vars(), b.vars()].concat(),
            Lit::Scoped(m, b) => [m.vars(), lits_vars(b)].concat(),
        }
    }
}

/// `Lit.varsL`.
pub fn lits_vars(ls: &[Lit]) -> Vec<u32> {
    ls.iter().flat_map(Lit::vars).collect()
}

impl DClause {
    pub fn head_vars(&self) -> Vec<u32> {
        terms_vars(&self.args)
    }
}

/// The variables of `vs` not in the bound set `b`.
fn unbound(b: &[u32], vs: &[u32]) -> Vec<u32> {
    vs.iter().copied().filter(|v| !b.contains(v)).collect()
}

fn cat(mut a: Vec<u32>, b: &[u32]) -> Vec<u32> {
    a.extend_from_slice(b);
    a
}

/// `x = y`: a test when both sides are bound; binds the unbound side when
/// exactly one side is an unbound variable; unsafe when neither side is bound.
// @tg: implements:: [[openspec:reasoning#Equality binds in clauses]]
fn eq_step(b: &[u32], x: &DTerm, y: &DTerm) -> (Vec<u32>, Vec<u32>) {
    match (x.bound_in(b), y.bound_in(b), x, y) {
        (true, true, _, _) => (b.to_vec(), vec![]),
        (true, false, _, DTerm::Var(j)) => (cat(b.to_vec(), &[*j]), vec![]),
        (false, true, DTerm::Var(i), _) => (cat(b.to_vec(), &[*i]), vec![]),
        _ => (b.to_vec(), unbound(b, &[x.vars(), y.vars()].concat())),
    }
}

/// One step of the left-to-right walk (`Lit.walk`): the bound set after the
/// literal, and the variables it uses before they are bound.
fn walk(outer: &[u32], b: &[u32], l: &Lit) -> (Vec<u32>, Vec<u32>) {
    match l {
        Lit::Match(m) => (cat(b.to_vec(), &m.vars()), vec![]),
        Lit::Call(_, a) => (cat(b.to_vec(), &terms_vars(a)), vec![]),
        Lit::Cmp(CmpOp::Eq, x, y) => eq_step(b, x, y),
        Lit::Cmp(_, x, y) => (b.to_vec(), unbound(b, &[x.vars(), y.vars()].concat())),
        Lit::Neg(body) => {
            let shared: Vec<u32> = lits_vars(body).into_iter().filter(|v| outer.contains(v)).collect();
            let inner = walk_l(outer, &[], b, body).1;
            (b.to_vec(), cat(unbound(b, &shared), &inner))
        }
        Lit::Or(l, r) => {
            let wl = walk_l(outer, &[], b, l);
            let wr = walk_l(outer, &[], b, r);
            let both = wl.0.into_iter().filter(|v| wr.0.contains(v)).collect();
            (both, cat(wl.1, &wr.1))
        }
        Lit::Scoped(m, body) => {
            let w = walk_l(outer, &[], b, body);
            (w.0, cat(unbound(b, &m.vars()), &w.1))
        }
    }
}

/// The walk over a conjunction (`Lit.walkL`); `pre` holds the variables of
/// the literals already walked in it.
fn walk_l(outer: &[u32], pre: &[u32], b: &[u32], ls: &[Lit]) -> (Vec<u32>, Vec<u32>) {
    match ls.split_first() {
        None => (b.to_vec(), vec![]),
        Some((l, rest)) => {
            let o = [outer, pre, &lits_vars(rest)].concat();
            let w = walk(&o, b, l);
            let w2 = walk_l(outer, &cat(pre.to_vec(), &l.vars()), &w.0, rest);
            (w2.0, cat(w.1, &w2.1))
        }
    }
}

/// The walk over a clause body, in stored order, from no bound variable (`walkBody`).
pub fn walk_body(c: &DClause) -> (Vec<u32>, Vec<u32>) {
    walk_l(&c.head_vars(), &[], &[], &c.body)
}

/// `eraseDups`: first occurrences, in order.
fn erase_dups(vs: Vec<u32>) -> Vec<u32> {
    let mut out = Vec::new();
    for v in vs {
        if !out.contains(&v) {
            out.push(v);
        }
    }
    out
}

/// The variables used by a `not`, a comparison or a scope before they are bound.
pub fn unsafe_variables(c: &DClause) -> Vec<u32> {
    erase_dups(walk_body(c).1)
}

/// The head variables no goal binds.
pub fn unsafe_head_vars(c: &DClause) -> Vec<u32> {
    erase_dups(unbound(&walk_body(c).0, &c.head_vars()))
}

/// Ordered safety (`orderedSafe.check`): no variable is used before an
/// earlier binder binds it, and every head variable is bound by the end.
// @tg: implements:: [[openspec:reasoning#Ordered safety]]
pub fn ordered_safe(c: &DClause) -> bool {
    let (b, u) = walk_body(c);
    u.is_empty() && c.head_vars().iter().all(|v| b.contains(v))
}

/// The safety reason of a lowered clause: `unsafe-variable` before `unsafe-head`.
pub fn safety_reason(c: &DClause) -> Option<FragmentReason> {
    let (b, u) = walk_body(c);
    if !u.is_empty() {
        Some(FragmentReason::UnsafeVariable)
    } else if !c.head_vars().iter().all(|v| b.contains(v)) {
        Some(FragmentReason::UnsafeHead)
    } else {
        None
    }
}

/// A clause homed in `h` is in the Datalog fragment (`inFragment.check`).
pub fn in_fragment(h: Id, c: &Clause) -> bool {
    lower(h, c).is_ok_and(|d| ordered_safe(&d))
}

/// The one reason a clause is outside the fragment: the first in precedence
/// order that applies (`reason`).
pub fn reason(h: Id, c: &Clause) -> Option<FragmentReason> {
    match lower(h, c) {
        Ok(d) => safety_reason(&d),
        Err(r) => Some(r),
    }
}

/// The `#guard`s of `Datalog.lean`'s `Examples` (ids and clauses as there).
#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::query::Shape;
    use FragmentReason::*;

    pub const LIB: Id = Id(70200);
    pub const DEPENDS_ON: Id = Id(70201);
    pub const REACH: Id = Id(70202);
    pub const P: Id = Id(70203);
    pub const Q: Id = Id(70204);
    pub const R: Id = Id(70205);
    pub const ALICE: Id = Id(70206);
    pub const KNOWS: Id = Id(70207);
    pub const KNOWS_SOMEONE: Id = Id(70208);
    pub const LONELY: Id = Id(70209);
    pub const PERSON: Id = Id(70210);
    pub const MOVE: Id = Id(70211);
    pub const WIN: Id = Id(70212);

    pub fn v(i: u32) -> Term {
        Term::Var(i)
    }
    pub fn int(i: i64) -> Term {
        Term::Val(Value::Int(i))
    }
    pub fn cl(p: Id, args: Vec<Term>, body: Vec<Goal>) -> Clause {
        Clause { pred: p, args, body }
    }
    pub fn call(p: Id, args: Vec<Term>) -> Goal {
        Goal::Call(p, args)
    }
    /// A link Match `type subject object`.
    pub fn link(t: Id, s: Slot, o: Slot) -> Goal {
        Goal::Match(MatchPat {
            id: None,
            home: None,
            ty: Some(Slot::Const(t)),
            subject: Some(s),
            object: Some(o),
            with_subtypes: false,
            shape: Some(Shape::Link),
        })
    }
    /// `reach X Y :- depends_on X Y.`
    pub fn reach1() -> Clause {
        cl(REACH, vec![v(0), v(1)], vec![link(DEPENDS_ON, Slot::Var(0), Slot::Var(1))])
    }
    /// `reach X Z :- reach X Y, depends_on Y Z.`
    pub fn reach2() -> Clause {
        cl(
            REACH,
            vec![v(0), v(1)],
            vec![call(REACH, vec![v(0), v(2)]), link(DEPENDS_ON, Slot::Var(2), Slot::Var(1))],
        )
    }
    /// `p X :- r X, not (q X).`
    pub fn neg_after() -> Clause {
        cl(P, vec![v(0)], vec![call(R, vec![v(0)]), Goal::Not(vec![call(Q, vec![v(0)])])])
    }
    /// `p X :- not (q X), r X.`
    pub fn neg_before() -> Clause {
        cl(P, vec![v(0)], vec![Goal::Not(vec![call(Q, vec![v(0)])]), call(R, vec![v(0)])])
    }
    pub fn lower_all(cs: &[Clause]) -> Vec<DClause> {
        cs.iter().filter_map(|c| lower(LIB, c).ok()).collect()
    }

    // @tg: verifies:: [[openspec:reasoning#Datalog fragment#Recursive path is in the fragment]] {level: unit}
    #[test]
    fn recursive_path_is_in_the_fragment() {
        assert!(in_fragment(LIB, &reach1()) && in_fragment(LIB, &reach2()));
    }

    // @tg: verifies:: [[openspec:reasoning#Datalog fragment#Hypothetical implication is outside]] {level: unit}
    #[test]
    fn hypothetical_implication_is_outside() {
        // `p X :- pi x\ (q x => r x).`
        let c = cl(
            P,
            vec![v(0)],
            vec![Goal::Pi(1, vec![Goal::Hyp(vec![cl(Q, vec![v(1)], vec![])], vec![call(R, vec![v(1)])])])],
        );
        assert_eq!(reason(LIB, &c), Some(HigherOrder));
        assert!(!in_fragment(LIB, &c));
    }

    // @tg: verifies:: [[openspec:reasoning#Datalog fragment#Arithmetic is outside]] {level: unit}
    #[test]
    fn arithmetic_is_outside() {
        // `p N :- q M, N is M + 1.`
        let c = cl(
            P,
            vec![v(0)],
            vec![call(Q, vec![v(1)]), call(Id(32909), vec![v(0), Term::App(Id(32910), vec![v(1), int(1)])])],
        );
        assert_eq!(reason(LIB, &c), Some(FunctionSymbol));
        assert!(!in_fragment(LIB, &c));
    }

    // @tg: verifies:: [[openspec:reasoning#Fragment reasons#The first reason in precedence is reported]] {level: unit}
    #[test]
    fn first_reason_in_precedence_is_reported() {
        // `p N :- q M, N is M + 1, !, pi x\ r x.`
        let c = cl(
            P,
            vec![v(0)],
            vec![
                call(Q, vec![v(1)]),
                call(Id(32909), vec![v(0), Term::App(Id(32910), vec![v(1), int(1)])]),
                call(builtin::CUT, vec![]),
                Goal::Pi(2, vec![call(R, vec![v(2)])]),
            ],
        );
        assert_eq!(reason(LIB, &c), Some(HigherOrder));
        assert_eq!(reason(LIB, &c).map(FragmentReason::name), Some("higher-order"));
    }

    #[test]
    fn precedence_wherever_the_constructs_stand() {
        let r = |c: Clause| reason(LIB, &c);
        assert_eq!(
            r(cl(P, vec![v(0)], vec![call(builtin::CUT, vec![]), Goal::Hyp(vec![], vec![call(R, vec![v(0)])])])),
            Some(Hypothetical)
        );
        assert_eq!(
            r(cl(P, vec![v(0)], vec![call(Id(32909), vec![v(0), int(1)]), call(builtin::CUT, vec![])])),
            Some(Cut)
        );
        assert_eq!(r(cl(P, vec![Term::App(Id(70299), vec![v(0)])], vec![call(R, vec![v(0)])])), Some(FunctionSymbol));
        assert_eq!(r(cl(P, vec![v(0)], vec![call(R, vec![Term::Lam(1, Box::new(v(1)))])])), Some(HigherOrder));
        // a lowering reason comes before a safety reason
        assert_eq!(r(cl(P, vec![v(0), v(1)], vec![call(builtin::CUT, vec![])])), Some(Cut));
        // the names, in precedence order
        let names: Vec<&str> = FragmentReason::PRECEDENCE.iter().map(|r| r.name()).collect();
        assert_eq!(
            names,
            ["higher-order", "hypothetical", "cut", "chr", "function-symbol", "unsafe-variable", "unsafe-head"]
        );
    }

    #[test]
    fn comparisons_and_here_lower() {
        // `>` and `>=` lower as swapped `<` and `=<`; `q.here` lowers to `here`
        let c = cl(
            P,
            vec![v(0)],
            vec![
                call(R, vec![v(0)]),
                call(builtin::GT, vec![v(0), int(1)]),
                Goal::Within(Slot::Const(builtin::HERE), vec![call(R, vec![Term::Const(builtin::HERE)])]),
            ],
        );
        assert_eq!(
            lower(LIB, &c).map(|d| d.body),
            Ok(vec![
                Lit::Call(R, vec![DTerm::Var(0)]),
                Lit::Cmp(CmpOp::Lt, DTerm::Val(Value::Int(1)), DTerm::Var(0)),
                Lit::Scoped(DTerm::Here, vec![Lit::Call(R, vec![DTerm::Here])]),
            ])
        );
        // `>=` swaps into `=<`; a comparison builtin with three arguments stays a Call
        let c = cl(P, vec![v(0)], vec![call(R, vec![v(0)]), call(builtin::GE, vec![v(0), int(1)])]);
        assert_eq!(
            lower(LIB, &c).map(|d| d.body[1].clone()),
            Ok(Lit::Cmp(CmpOp::Le, DTerm::Val(Value::Int(1)), DTerm::Var(0)))
        );
        let c = cl(P, vec![], vec![call(builtin::EQ, vec![int(1), int(1), int(1)])]);
        assert_eq!(
            lower(LIB, &c).map(|d| d.body),
            Ok(vec![Lit::Call(builtin::EQ, vec![DTerm::Val(Value::Int(1)); 3])])
        );
    }

    // @tg: verifies:: [[openspec:reasoning#Ordered safety#Negation after its binder is safe]] {level: unit}
    #[test]
    fn negation_after_its_binder_is_safe() {
        assert!(in_fragment(LIB, &neg_after()));
        assert_eq!(reason(LIB, &neg_after()), None);
    }

    // @tg: verifies:: [[openspec:reasoning#Ordered safety#Negation before its binder is outside the fragment]] {level: unit}
    #[test]
    fn negation_before_its_binder_is_outside() {
        assert_eq!(reason(LIB, &neg_before()), Some(UnsafeVariable));
        assert_eq!(lower(LIB, &neg_before()).map(|d| unsafe_variables(&d)), Ok(vec![0]));
    }

    // @tg: verifies:: [[openspec:reasoning#Ordered safety#Unbound head variable]] {level: unit}
    #[test]
    fn unbound_head_variable() {
        let c = cl(P, vec![v(0), v(1)], vec![call(R, vec![v(0)])]);
        assert_eq!(reason(LIB, &c), Some(UnsafeHead));
        assert_eq!(lower(LIB, &c).map(|d| unsafe_head_vars(&d)), Ok(vec![1]));
    }

    // @tg: verifies:: [[openspec:reasoning#Equality binds in clauses#Equality binds]] {level: unit}
    #[test]
    fn equality_binds() {
        // `p X :- X = alice, not (q X).`
        let c = cl(
            P,
            vec![v(0)],
            vec![call(builtin::EQ, vec![v(0), Term::Const(ALICE)]), Goal::Not(vec![call(Q, vec![v(0)])])],
        );
        assert!(in_fragment(LIB, &c));
        assert_eq!(reason(LIB, &c), None);
    }

    #[test]
    fn more_safety_cases() {
        let r = |c: Clause| reason(LIB, &c);
        // a local variable of a `not` is existential
        assert!(in_fragment(
            LIB,
            &cl(P, vec![v(0)], vec![call(R, vec![v(0)]), Goal::Not(vec![call(Q, vec![v(0), v(1)])])])
        ));
        // `!=` needs both sides bound
        assert_eq!(
            r(cl(P, vec![v(0)], vec![call(builtin::NE, vec![v(0), Term::Const(ALICE)]), call(R, vec![v(0)])])),
            Some(UnsafeVariable)
        );
        // `X = Y` with both unbound binds nothing
        assert_eq!(r(cl(P, vec![v(0)], vec![call(builtin::EQ, vec![v(0), v(1)])])), Some(UnsafeVariable));
        // a scope variable must be bound before `M |- G`
        assert_eq!(
            r(cl(P, vec![v(0)], vec![Goal::Within(Slot::Var(1), vec![call(R, vec![v(0)])]), call(R, vec![v(1)])])),
            Some(UnsafeVariable)
        );
        assert!(in_fragment(
            LIB,
            &cl(P, vec![v(0)], vec![call(R, vec![v(1)]), Goal::Within(Slot::Var(1), vec![call(R, vec![v(0)])])])
        ));
        // `;` binds what both branches bind
        assert!(in_fragment(LIB, &cl(P, vec![v(0)], vec![Goal::Or(vec![call(Q, vec![v(0)])], vec![call(R, vec![v(0)])])])));
        assert_eq!(
            r(cl(P, vec![v(0)], vec![Goal::Or(vec![call(Q, vec![v(0)])], vec![call(R, vec![v(1)])])])),
            Some(UnsafeHead)
        );
    }

    /// A variable used before its binder is unsafe even when every head
    /// variable ends up bound (cargo-mutants: `&&` in `ordered_safe`).
    #[test]
    fn early_use_is_unsafe_even_with_a_bound_head() {
        let d = lower(LIB, &neg_before()).unwrap();
        assert!(unsafe_head_vars(&d).is_empty());
        assert!(!ordered_safe(&d));
        assert!(ordered_safe(&lower(LIB, &neg_after()).unwrap()));
    }
}

/// Tests that kill the mutants of the first `metastrudel-core` run (add-reasoning 5.4).
#[cfg(test)]
mod mutant_tests {
    use super::tests::*;
    use super::*;

    // kills `is_arith` → false: an arithmetic builtin is a function symbol
    #[test]
    fn an_arithmetic_call_is_a_function_symbol() {
        let c = cl(P, vec![], vec![call(builtin::ARITHMETIC[0], vec![v(0)])]);
        assert_eq!(lower_reason(&c), Some(FragmentReason::FunctionSymbol));
        assert_eq!(lower(LIB, &c).unwrap_err(), FragmentReason::FunctionSymbol);
    }

    // kills `term_reasons` → (): a function symbol or a lambda in a head argument is found
    #[test]
    fn terms_with_functions_or_lambdas_are_found() {
        let app = cl(P, vec![Term::App(Q, vec![v(0)])], vec![]);
        assert_eq!(lower_reason(&app), Some(FragmentReason::FunctionSymbol));
        let lam = cl(P, vec![Term::Lam(0, Box::new(v(0)))], vec![]);
        assert_eq!(lower_reason(&lam), Some(FragmentReason::HigherOrder));
        let nested = cl(P, vec![Term::App(Q, vec![Term::Lam(0, Box::new(v(0)))])], vec![]);
        assert_eq!(lower_reason(&nested), Some(FragmentReason::HigherOrder));
        assert_eq!(lower_reason(&cl(P, vec![v(0), int(1)], vec![])), None);
    }

    // kills `unsafe_variables` → vec![0]: the unsafe variables are the ones read before they are bound
    #[test]
    fn unsafe_variables_are_named() {
        let unsafe_c = cl(P, vec![v(3)], vec![Goal::Not(vec![call(Q, vec![v(3)])])]);
        assert_eq!(unsafe_variables(&lower(LIB, &unsafe_c).unwrap()), vec![3]);
        let safe_c = cl(P, vec![v(0)], vec![call(Q, vec![v(0)])]);
        assert!(unsafe_variables(&lower(LIB, &safe_c).unwrap()).is_empty());
    }
}
