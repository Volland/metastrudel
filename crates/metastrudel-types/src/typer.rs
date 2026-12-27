//! M1's derived typing over a read view, for the reasoners (add-reasoning
//! design D13): [`ViewTyper`] implements the core's [`Typer`] by reading the
//! view's visible Elements into a [`Present`] and calling [`typed`] with the
//! scope's Context as the carrier, as Lean's `ofB` does; the explicit
//! [`ExtJudgment`] maps to [`holds_none`] (`of`, ADR 0071) or [`holds_all`]
//! (the FastChecker). [`has_external`] and [`external_under_negation`] give
//! the reasoners `hasExternalB` and `extUnderNegHit` of
//! `lean/Metastrudel/Datalog/Route.lean` over a view.

use crate::sig::{Memo, Ps};
use crate::typed::{holds_all, holds_none, preds, reach_refines, typed, ExtJudge, Pred};
use metastrudel_core::kernel::Present;
use metastrudel_core::reason::route::{ext_under_neg_hit, neg_of_types};
use metastrudel_core::reason::{ExtJudgment, RuleBase, Typer};
use metastrudel_core::{AsOf, Element, Id, ReadView, ScanPattern, StoreError, Term};
use std::sync::{Mutex, MutexGuard};

/// The visible Elements of a view, in id order (a store fault is an `Err`).
pub fn visible(view: &dyn ReadView) -> Result<Vec<Element>, StoreError> {
    let mut es = view.scan_all(&ScanPattern::default())?;
    es.sort_by_key(|e| e.id);
    Ok(es)
}

/// The judgment `typed` takes for an [`ExtJudgment`].
pub fn judge(ext: ExtJudgment) -> ExtJudge<'static> {
    match ext {
        ExtJudgment::HoldsNone => &holds_none,
        ExtJudgment::HoldsAll => &holds_all,
    }
}

/// `hasExternalB`: `t` has an External refinement on itself or on a type it refines.
pub fn has_external(s: &Ps, t: Id) -> bool {
    reach_refines(s, t)
        .iter()
        .any(|&r| preds(s, r).iter().any(|p| matches!(p, Pred::External(..))))
}

/// `extUnderNegHit` over a view: the first `not` of the rule base or its
/// goal that reaches an `of` whose type has an External refinement in the
/// view, as the predicate holding the `not` and the type. The view's
/// Elements stand in id order where Lean reads them in view order.
pub fn external_under_negation(
    rb: &RuleBase,
    view: &dyn ReadView,
) -> Result<Option<(Id, Id)>, StoreError> {
    // no `not` reaches an `of`: no view can hold a hit, so none is read
    if neg_of_types(rb).is_empty() {
        return Ok(None);
    }
    let present = Present::new(visible(view)?);
    let s = Ps::new(&present);
    let ids: Vec<Id> = present.elems.iter().map(|e| e.id).collect();
    Ok(ext_under_neg_hit(rb, &ids, &|t| has_external(&s, t)))
}

/// The Elements read from one view, and what typing derived from them.
struct Snapshot {
    view: (usize, AsOf),
    present: Present,
    memo: Memo,
}

/// M1's `typed` over a read view, for one solve.
///
/// It reads the view's visible Elements once, the first time it is called
/// with that view, and keeps them, with typing's memo tables, until the next
/// solve begins ([`Typer::begin_solve`]). A view does not change or move while
/// a solve borrows it, so its address and as-of name it for that long; a call
/// with another view reads that view instead. `metastrudel-engine`'s
/// `RoutedReasoner` makes one per solve and hands it to the Datalog engine.
// @tg: implements:: [[decisions#A typer keeps its reading for one solve]]
// @tg: implements:: [[openspec:reasoning#Typing predicate evaluation]]
// @tg: implements:: [[openspec:reasoning#Typer takes an explicit External judgment]]
#[derive(Default)]
pub struct ViewTyper {
    snap: Mutex<Option<Snapshot>>,
}

impl ViewTyper {
    pub fn new() -> ViewTyper {
        ViewTyper::default()
    }

    fn lock(&self) -> MutexGuard<'_, Option<Snapshot>> {
        self.snap.lock().unwrap_or_else(|e| e.into_inner())
    }
}

// @tg: implements:: [[openspec:certified-checking#Typing in queries ignores Verdicts]]
impl Typer for ViewTyper {
    fn begin_solve(&self) {
        *self.lock() = None;
    }

    fn typed(
        &self,
        view: &(dyn ReadView + Sync),
        ctx: Id,
        t: &Term,
        ty: Id,
        ext: ExtJudgment,
    ) -> Result<bool, StoreError> {
        let key = (
            view as *const (dyn ReadView + Sync) as *const () as usize,
            view.as_of(),
        );
        let mut g = self.lock();
        if g.as_ref().is_none_or(|s| s.view != key) {
            *g = Some(Snapshot {
                view: key,
                present: Present::new(visible(view)?),
                memo: Memo::default(),
            });
        }
        let snap = g.as_mut().expect("filled above");
        // the tables hold facts of the present set alone, never an External judgment
        let s = Ps::resume(&snap.present, std::mem::take(&mut snap.memo));
        let r = typed(judge(ext), &s, ctx, ctx, t, ty);
        snap.memo = s.into_memo();
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use metastrudel_core::prelude as p;
    use metastrudel_core::query::engine::builtin;
    use metastrudel_core::query::{Clause, Goal, Term as QTerm};
    use metastrudel_core::reason::RClause;
    use metastrudel_core::store::{IndexKey, Scan, Stats};
    use metastrudel_core::{kernel, Interval, Value};

    /// A hand-built view: every Element visible.
    struct ListView(Vec<Element>);

    impl Stats for ListView {
        fn versions(&self) -> u64 {
            self.0.len() as u64
        }
        fn estimate(&self, _: &ScanPattern) -> u64 {
            self.0.len() as u64
        }
        fn distinct(&self, _: IndexKey) -> u64 {
            1
        }
    }

    impl ReadView for ListView {
        fn as_of(&self) -> AsOf {
            AsOf::Tx(0)
        }
        fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
            Ok(self.0.iter().find(|e| e.id == id).cloned())
        }
        fn scan<'a>(&'a self, pat: &ScanPattern) -> Scan<'a> {
            let v = Present::new(self.0.clone());
            let pat = pat.clone();
            let out: Vec<Element> = self
                .0
                .iter()
                .filter(|e| kernel::matches(&v, &pat, e))
                .cloned()
                .collect();
            Box::new(out.into_iter().map(Ok))
        }
    }

    /// A view whose every read faults.
    struct Faulty;
    impl Stats for Faulty {
        fn versions(&self) -> u64 {
            0
        }
        fn estimate(&self, _: &ScanPattern) -> u64 {
            0
        }
        fn distinct(&self, _: IndexKey) -> u64 {
            1
        }
    }
    impl ReadView for Faulty {
        fn as_of(&self) -> AsOf {
            AsOf::Tx(0)
        }
        fn get(&self, _: Id) -> Result<Option<Element>, StoreError> {
            Err(StoreError::Poisoned)
        }
        fn scan<'a>(&'a self, _: &ScanPattern) -> Scan<'a> {
            Box::new(std::iter::once(Err(StoreError::Poisoned)))
        }
    }

    const TEAM42: Id = Id(70300);
    const EMAIL_T: Id = Id(70315);
    const VALID_EMAIL: Id = Id(70316);
    const SUSPICIOUS: Id = Id(70317);
    const LIB: Id = Id(70200);

    fn el(id: Id, ty: Id, link: Option<(Id, Term)>) -> Element {
        Element {
            id,
            home: p::ROOT,
            ty,
            link,
            valid: Interval::ALWAYS,
            tx: Interval::ALWAYS,
        }
    }

    /// `emailG` of `Datalog/Tests.lean`: Email refines Str with
    /// `External(validEmail)`, and a Context team42.
    fn email_view() -> ListView {
        let mut es = p::prelude();
        es.extend([
            el(TEAM42, p::CONTEXT, None),
            el(EMAIL_T, p::TYPE, None),
            el(VALID_EMAIL, p::TYPE, None),
            el(
                Id(70340),
                p::REFINES,
                Some((EMAIL_T, Term::Ref(crate::typed::STR))),
            ),
            el(
                Id(70341),
                crate::typed::EXT_LINK_TYPE,
                Some((EMAIL_T, Term::Ref(VALID_EMAIL))),
            ),
        ]);
        ListView(es)
    }

    fn email() -> Term {
        Term::Val(Value::Str("a@b.c".into()))
    }

    /// A second solve may get a view at the address, and with the as-of, of a view that is gone.
    // @tg: verifies:: [[openspec:reasoning#Typing predicate evaluation#A solve reads its own view]] {level: unit}
    #[test]
    fn a_new_solve_reads_its_own_view() {
        let t = ViewTyper::new();
        let mut view = email_view();
        let ask = |v: &ListView| t.typed(v, TEAM42, &email(), EMAIL_T, ExtJudgment::HoldsAll).unwrap();
        t.begin_solve();
        assert!(ask(&view));
        view.0.retain(|e| e.id != EMAIL_T && e.link.as_ref().is_none_or(|l| l.0 != EMAIL_T));
        t.begin_solve();
        assert!(!ask(&view), "the type is gone from the second view");
    }

    // @tg: verifies:: [[openspec:reasoning#Typer takes an explicit External judgment#Rust Typer fails closed on an External predicate]] {level: unit}
    #[test]
    fn rust_typer_fails_closed_on_an_external_predicate() {
        let view = email_view();
        let t = ViewTyper::new();
        // as `of` calls it: no External predicate holds, so "a@b.c" is not an Email
        assert_eq!(
            t.typed(&view, TEAM42, &email(), EMAIL_T, ExtJudgment::HoldsNone),
            Ok(false)
        );
        // as the FastChecker calls it: every External predicate holds (and is deferred)
        assert_eq!(
            t.typed(&view, TEAM42, &email(), EMAIL_T, ExtJudgment::HoldsAll),
            Ok(true)
        );
        // the base type holds either way
        assert_eq!(
            t.typed(
                &view,
                TEAM42,
                &email(),
                crate::typed::STR,
                ExtJudgment::HoldsNone
            ),
            Ok(true)
        );
        // in Root (the scope All)
        assert_eq!(
            t.typed(&view, p::ROOT, &email(), EMAIL_T, ExtJudgment::HoldsNone),
            Ok(false)
        );
    }

    #[test]
    fn a_store_fault_is_an_error_not_false() {
        let t = ViewTyper::new();
        assert_eq!(
            t.typed(&Faulty, TEAM42, &email(), EMAIL_T, ExtJudgment::HoldsNone),
            Err(StoreError::Poisoned)
        );
    }

    // @tg: verifies:: [[openspec:reasoning#External refinements under negation are refused#External refinement under negation is refused]] {level: unit}
    #[test]
    fn external_refinement_under_negation_is_refused() {
        // `suspicious X :- str X, not (email X).`
        let here = QTerm::Const(builtin::HERE);
        let of = |ty: Id| {
            Goal::Call(
                builtin::OF,
                vec![here.clone(), QTerm::Var(0), QTerm::Const(ty)],
            )
        };
        let clause = Clause {
            pred: SUSPICIOUS,
            args: vec![QTerm::Var(0)],
            body: vec![of(crate::typed::STR), Goal::Not(vec![of(EMAIL_T)])],
        };
        let goal = Clause {
            pred: Id(70314),
            args: vec![QTerm::Var(0)],
            body: vec![Goal::Call(SUSPICIOUS, vec![QTerm::Var(0)])],
        };
        let rb = RuleBase::from_clauses(goal.clone(), vec![RClause { home: LIB, clause }]);
        let view = email_view();
        assert_eq!(
            external_under_negation(&rb, &view),
            Ok(Some((SUSPICIOUS, EMAIL_T)))
        );
        assert_eq!(
            external_under_negation(&RuleBase::from_clauses(goal.clone(), vec![]), &view),
            Ok(None)
        );
        // without a `not` over `of` the view is not read, so its faults do not matter
        assert_eq!(external_under_negation(&RuleBase::from_clauses(goal, vec![]), &Faulty), Ok(None));
        assert!(external_under_negation(&rb, &Faulty).is_err());
        let present = Present::new(visible(&view).unwrap());
        let s = Ps::new(&present);
        assert!(has_external(&s, EMAIL_T) && !has_external(&s, crate::typed::STR));
    }
}
