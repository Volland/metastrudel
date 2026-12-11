//! A checker that solves on lean-elpi against the post-delta view (add-reasoning 7.4,
//! [[openspec:reasoning#Reasoning over a post-delta view]]): the rule base is supplied by the
//! checker itself, not reached from a stored goal, and the solve sees the elements the delta
//! asserts. A solve writes nothing: the store's last commit and version count stay as they were.

use metastrudel_core::kernel::{Delta, Op, Rule, Source, TypingRuleId, Violation};
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::query::{Clause, Goal as QGoal, MatchPat, Slot as QSlot, Term as QTerm};
use metastrudel_core::reason::{
    BudgetMeter, CancelToken, Goal, Outcome, RClause, Reasoner, RuleBase, SUPPLIED,
};
use metastrudel_core::store::{Checker, PostDeltaView, Stats};
use metastrudel_core::{Id, NewElement, OpenStore, Scope, Store};
use metastrudel_reason_elpi::ElpiReasoner;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;

const FORBIDDEN: Id = Id(77_001);
const CTX: Id = Id(77_002);
const BAD: Id = Id(77_003);

fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid: None,
    })
}

/// `bad X :- el X _ Forbidden _ _.`, supplied by the checker.
fn rules() -> RuleBase {
    let clause = Clause {
        pred: BAD,
        args: vec![QTerm::Var(0)],
        body: vec![QGoal::Match(MatchPat {
            id: Some(QSlot::Var(0)),
            home: None,
            ty: Some(QSlot::Const(FORBIDDEN)),
            subject: None,
            object: None,
            with_subtypes: false,
            shape: None,
        })],
    };
    let goal = Goal {
        pred: BAD,
        args: vec![Slot::Var(0)],
    }
    .clause();
    RuleBase::from_clauses(
        goal,
        vec![RClause {
            home: SUPPLIED,
            clause,
        }],
    )
}

/// Vetoes a commit when `bad X` holds in the post-delta view, one violation per such element.
struct BadChecker;

impl Checker for BadChecker {
    fn name(&self) -> &str {
        "elpi-test-checker"
    }
    fn check_delta(&self, view: &PostDeltaView<'_>, _delta: &Delta) -> Vec<Violation> {
        let goal = Goal {
            pred: BAD,
            args: vec![Slot::Var(0)],
        };
        let s = ElpiReasoner::new()
            .unwrap()
            .forced()
            .solve(
                &rules(),
                &goal,
                Scope::All,
                view,
                &BudgetMeter::default(),
                &CancelToken::new(),
            )
            .expect("the checker's solve");
        assert_eq!(s.outcome, Outcome::Complete);
        s.answers
            .iter()
            .filter_map(|a| match &a[0] {
                metastrudel_core::Term::Ref(x) => Some(Violation {
                    source: Source::Checker(self.name().into()),
                    rule: Rule::Typing(TypingRuleId::AllowedType),
                    elements: vec![*x],
                    context: None,
                }),
                _ => None,
            })
            .collect()
    }
}

fn harness() -> Harness<MemStore> {
    let h = Harness::new(&|clock| {
        <MemStore as OpenStore>::open(clock, vectors::hash_named("blake3").unwrap())
    });
    h.commit(
        &[
            atom(FORBIDDEN, p::ROOT, p::TYPE),
            atom(CTX, p::ROOT, p::CONTEXT),
            atom(Id(77_010), CTX, p::NODE),
        ],
        100,
    )
    .expect("the base commits");
    h
}

// @tg: verifies:: [[openspec:reasoning#Reasoning over a post-delta view#Test checker uses the post-delta view]] {level: integration}
#[test]
fn a_checker_solves_on_lean_elpi_against_the_post_delta_view_and_vetoes() {
    let h = harness();
    let before = h.store.last_commit();
    // a delta that asserts an element for which `bad` holds: the checker sees it and the commit is rejected
    let vs = h
        .commit_with(&[atom(Id(77_020), CTX, FORBIDDEN)], 200, &BadChecker)
        .expect_err("the commit is rejected");
    assert_eq!(vs.len(), 1);
    assert_eq!(
        vs[0].elements,
        vec![Id(77_020)],
        "the asserted element is the violation"
    );
    assert_eq!(
        h.store.last_commit(),
        before,
        "a rejected commit leaves the store as it was"
    );
    // a delta that holds nothing forbidden is accepted by the same checker
    h.commit_with(&[atom(Id(77_021), CTX, p::NODE)], 200, &BadChecker)
        .expect("an innocent delta commits");
}

// @tg: verifies:: [[openspec:reasoning#Derived facts are not stored#A solve writes nothing]] {level: integration}
#[test]
fn a_lean_elpi_solve_writes_nothing() {
    let h = harness();
    h.commit(&[atom(Id(77_030), CTX, FORBIDDEN)], 150)
        .expect("a forbidden element, no checker");
    let at = vectors::resolve(
        h.store.last_commit(),
        &vectors::AsOfSpec {
            tx: None,
            valid: None,
        },
    )
    .unwrap();
    let view = h.store.view(at).unwrap();
    let (last, versions) = (h.store.last_commit(), view.versions());
    let goal = Goal {
        pred: BAD,
        args: vec![Slot::Var(0)],
    };
    let s = ElpiReasoner::new()
        .unwrap()
        .forced()
        .solve(
            &rules(),
            &goal,
            Scope::All,
            &view,
            &BudgetMeter::default(),
            &CancelToken::new(),
        )
        .expect("a solve");
    assert_eq!(s.answers.len(), 1);
    assert_eq!(
        (h.store.last_commit(), view.versions()),
        (last, versions),
        "nothing was written"
    );
}
