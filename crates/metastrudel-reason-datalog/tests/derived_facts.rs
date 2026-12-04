//! Derived facts are not stored (add-reasoning task 7.4): a recursive solve
//! on the Datalog reasoner leaves the store's last commit time and its version
//! count unchanged. `RoutedReasoner`'s half is in
//! `metastrudel-engine/tests/derived_facts.rs`; lean-elpi's is gated.

use metastrudel_core::kernel::{Delta, Op};
use metastrudel_core::prelude as p;
use metastrudel_core::query::engine::Slot;
use metastrudel_core::query::{
    Clause, Goal as QGoal, MatchPat, Shape as QShape, Slot as QSlot, Term as QTerm,
};
use metastrudel_core::reason::{
    Budget, BudgetMeter, CancelToken, Goal, Outcome, RClause, Reasoner, RuleBase,
};
use metastrudel_core::store::Stats;
use metastrudel_core::{AsOf, Id, NewElement, OpenStore, Scope, Store, Term};
use metastrudel_reason_datalog::DatalogReasoner;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors;
use metastrudel_store_mem::MemStore;
use metastrudel_types::ViewTyper;
use std::sync::Arc;

const LIB: Id = Id(76000);
const DEPENDS_ON: Id = Id(76001);
const NODE: Id = Id(76002);
const TEAM42: Id = Id(76003);
const REACH: Id = Id(76010);

fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid: None,
    })
}

/// `depends_on S O`, with S and O variables.
fn depends_on(s: u32, o: u32) -> QGoal {
    QGoal::Match(MatchPat {
        id: None,
        home: None,
        ty: Some(QSlot::Const(DEPENDS_ON)),
        subject: Some(QSlot::Var(s)),
        object: Some(QSlot::Var(o)),
        with_subtypes: false,
        shape: Some(QShape::Link),
    })
}

// @tg: verifies:: [[openspec:reasoning#Derived facts are not stored#A solve writes nothing]] {level: integration}
#[test]
fn a_datalog_solve_writes_nothing() {
    let h = Harness::new(&|clock| {
        <MemStore as OpenStore>::open(clock, vectors::hash_named("blake3").unwrap())
    });
    let schema: Delta = vec![
        atom(LIB, p::ROOT, p::CONTEXT),
        atom(DEPENDS_ON, p::ROOT, p::LINK_TYPE),
        atom(NODE, p::ROOT, p::TYPE),
        atom(TEAM42, p::ROOT, p::CONTEXT),
    ];
    h.commit(&schema, 100).unwrap();
    let node = |i: u128| Id(76100 + i);
    let mut data: Delta = (0..=20).map(|i| atom(node(i), TEAM42, NODE)).collect();
    data.extend((0..20).map(|i| {
        Op::Assert(NewElement {
            id: Id(76500 + i),
            home: TEAM42,
            ty: DEPENDS_ON,
            link: Some((node(i), Term::Ref(node(i + 1)))),
            valid: None,
        })
    }));
    h.commit(&data, 200).unwrap();

    let reach = |args: [u32; 2], body| Clause {
        pred: REACH,
        args: args.map(QTerm::Var).to_vec(),
        body,
    };
    let goal = Goal {
        pred: REACH,
        args: vec![Slot::Var(0), Slot::Var(1)],
    };
    let rules = RuleBase::from_clauses(
        goal.clause(),
        vec![
            RClause {
                home: LIB,
                clause: reach([0, 1], vec![depends_on(0, 1)]),
            },
            RClause {
                home: LIB,
                clause: reach(
                    [0, 2],
                    vec![
                        QGoal::Call(REACH, vec![QTerm::Var(0), QTerm::Var(1)]),
                        depends_on(1, 2),
                    ],
                ),
            },
        ],
    );

    let last = h.store.last_commit();
    let versions = h.store.view(AsOf::Now).unwrap().versions();
    let view = h.store.view(AsOf::Tx(last)).unwrap();
    let meter = BudgetMeter::new(Budget::default());
    let sol = DatalogReasoner::new(Arc::new(ViewTyper::new()))
        .solve(
            &rules,
            &goal,
            Scope::Ctx(TEAM42),
            &view,
            &meter,
            &CancelToken::new(),
        )
        .unwrap();
    assert_eq!((sol.outcome, sol.answers.len()), (Outcome::Complete, 210));
    drop(view);
    assert_eq!(h.store.last_commit(), last);
    assert_eq!(h.store.view(AsOf::Now).unwrap().versions(), versions);
}
