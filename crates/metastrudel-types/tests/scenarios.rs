//! The FastChecker scenarios of `lean/Metastrudel/FastCheck.lean` (`Fx`),
//! replayed through the Rust mirror on candidates built by `kernel::mk_cand`.
//! Each `check` also runs `completeOn`: the graph before is typed-well-formed,
//! no Context or Signature outside `affected` changes its judgment, and
//! `fast_check` equals `full_check`. The store-level scenarios are in
//! `metastrudel-store-mem/tests/fast_checker.rs`.

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{self, Cand, Delta, Graph};
use metastrudel_core::prelude::prelude_graph;
use metastrudel_core::{Id, Term, Value, Violation};
use metastrudel_types::fixture::*;
use metastrudel_types::rules::{closed_b, closed_contexts, refinement_violations, signatures};
use metastrudel_types::sig::{closure, dedup_ids, Ps};
use metastrudel_types::typed::{holds_all, holds_none, typed, ExtMode};
use metastrudel_types::*;

type V = (String, Vec<u128>, Option<u128>);

fn to_v(x: &Violation) -> V {
    (
        x.rule.name().to_string(),
        x.elements.iter().map(|i| i.0).collect(),
        x.context.map(|c| c.0),
    )
}

fn v(r: &str, es: &[u128], ctx: Option<u128>) -> V {
    (r.to_string(), es.to_vec(), ctx)
}

/// `Fx.candOf`: the WHEN candidate, if it is kernel-clean.
fn cand_of(steps: &[Delta], w: &[kernel::Op]) -> Option<Cand> {
    let g = graph_of(steps)?;
    let t = kernel::tx_time(&g, clock(steps.len() + 1));
    let c = kernel::mk_cand(blake3, &g, w, t);
    c.violations().is_empty().then_some(c)
}

fn aff(steps: &[Delta], w: &[kernel::Op]) -> Option<Vec<u128>> {
    cand_of(steps, w).map(|c| affected(&Cv::of(&c)).iter().map(|i| i.0).collect())
}

fn fast(steps: &[Delta], w: &[kernel::Op]) -> Option<Vec<V>> {
    cand_of(steps, w).map(|c| fast_check(&Cv::of(&c)).iter().map(to_v).collect())
}

/// `Fx.completeOn`.
fn complete_on(c: &Cand) -> bool {
    let cv = Cv::of(c);
    let mut cands = closed_contexts(&cv.g);
    cands.extend(signatures(&cv.g));
    cands.extend(closed_contexts(&cv.p));
    cands.extend(signatures(&cv.p));
    let a = affected(&cv);
    full_check_s(&cv.g).is_empty()
        && dedup_ids(cands)
            .into_iter()
            .all(|m| a.contains(&m) || judged(&cv.g, m) == judged(&cv.p, m))
        && (ref_touched(&cv) || refinement_violations(&cv.g) == refinement_violations(&cv.p))
        && fast_check(&cv) == full_check(&cv)
}

fn check(steps: &[Delta], w: &[kernel::Op]) -> bool {
    cand_of(steps, w).is_some_and(|c| complete_on(&c))
}

/// `Fx.runC`: replay `(delta, checker)` steps from the prelude; the FastChecker
/// by `fast_check_after`, any other name by the no-op Checker. A failed commit
/// leaves the state unchanged.
fn run_c(steps: &[(Delta, &str)]) -> ((Graph, Option<String>), Vec<Vec<V>>) {
    let mut g = prelude_graph();
    let mut last: Option<String> = None;
    let mut outs = Vec::new();
    for (i, (d, chk)) in steps.iter().enumerate() {
        let r = kernel::evaluate(blake3, &g, d, clock(i)).and_then(|(c, changes)| {
            if *chk == "fast" {
                let vs = fast_check_after(last.as_deref(), &Cv::of(&c));
                if !vs.is_empty() {
                    return Err(vs);
                }
            }
            Ok((c, changes))
        });
        match r {
            Ok((c, changes)) => {
                if changes {
                    g = c.post;
                }
                last = Some(chk.to_string());
                outs.push(vec![]);
            }
            Err(vs) => outs.push(vs.iter().map(to_v).collect()),
        }
    }
    ((g, last), outs)
}

/* ---------- Affected contexts ---------- */

// @tg: verifies:: [[openspec:typing#Affected contexts#Data write in another context]] {level: unit}
#[test]
fn data_write_in_another_context() {
    let given = [vec![conf42(), conf7()]];
    let w = [atom(73310, TEAM7, PERSON)];
    assert_eq!(aff(&given, &w), Some(vec![TEAM7]));
    assert!(check(&given, &w));
}

// @tg: verifies:: [[openspec:typing#Affected contexts#Rule change reaches every conforming context]] {level: unit}
#[test]
fn rule_change_reaches_every_conforming_context() {
    let given = [vec![
        conf42(),
        conf7(),
        link(73320, LIB, 19, SQUAD, r(TEAM)),
        atom(73321, LIB, 10),
        link(73322, 73321, 18, 73321, r(SQUAD)),
    ]];
    let w = [link(73323, TEAM, 16, OWNER, str("1..1"))];
    assert_eq!(
        aff(&given, &w),
        Some(vec![TEAM, SQUAD, TEAM7, TEAM42, 73321])
    );
    assert!(check(&given, &w));
}

// @tg: verifies:: [[openspec:typing#Affected contexts#Membership link marks its subject]] {level: unit}
#[test]
fn membership_link_marks_its_subject() {
    let w = [link(73330, HR, 11, TEAM42, r(R2D2))];
    assert_eq!(aff(&[], &w), Some(vec![HR, TEAM42]));
    assert!(check(&[], &w));
}

// @tg: verifies:: [[openspec:typing#Affected contexts#Subtype change reaches contexts that name the supertype]] {level: unit}
#[test]
fn subtype_change_reaches_contexts_that_name_the_supertype() {
    let given = [vec![
        link(73340, TEAM, 15, OWNER, r(PERSON)),
        conf42(),
        atom(73341, LIB, 2),
    ]];
    let w = [link(73342, LIB, 12, 73341, r(PERSON))];
    assert_eq!(aff(&given, &w), Some(vec![LIB, TEAM, TEAM42]));
    assert!(check(&given, &w));
}

const AGE_T: u128 = 72900;
const ADULT: u128 = 72920;

fn age_ref_int() -> Vec<kernel::Op> {
    vec![atom(AGE_T, LIB, 2), link(72901, LIB, 13, AGE_T, r(22))]
}

fn adult_ref_age() -> Vec<kernel::Op> {
    let mut d = age_ref_int();
    d.extend([
        link(72940, LIB, 29, AGE_T, int(0)),
        atom(ADULT, LIB, 2),
        link(72950, LIB, 13, ADULT, r(AGE_T)),
        link(72951, LIB, 29, ADULT, int(18)),
    ]);
    d
}

// @tg: verifies:: [[openspec:typing#Affected contexts#Refinement change reaches refined subtypes]] {level: unit}
#[test]
fn refinement_change_reaches_refined_subtypes() {
    let mut first = adult_ref_age();
    first.extend([link(73350, TEAM, 15, AGE, r(ADULT)), conf42()]);
    let given = [first, vec![link(73351, TEAM42, AGE, ALICE, int(20))]];
    let w = [link(73352, LIB, 30, AGE_T, int(10))];
    assert!(aff(&given, &w).unwrap().contains(&TEAM42));
    assert_eq!(
        fast(&given, &w),
        Some(vec![v("range", &[73351, 73350], Some(TEAM42))])
    );
    assert!(check(&given, &w));
}

/* ---------- FastChecker verdict ---------- */

// @tg: verifies:: [[openspec:typing#FastChecker verdict#Rejection names only affected contexts]] {level: unit}
#[test]
fn rejection_names_only_affected_contexts() {
    let given = [vec![card11(), conf42(), conf7()]];
    let w = [
        link(73300, TEAM7, OWNER, OWNS7, r(ALICE)),
        link(73301, TEAM7, OWNER, OWNS7, r(BOB)),
    ];
    assert_eq!(
        fast(&given, &w),
        Some(vec![v("card", &[OWNS7, 72002], Some(TEAM7))])
    );
    assert!(check(&given, &w));
}

// @tg: verifies:: [[openspec:typing#FastChecker verdict#Acceptance keeps every closed context conforming]] {level: unit}
#[test]
fn acceptance_keeps_every_closed_context_conforming() {
    let steps: Vec<(Delta, &str)> = vec![
        (fixture(), "fast"),
        (vec![card11(), conf42()], "fast"),
        (
            vec![
                atom(73390, TEAM42, OWNS),
                link(73391, TEAM42, OWNER, 73390, r(ALICE)),
            ],
            "fast",
        ),
        (vec![link(73392, TEAM42, OWNER, 73390, r(BOB))], "fast"),
        (vec![conf7()], "fast"),
    ];
    let ((g, _), outs) = run_c(&steps);
    assert_eq!(
        outs,
        vec![
            vec![],
            vec![],
            vec![],
            vec![v("card", &[73390, 72002], Some(TEAM42))],
            vec![]
        ]
    );
    assert!(typing_violations(&kernel::Present::new(kernel::live_set(&g))).is_empty());
}

fn noop_run() -> Vec<(Delta, &'static str)> {
    vec![
        (fixture(), "fast"),
        (vec![card11(), conf42()], "fast"),
        (
            vec![
                link(73360, TEAM42, OWNER, OWNS7, r(ALICE)),
                link(73361, TEAM42, OWNER, OWNS7, r(BOB)),
            ],
            "none",
        ),
        (vec![atom(73362, TEAM7, PERSON)], "fast"),
    ]
}

// @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Violations left by a no-op commit are found]] {level: unit}
#[test]
fn violations_left_by_a_noop_commit_are_found() {
    assert_eq!(
        run_c(&noop_run()).1,
        vec![
            vec![],
            vec![],
            vec![],
            vec![v("card", &[OWNS7, 72002], Some(TEAM42))]
        ]
    );
}

// @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Back to incremental checking]] {level: unit}
#[test]
fn back_to_incremental_checking() {
    let mut steps = noop_run();
    steps.push((vec![retract(73361)], "fast"));
    let ((g, last), outs) = run_c(&steps);
    assert_eq!(outs.last(), Some(&vec![]));
    assert_eq!(last.as_deref(), Some("fast"));
    let c = kernel::mk_cand(
        blake3,
        &g,
        &[atom(73363, TEAM7, PERSON)],
        kernel::tx_time(&g, 1000),
    );
    assert_eq!(affected(&Cv::of(&c)), vec![Id(TEAM7)]);
    assert!(fast_check_after(last.as_deref(), &Cv::of(&c)).is_empty());
}

/* ---------- Reachable graphs, closing and opening, rebinding ---------- */

// @tg: verifies:: [[openspec:typing#Reachable graphs are typed-well-formed#Fresh store is typed-well-formed]] {level: unit}
#[test]
fn fresh_store_is_typed_well_formed() {
    let g = prelude_graph();
    let c = kernel::mk_cand(blake3, &g, &[], 1);
    let cv = Cv::of(&c);
    assert!(closed_contexts(&cv.p).is_empty() && signatures(&cv.p).is_empty());
    assert!(fast_check(&cv).is_empty() && full_check(&cv).is_empty());
}

// @tg: verifies:: [[openspec:typing#Closing and opening a context#Closing a context with bad data is rejected]] {level: unit}
#[test]
fn closing_a_context_with_bad_data_is_rejected() {
    let given = [vec![
        card11(),
        atom(73000, TEAM7, OWNS),
        link(73001, TEAM7, OWNER, 73000, r(ALICE)),
        link(73002, TEAM7, OWNER, 73000, r(BOB)),
    ]];
    assert_eq!(
        fast(&given, &[conf7()]),
        Some(vec![v("card", &[73000, 72002], Some(TEAM7))])
    );
    assert!(check(&given, &[conf7()]));
}

// @tg: verifies:: [[openspec:typing#Closing and opening a context#Opening a context]] {level: unit}
#[test]
fn opening_a_context() {
    let given = [
        vec![atom(AGENT, TEAM, 5)],
        vec![conf42(), bind42(72302, PERSON)],
    ];
    assert_eq!(fast(&given, &[retract(72000)]), Some(vec![]));
    assert!(check(&given, &[retract(72000)]));
    let mut later = given.to_vec();
    later.push(vec![retract(72000)]);
    let c = cand_of(
        &later,
        &[
            atom(73380, TEAM42, OWNS),
            link(73381, TEAM42, OWNER, 73380, r(ALICE)),
        ],
    )
    .unwrap();
    let cv = Cv::of(&c);
    assert!(!closed_b(&cv.p, Id(TEAM42)));
    assert!(fast_check(&cv).is_empty());
}

// @tg: verifies:: [[openspec:typing#Rebinding a parameter#Rebinding to an incompatible type]] {level: unit}
#[test]
fn rebinding_to_an_incompatible_type() {
    let given = [
        vec![atom(AGENT, TEAM, 5), link(72301, TEAM, 15, OWNER, r(AGENT))],
        vec![conf42(), bind42(72302, PERSON)],
        vec![link(72303, TEAM42, OWNER, OWNS7, r(ALICE))],
    ];
    let w = [retract(72302), bind42(72304, ROBOT)];
    assert_eq!(
        fast(&given, &w),
        Some(vec![v("range", &[72303, 72301], Some(TEAM42))])
    );
    assert!(check(&given, &w));
}

// @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding is rejected]] {level: unit}
#[test]
fn unbinding_is_rejected() {
    let given = [
        vec![atom(AGENT, TEAM, 5)],
        vec![conf42(), bind42(72302, PERSON)],
    ];
    assert_eq!(
        fast(&given, &[retract(72302)]),
        Some(vec![v("binding", &[72000, AGENT], Some(TEAM42))])
    );
    assert!(check(&given, &[retract(72302)]));
}

// @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding with the conformance is accepted]] {level: unit}
#[test]
fn unbinding_with_the_conformance_is_accepted() {
    let given = [
        vec![atom(AGENT, TEAM, 5)],
        vec![conf42(), bind42(72302, PERSON)],
    ];
    let w = [retract(72302), retract(72000)];
    assert_eq!(fast(&given, &w), Some(vec![]));
    assert!(check(&given, &w));
}

/* ---------- Typing violations ---------- */

// @tg: verifies:: [[openspec:typing#Typing violations#One violation per rule link]] {level: unit}
#[test]
fn one_violation_per_rule_link() {
    let given = [
        vec![
            link(73100, ORG, 15, OWNER, r(PERSON)),
            atom(AGENT, TEAM, 5),
            link(73101, TEAM, 15, OWNER, r(AGENT)),
            link(73102, LIB, 19, TEAM, r(ORG)),
        ],
        vec![conf42(), bind42(72302, PERSON)],
    ];
    let w = [link(73103, TEAM42, OWNER, OWNS7, r(R2D2))];
    assert_eq!(
        fast(&given, &w),
        Some(vec![
            v("range", &[73103, 73100], Some(TEAM42)),
            v("range", &[73103, 73101], Some(TEAM42)),
        ])
    );
    assert!(check(&given, &w));
}

/* ---------- Refinements ---------- */

// @tg: verifies:: [[openspec:typing#Refinement well-formedness#Bound of the wrong primitive]] {level: unit}
#[test]
fn bound_of_the_wrong_primitive() {
    let given = [age_ref_int()];
    let w = [link(72902, LIB, 29, AGE_T, Term::Val(Value::dec(5, 1)))];
    assert_eq!(
        fast(&given, &w),
        Some(vec![v("refinement", &[AGE_T], None)])
    );
    assert!(check(&given, &w));
}

// @tg: verifies:: [[openspec:typing#Subtyping into a value type#Subtyping into a primitive is rejected]] {level: unit}
#[test]
fn subtyping_into_a_primitive_is_rejected() {
    let w = [link(72946, LIB, 12, PERSON, r(24))];
    assert_eq!(fast(&[], &w), Some(vec![v("refinement", &[PERSON], None)]));
    assert!(check(&[], &w));
}

// @tg: verifies:: [[openspec:typing#Refined types classify values#Atom of a refined type is rejected]] {level: unit}
#[test]
fn atom_of_a_refined_type_is_rejected() {
    let given = [age_ref_int()];
    let w = [atom(72960, HR, AGE_T)];
    assert_eq!(
        fast(&given, &w),
        Some(vec![v("refined-instance", &[72960, AGE_T], None)])
    );
    assert!(check(&given, &w));
}

/* ---------- Derived typing ---------- */

// @tg: verifies:: [[openspec:typing#Value refinement semantics#Refinement of a refinement]] {level: unit}
#[test]
fn refinement_of_a_refinement() {
    let g = graph_of(&[adult_ref_age()]).unwrap();
    let live = kernel::Present::new(kernel::live_set(&g));
    let s = Ps::new(&live);
    assert!(typing_violations(&live).is_empty());
    let t = |i: i64| {
        typed(
            &holds_all,
            &s,
            Id(HR),
            Id(HR),
            &Term::Val(Value::Int(i)),
            Id(ADULT),
        )
    };
    assert!(t(20));
    assert!(!t(-1));
    assert!(!t(17));
}

// @tg: verifies:: [[openspec:typing#Derived typing#Subtype has the supertype]] {level: unit}
#[test]
fn subtype_has_the_supertype() {
    let g = graph_of(&[]).unwrap();
    let live = kernel::Present::new(kernel::live_set(&g));
    let s = Ps::new(&live);
    assert!(typed(&holds_all, &s, Id(HR), Id(BOB), &r(BOB), Id(PERSON)));
    assert!(!typed(
        &holds_all,
        &s,
        Id(HR),
        Id(ALICE),
        &r(ALICE),
        Id(EMPLOYEE)
    ));
    assert!(typed(&holds_all, &s, Id(HR), Id(HR), &int(1), Id(22)));
    assert!(!typed(&holds_all, &s, Id(HR), Id(HR), &int(1), Id(23)));
}

/* ---------- External predicates (design D8) ---------- */

/// `extView` of Typing.lean: Email `refines` Str with `External(validEmail,
/// commit 100)`, `email range Email` in Team, team42 `conforms_to` Team, an
/// email Link from alice to Str "x"; as a hand-built candidate.
// @tg: verifies:: [[openspec:typing#External refinements without an ElpiChecker#External predicate is deferred, not judged]] {level: unit}
#[test]
fn external_predicate_is_deferred_not_judged() {
    const EMAIL_T: u128 = 72620;
    const EMAIL_LINK: u128 = 72624;
    const VALID_EMAIL: u128 = 73200;
    let g = graph_of(&[
        vec![
            atom(EMAIL_T, LIB, 2),
            link(72621, LIB, 13, EMAIL_T, r(24)),
            link(72623, TEAM, 15, EMAIL, r(EMAIL_T)),
            conf42(),
        ],
        vec![link(EMAIL_LINK, TEAM42, EMAIL, ALICE, str("x"))],
    ])
    .unwrap();
    let el = |id: u128, ty: u128, l: Option<(u128, Term)>| metastrudel_core::Element {
        id: Id(id),
        home: Id(LIB),
        ty: Id(ty),
        link: l.map(|(s, o)| (Id(s), o)),
        valid: metastrudel_core::Interval::ALWAYS,
        tx: metastrudel_core::prelude::PRELUDE_TX,
    };
    let mut s = kernel::live_set(&g);
    s.extend([
        el(VALID_EMAIL, 2, None),
        el(73201, 34, Some((EMAIL_T, r(VALID_EMAIL)))),
        el(73202, NAME, Some((73201, str("commit 100")))),
    ]);
    let mut c = kernel::mk_cand(blake3, &[], &[], 0);
    c.n = s.clone();
    c.post = s.clone();
    c.pp = kernel::Present::new(s);
    let cv = Cv::of(&c);
    assert!(fast_check(&cv).is_empty());
    assert!(affected(&cv).contains(&Id(TEAM42)));
    assert_eq!(
        deferred(&cv),
        vec![Obligation {
            pred: Id(VALID_EMAIL),
            mode: ExtMode::Commit(100),
            ctx: Id(TEAM42),
            carrier: Id(EMAIL_LINK),
            subject: str("x"),
            refined: Id(EMAIL_T),
        }]
    );
    // `of`'s judgment (ADR 0071): with no External predicate holding, "x" is not an Email.
    assert!(!typed(
        &holds_none,
        &cv.p,
        Id(TEAM42),
        Id(EMAIL_LINK),
        &str("x"),
        Id(EMAIL_T)
    ));
    assert!(typed(
        &holds_all,
        &cv.p,
        Id(TEAM42),
        Id(EMAIL_LINK),
        &str("x"),
        Id(EMAIL_T)
    ));
}

/// `extView2` of Typing.lean: `extView` with a second External refinement of
/// Str, Code, that the `range` rule does not name. "x" is typed as Code too,
/// but Code does not reach Email, so only Email's predicate is an Obligation
/// (kills `&& → ||` in `term_obligations`, add-typing task 10.5).
#[test]
fn unnamed_refinement_meets_no_obligation() {
    const EMAIL_T: u128 = 72620;
    const EMAIL_LINK: u128 = 72624;
    const VALID_EMAIL: u128 = 73200;
    const CODE_T: u128 = 72630;
    const VALID_CODE: u128 = 73203;
    let g = graph_of(&[
        vec![
            atom(EMAIL_T, LIB, 2),
            link(72621, LIB, 13, EMAIL_T, r(24)),
            link(72623, TEAM, 15, EMAIL, r(EMAIL_T)),
            conf42(),
            atom(CODE_T, LIB, 2),
            link(72631, LIB, 13, CODE_T, r(24)),
        ],
        vec![link(EMAIL_LINK, TEAM42, EMAIL, ALICE, str("x"))],
    ])
    .unwrap();
    let el = |id: u128, ty: u128, l: Option<(u128, Term)>| metastrudel_core::Element {
        id: Id(id),
        home: Id(LIB),
        ty: Id(ty),
        link: l.map(|(s, o)| (Id(s), o)),
        valid: metastrudel_core::Interval::ALWAYS,
        tx: metastrudel_core::prelude::PRELUDE_TX,
    };
    let mut s = kernel::live_set(&g);
    s.extend([
        el(VALID_EMAIL, 2, None),
        el(73201, 34, Some((EMAIL_T, r(VALID_EMAIL)))),
        el(73202, NAME, Some((73201, str("commit 100")))),
        el(VALID_CODE, 2, None),
        el(73204, 34, Some((CODE_T, r(VALID_CODE)))),
        el(73205, NAME, Some((73204, str("commit 100")))),
    ]);
    let mut c = kernel::mk_cand(blake3, &[], &[], 0);
    c.n = s.clone();
    c.post = s.clone();
    c.pp = kernel::Present::new(s);
    let cv = Cv::of(&c);
    assert!(fast_check(&cv).is_empty());
    assert_eq!(
        deferred(&cv),
        vec![Obligation {
            pred: Id(VALID_EMAIL),
            mode: ExtMode::Commit(100),
            ctx: Id(TEAM42),
            carrier: Id(EMAIL_LINK),
            subject: str("x"),
            refined: Id(EMAIL_T),
        }]
    );
}

// Closure of the fixture's Team (sanity check of the signature view).
#[test]
fn team_closure_is_itself() {
    let g = graph_of(&[]).unwrap();
    let live = kernel::Present::new(kernel::live_set(&g));
    assert_eq!(*closure(&Ps::new(&live), Id(TEAM)), vec![Id(TEAM)]);
}
