//! The per-rule decisions of `metastrudel_types::rules` agree with the
//! judgments the FastChecker uses (add-typing task 10.5: these mirror the
//! Lean `<rule>.violations` and `<rule>.check` functions one for one, and
//! nothing else in the checker calls them, so the mutation run needs a test
//! of its own for them).
//!
//! Every typing vector is replayed on the pure kernel with the no-op
//! Checker, so the WHEN commit a vector expects the FastChecker to reject is
//! kept, and its typing violations stay in the graph. After every accepted
//! commit, for every closed Context, every Signature and the refinements:
//! each rule's `violations` is that rule's part of `context_violations`,
//! `sig_violations` or `refinement_violations` (in that order), each `check`
//! is its `violations` being empty, and `conforms_b`, `sig_consistent_b` and
//! `refinements_ok_b` are the judgments being empty, and `typing_violations`
//! and `all_typing_violations` are `full_check_s`. Every typing rule id
//! must turn up at least once.

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{self, live_set, Present, TypingRuleId as R};
use metastrudel_core::{Rule, Value, Violation};
use metastrudel_store_conformance::vectors::*;
use metastrudel_types::rules::{self as ru, closed_contexts, signatures};
use metastrudel_types::{holds_all, holds_none, ExtJudge, Ps};
use std::collections::BTreeSet;

fn only(vs: &[Violation], r: R) -> Vec<Violation> {
    vs.iter()
        .filter(|v| v.rule == Rule::Typing(r))
        .cloned()
        .collect()
}

fn check_context(ext: ExtJudge, s: &Ps, m: metastrudel_core::Id, seen: &mut BTreeSet<R>) {
    let all = ru::context_violations(ext, s, m);
    let parts: Vec<(R, Vec<Violation>, bool)> = vec![
        (
            R::RuleConflict,
            ru::rule_conflict::violations(s, m),
            ru::rule_conflict::check(s, m),
        ),
        (
            R::Domain,
            ru::domain::violations(ext, s, m),
            ru::domain::check(ext, s, m),
        ),
        (
            R::Range,
            ru::range::violations(ext, s, m),
            ru::range::check(ext, s, m),
        ),
        (
            R::Card,
            ru::card::violations(ext, s, m),
            ru::card::check(ext, s, m),
        ),
        (
            R::MemberCard,
            ru::member_card::violations(ext, s, m),
            ru::member_card::check(ext, s, m),
        ),
        (
            R::Binding,
            ru::binding::violations(s, m),
            ru::binding::check(s, m),
        ),
        (
            R::AllowedType,
            ru::allowed_type::violations(s, m),
            ru::allowed_type::check(s, m),
        ),
    ];
    let mut cat = Vec::new();
    for (r, vs, ok) in parts {
        assert_eq!(vs, only(&all, r), "{r:?} at {m:?}");
        assert_eq!(ok, vs.is_empty(), "{r:?}::check at {m:?}");
        if !vs.is_empty() {
            seen.insert(r);
        }
        cat.extend(vs);
    }
    assert_eq!(cat, all, "context_violations at {m:?}");
    assert_eq!(ru::conforms_b(ext, s, m), all.is_empty());
}

fn check_signature(s: &Ps, sg: metastrudel_core::Id, seen: &mut BTreeSet<R>) {
    let all = ru::sig_violations(s, sg);
    let rc = ru::rule_conflict::sig_violations(s, sg);
    let fp = ru::foreign_parameter::violations(s, sg);
    assert_eq!(ru::rule_conflict::sig_check(s, sg), rc.is_empty());
    assert_eq!(ru::foreign_parameter::check(s, sg), fp.is_empty());
    for (r, vs) in [(R::RuleConflict, &rc), (R::ForeignParameter, &fp)] {
        if !vs.is_empty() {
            seen.insert(r);
        }
    }
    assert_eq!([rc, fp].concat(), all, "sig_violations at {sg:?}");
    assert_eq!(ru::sig_consistent_b(s, sg), all.is_empty());
}

fn check_refinements(s: &Ps, seen: &mut BTreeSet<R>) {
    let all = ru::refinement_violations(s);
    let rf = ru::refinement::violations(s);
    let ri = ru::refined_instance::violations(s);
    assert_eq!(ru::refinement::check(s), rf.is_empty());
    assert_eq!(ru::refined_instance::check(s), ri.is_empty());
    for (r, vs) in [(R::Refinement, &rf), (R::RefinedInstance, &ri)] {
        if !vs.is_empty() {
            seen.insert(r);
        }
    }
    assert_eq!([rf, ri].concat(), all);
    assert_eq!(ru::refinements_ok_b(s), all.is_empty());
}

#[test]
fn per_rule_decisions_agree_with_the_judgments() {
    let paths = vector_paths(&corpus_v2_dir().join("typing"));
    assert!(paths.len() >= 94, "typing corpus not found");
    let mut seen = BTreeSet::new();
    let mut graphs = 0;
    let mut one_ofs = 0;
    for p in &paths {
        let v = read_vector(p).unwrap();
        let mut g = metastrudel_core::prelude::prelude();
        for (d, clock) in &v.request.commits {
            let Ok((g2, _)) = kernel::commit_graph(blake3, &g, d, *clock) else {
                continue;
            };
            g = g2;
            let live = Present::new(live_set(&g));
            let s = Ps::new(&live);
            for m in closed_contexts(&s) {
                check_context(&holds_all, &s, m, &mut seen);
                check_context(&holds_none, &s, m, &mut seen);
            }
            for sg in signatures(&s) {
                check_signature(&s, sg, &mut seen);
            }
            check_refinements(&s, &mut seen);
            for r in metastrudel_types::typed::ref_cands(&s) {
                let ones: Vec<Value> = metastrudel_types::typed::preds(&s, r)
                    .into_iter()
                    .filter_map(|p| match p {
                        metastrudel_types::typed::Pred::OneOf(v) => Some(v),
                        _ => None,
                    })
                    .collect();
                one_ofs += ones.len();
                assert_eq!(metastrudel_types::typed::one_ofs(&s, r), ones);
            }
            assert_eq!(
                metastrudel_types::typing_violations(&live),
                metastrudel_types::full_check_s(&s)
            );
            assert_eq!(
                ru::all_typing_violations(&holds_all, &s),
                metastrudel_types::full_check_s(&s)
            );
            graphs += 1;
        }
    }
    let missing: Vec<R> = R::ALL.into_iter().filter(|r| !seen.contains(r)).collect();
    eprintln!("per-rule decisions: {graphs} graphs, rules seen {seen:?}");
    assert!(
        missing.is_empty(),
        "typing rules never violated: {missing:?}"
    );
}
