//! Replay every format 2 vector of `testvectors/v2/typing` on the in-memory
//! store with the FastChecker registered (add-typing task 10.1, design D10),
//! comparing every commit result, violation set, affected set and query
//! answer with the vector's.
//!
//! The replay lives here, not in `metastrudel-store-conformance` (which may
//! not depend on `metastrudel-types`) and not in `metastrudel-types` (which
//! depends on `metastrudel-core` only, in every dependency section:
//! `tests/deps.rs`). `metastrudel-store-mem` already has `metastrudel-types`
//! as a dev-dependency, so the direction stays core ← types ← store-mem tests.

mod common;

use common::Typing;
use metastrudel_store_conformance::vectors::*;

fn typing_dir() -> std::path::PathBuf {
    corpus_v2_dir().join("typing")
}

// @tg: verifies:: [[openspec:typing#Adding rules only adds violations#A domain rule narrows the card check]] {level: differential}
// @tg: verifies:: [[openspec:typing#Adding rules only adds violations#Extending adds the extended rules' violations]] {level: differential}
// @tg: verifies:: [[openspec:typing#Affected contexts#Data write in another context]] {level: differential}
// @tg: verifies:: [[openspec:typing#Affected contexts#Membership link marks its subject]] {level: differential}
// @tg: verifies:: [[openspec:typing#Affected contexts#Refinement change reaches refined subtypes]] {level: differential}
// @tg: verifies:: [[openspec:typing#Affected contexts#Rule change reaches every conforming context]] {level: differential}
// @tg: verifies:: [[openspec:typing#Affected contexts#Subtype change reaches contexts that name the supertype]] {level: differential}
// @tg: verifies:: [[openspec:typing#Allowed member types#Element linked in from outside is judged]] {level: differential}
// @tg: verifies:: [[openspec:typing#Allowed member types#Every conformance must allow the member]] {level: differential}
// @tg: verifies:: [[openspec:typing#Allowed member types#Member of an unknown type]] {level: differential}
// @tg: verifies:: [[openspec:typing#Allowed member types#Subtype of a member type is allowed]] {level: differential}
// @tg: verifies:: [[openspec:typing#Cardinality rule#Linking the second owner in breaks the count]] {level: differential}
// @tg: verifies:: [[openspec:typing#Cardinality rule#Missing required link]] {level: differential}
// @tg: verifies:: [[openspec:typing#Cardinality rule#Only member links are counted]] {level: differential}
// @tg: verifies:: [[openspec:typing#Cardinality rule#Retracting a member breaks a lower bound]] {level: differential}
// @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#A Signature is judged while open]] {level: differential}
// @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#Future-valid links count]] {level: differential}
// @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#Open context accepts anything]] {level: differential}
// @tg: verifies:: [[openspec:typing#Closed contexts are the only typed contexts#Same data in a closed context is judged]] {level: differential}
// @tg: verifies:: [[openspec:typing#Closing and opening a context#Closing a context with bad data is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Closing and opening a context#Opening a context]] {level: differential}
// @tg: verifies:: [[openspec:typing#Derived typing#Parameter typing goes through the binding]] {level: differential}
// @tg: verifies:: [[openspec:typing#Derived typing#Subtype has the supertype]] {level: differential}
// @tg: verifies:: [[openspec:typing#Derived typing#Value has its primitive only]] {level: differential}
// @tg: verifies:: [[openspec:typing#Domain rule#Subject outside the context]] {level: differential}
// @tg: verifies:: [[openspec:typing#Domain rule#Wrong subject type]] {level: differential}
// @tg: verifies:: [[openspec:typing#External refinements without an ElpiChecker#No stored form in M1]] {level: differential}
// @tg: verifies:: [[openspec:typing#FastChecker in Rust#Plugged into commit]] {level: differential}
// @tg: verifies:: [[openspec:typing#FastChecker verdict#Acceptance keeps every closed context conforming]] {level: differential}
// @tg: verifies:: [[openspec:typing#FastChecker verdict#Rejection names only affected contexts]] {level: differential}
// @tg: verifies:: [[openspec:typing#Foreign parameters#Parameter of another signature]] {level: differential}
// @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Back to incremental checking]] {level: differential}
// @tg: verifies:: [[openspec:typing#Full check after another checker's commit#Violations left by a no-op commit are found]] {level: differential}
// @tg: verifies:: [[openspec:typing#Member cardinality#Removing the last member]] {level: differential}
// @tg: verifies:: [[openspec:typing#Member cardinality#Too few members]] {level: differential}
// @tg: verifies:: [[openspec:typing#Parameters and bindings#Binding added after closing is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Parameters and bindings#Binding to a parameter is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Parameters and bindings#Bound parameter resolves a rule]] {level: differential}
// @tg: verifies:: [[openspec:typing#Parameters and bindings#Closing without binding is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Parameters and bindings#Disagreeing bindings across conformances are rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Parameters and bindings#Parameters are inherited through extension]] {level: differential}
// @tg: verifies:: [[openspec:typing#Parameters and bindings#Two bindings of one parameter are rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern matching#Dot matches line feed]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern matching#Empty alternative]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern matching#Pathological pattern stays linear]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern matching#Unicode scalar values]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern matching#Whole-value match]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern syntax#Anchors are rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern syntax#Escaped anchors are literals]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern syntax#Oversized repetition is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern syntax#Repetition counts expanded positions]] {level: differential}
// @tg: verifies:: [[openspec:typing#Pattern syntax#Supported constructs parse]] {level: differential}
// @tg: verifies:: [[openspec:typing#Range rule#Refined range checks the value]] {level: differential}
// @tg: verifies:: [[openspec:typing#Range rule#Value of the wrong primitive]] {level: differential}
// @tg: verifies:: [[openspec:typing#Reachable graphs are typed-well-formed#Fresh store is typed-well-formed]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rebinding a parameter#Rebinding to an incompatible type]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rebinding a parameter#Unbinding with the conformance is accepted]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refined types classify values#Atom of a refined type is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refined types classify values#Refining a type that has instances is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refined values meet their predicates#Refined range admits values only]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refinement predicates#Refinement is data]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refinement well-formedness#Bound of the wrong primitive]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refinement well-formedness#Predicate without a base]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refinement well-formedness#Refinement cycle]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refinement well-formedness#Refinement of an atom type]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule applicability#Rules apply to sub-link-types]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule applicability#Two domains of one signature intersect]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule conflicts#A common subtype resolves the conflict]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule conflicts#Cardinalities on different link types do not conflict]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule conflicts#Conforming to incompatible signatures]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule conflicts#Extending with an incompatible cardinality]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule conflicts#Retracting the common subtype raises the conflict]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rule table cache#Rule change invalidates the cached table]] {level: differential}
// @tg: verifies:: [[openspec:typing#Signature extension#Cyclic extension is one closure]] {level: differential}
// @tg: verifies:: [[openspec:typing#Signature extension#Extended rules apply]] {level: differential}
// @tg: verifies:: [[openspec:typing#Signature view#A key mark card is not a rule]] {level: differential}
// @tg: verifies:: [[openspec:typing#Signature view#Member cardinality is decoded from the membership link]] {level: differential}
// @tg: verifies:: [[openspec:typing#Signature view#Rules are found by home]] {level: differential}
// @tg: verifies:: [[openspec:typing#Subtyping into a value type#Subtyping a refinement of the type is allowed]] {level: differential}
// @tg: verifies:: [[openspec:typing#Subtyping into a value type#Subtyping into a primitive is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Subtyping into a value type#Subtyping into a refined type is rejected]] {level: differential}
// @tg: verifies:: [[openspec:typing#Typing violations#Kernel and typing violations are not mixed]] {level: differential}
// @tg: verifies:: [[openspec:typing#Typing violations#One violation per rule link]] {level: differential}
// @tg: verifies:: [[openspec:typing#Value refinement semantics#Enumeration]] {level: differential}
// @tg: verifies:: [[openspec:typing#Value refinement semantics#Length counts scalar values]] {level: differential}
// @tg: verifies:: [[openspec:typing#Value refinement semantics#Range bounds are inclusive]] {level: differential}
// @tg: verifies:: [[openspec:typing#Value refinement semantics#Refinement of a refinement]] {level: differential}
// @tg: verifies:: [[openspec:typing#Typing reference and differential testing#Typing vector replay]] {level: differential}
// @tg: verifies:: [[openspec:typing#Refinement predicates]] {level: differential}
// @tg: verifies:: [[openspec:typing#Closing and opening a context]] {level: differential}
// @tg: verifies:: [[openspec:typing#Rebinding a parameter]] {level: differential}
#[test]
fn in_memory_store_with_fast_checker_reproduces_every_typing_vector() {
    let paths = vector_paths(&typing_dir());
    assert!(
        paths.len() >= 94,
        "typing corpus not found: {}",
        paths.len()
    );
    let mut failures = Vec::new();
    let mut fast = 0;
    for p in &paths {
        let v = read_vector(p).unwrap();
        assert_eq!(v.request.format, 2, "{}: not format 2", v.name);
        fast += (!replayable(&v)) as usize;
        let mut t = Typing::new(hash_named(&v.request.hash).unwrap());
        let got = normalise(run_request(&mut t, &v.request));
        let want = normalise(v.expected.clone());
        if got != want {
            failures.push(format!(
                "{} ({})\n  got  {got}\n  want {want}",
                v.name,
                p.display()
            ));
        }
    }
    eprintln!(
        "typing vectors: {} replayed, {} with checker fast",
        paths.len(),
        fast
    );
    assert!(fast > 0, "no vector names the fast checker");
    assert!(
        failures.is_empty(),
        "{} of {} typing vectors differ:\n{}",
        failures.len(),
        paths.len(),
        failures.join("\n")
    );
}
