//! Replay every vector of `testvectors/v1`, and every checker-`none` vector of
//! `testvectors/v2` and `testvectors/v3` (compaction and retain steps), against the pure Rust kernel and compare with the Lean
//! reference's expected outcome.
use metastrudel_store_conformance::vectors::*;

// @tg: verifies:: [[openspec:kernel#Canonical byte encoding#Round trip]] {level: differential}
// @tg: verifies:: [[openspec:kernel#Well-formed graphs#Reachable graphs stay well-formed]] {level: differential}
#[test]
fn pure_kernel_reproduces_every_vector() {
    let mut paths = vector_paths(&corpus_dir());
    assert!(paths.len() > 100, "corpus not found");
    paths.extend(vector_paths(&corpus_v2_dir()));
    paths.extend(vector_paths(&corpus_v3_dir()));
    let mut failures = Vec::new();
    for p in &paths {
        let v = read_vector(p).unwrap();
        if !replayable(&v) {
            continue; // a checker-named vector, left to its checker
        }
        let mut t = PureGraph::new(hash_named(&v.request.hash).unwrap());
        let got = normalise(run_request(&mut t, &v.request));
        let want = normalise(v.expected.clone());
        if got != want {
            failures.push(v.name.clone());
        }
        metastrudel_core::kernel::wf_check(hash_named(&v.request.hash).unwrap(), &t.g)
            .unwrap_or_else(|e| panic!("{}: graph not well-formed: {e}", v.name));
    }
    assert!(
        failures.is_empty(),
        "{} of {} vectors differ:\n{}",
        failures.len(),
        paths.len(),
        failures.join("\n")
    );
}
