//! A second store type, defined in `common`, run through the suite with no
//! test code specific to it: a naive list of versions with no indexes.
mod common;
use common::ListStore;

// @tg: verifies:: [[openspec:store#Store conformance suite#Suite is store-agnostic]] {level: integration}
#[test]
fn suite_runs_against_a_second_store_type() {
    // The index-bound tests read the versions-touched counter, which this
    // store does not keep (it reports 0), so they pass trivially here.
    metastrudel_store_conformance::run_all(ListStore::fresh);
}

// @tg: verifies:: [[openspec:store#Lean reference and test vectors#Format version mismatch]] {level: differential}
#[test]
fn unknown_format_fails_naming_file_and_version() {
    let dir = std::env::temp_dir().join(format!("ms-vec-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = metastrudel_store_conformance::vectors::corpus_dir()
        .join("kernel/home/first-user-context.json");
    let mut j: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(src).unwrap()).unwrap();
    j["format"] = serde_json::json!(99);
    let f = dir.join("doctored.json");
    std::fs::write(&f, j.to_string()).unwrap();
    let err = metastrudel_store_conformance::vectors::read_vector(&f)
        .err()
        .expect("must fail, not skip");
    assert!(err.contains("doctored.json") && err.contains("99"), "{err}");
}
