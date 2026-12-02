//! `metastrudel-types` depends on `metastrudel-core` only (add-typing design
//! D7, `constraints#Crate dependency rule`). `cargo tree -p metastrudel-types`
//! lists no other workspace crate; this test reads the manifest, which is what
//! decides it, so that `cargo test` keeps it true.

use metastrudel_core::store::Checker;
use metastrudel_types::FastChecker;

fn workspace_deps(manifest: &str) -> Vec<(String, String)> {
    let mut section = String::new();
    let mut out = Vec::new();
    for line in manifest.lines() {
        let l = line.trim();
        if l.starts_with('[') {
            section = l.trim_matches(|c| c == '[' || c == ']').to_string();
            continue;
        }
        if section.contains("dependencies") {
            if let Some((name, _)) = l.split_once('=') {
                let name = name.trim().trim_end_matches(".workspace").to_string();
                if name.starts_with("metastrudel") {
                    out.push((section.clone(), name));
                }
            }
        }
    }
    out
}

// @tg: verifies:: [[openspec:typing#FastChecker in Rust]] {level: unit}
#[test]
fn depends_on_metastrudel_core_only() {
    let manifest = include_str!("../Cargo.toml");
    assert_eq!(
        workspace_deps(manifest),
        vec![("dependencies".to_string(), "metastrudel-core".to_string())],
        "metastrudel-types may depend on metastrudel-core only, in every dependency section"
    );
    // The FastChecker is the core Checker named `fast`.
    assert_eq!(FastChecker::new().name(), "fast");
    assert_eq!(FastChecker::without_cache().name(), "fast");
}
