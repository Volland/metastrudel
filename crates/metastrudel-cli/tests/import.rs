//! `metastrudel import` through the real binary, on both engines (add-cli-import).

use serde_json::Value as Json;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const PEOPLE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/people.jsonl");

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_metastrudel")).args(args).output().unwrap()
}

fn import_text(store: &str, home: Option<&str>, text: &str) -> Output {
    let mut args = vec!["import", "--store", store];
    args.extend(home.iter().flat_map(|h| ["--home", h]));
    args.push("-");
    let mut c = Command::new(env!("CARGO_BIN_EXE_metastrudel"))
        .args(&args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    c.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
    c.wait_with_output().unwrap()
}

fn json(o: &Output) -> Json {
    assert!(o.status.success(), "{}: {}", o.status, String::from_utf8_lossy(&o.stderr));
    serde_json::from_slice(&o.stdout).unwrap()
}

/// The command failed, printed nothing as a result, and said why.
fn failed(o: &Output, says: &str) {
    assert_eq!(o.status.code(), Some(1));
    assert!(o.stdout.is_empty());
    let e = String::from_utf8_lossy(&o.stderr);
    assert!(e.contains(says), "{e}");
}

fn library(r: &Json) -> String {
    r["library"].as_str().unwrap().to_string()
}

/// An empty store of `engine`, in a file whose name points at the other engine.
fn create(dir: &Path, engine: &str) -> PathBuf {
    let path = dir.join(if engine == "sqlite" { "graph.redb" } else { "graph.sqlite" });
    assert!(cli(&["create", "--engine", engine, "--store", path.to_str().unwrap()]).status.success());
    path
}

fn on_both(test: impl Fn(&str)) {
    for engine in ["redb", "sqlite"] {
        let dir = tempfile::tempdir().unwrap();
        test(create(dir.path(), engine).to_str().unwrap());
    }
}

// @tg: verifies:: [[openspec:command-line#The engine is read from the file#A misleading file name]] {level: e2e}
// @tg: verifies:: [[openspec:command-line#Import attributes#Attributes and links are queried]] {level: e2e}
// @tg: verifies:: [[openspec:command-line#Import chooses and reports the library#The printed library is queried]] {level: e2e}
#[test]
fn an_imported_file_is_queried() {
    on_both(|store| {
        let r = json(&cli(&["import", "--store", store, PEOPLE]));
        assert!(r["asserted"].as_u64().unwrap() > 0 && r["unchanged"] == 0 && r["tx"].is_i64());
        let q = "MATCH (a:Person)-[:knows]->(b:Person) WHERE b.age < 30 RETURN a.age";
        let rows = json(&cli(&["query", "--lang", "cypher", "--store", store, "--home", &library(&r), q]));
        assert_eq!(rows["rows"].as_array().unwrap().len(), 1, "{rows}");
        assert!(rows["rows"][0].to_string().contains("30"), "{rows}");
    });
}

// @tg: verifies:: [[openspec:command-line#Import homes#A context becomes a scope]] {level: e2e}
#[test]
fn a_context_becomes_a_scope() {
    on_both(|store| {
        let lib = library(&json(&cli(&["import", "--store", store, PEOPLE])));
        let query = |lang: &str, scope: &str, q: &str| json(&cli(&["query", "--lang", lang, "--store", store, "--home", &lib, "--scope", scope, q]));
        // the names of the library give the context's id
        let name = query("cypher", "all", "MATCH (p:Person)-[:knows]->(q) RETURN p");
        assert_eq!(name["rows"].as_array().unwrap().len(), 1);
        let team = context_id(store, &lib, "team42");
        let count = |scope: &str| query("cypher", scope, "MATCH (p:Person) RETURN p")["rows"].as_array().unwrap().len();
        assert_eq!((count("all"), count(&team)), (2, 1));
    });
}

/// The id a library gives to `name`, read through the library API.
fn context_id(store: &str, lib: &str, name: &str) -> String {
    use metastrudel_core::store::OpenDurable;
    use metastrudel_core::types::{AsOf, Id};
    fn find<S: OpenDurable>(p: &str, lib: Id, name: &str) -> String {
        let clock = std::sync::Arc::new(metastrudel_id::SystemClock);
        let (s, _) = S::open(Path::new(p), clock, metastrudel_core::identity::blake3).unwrap();
        let v = s.view(AsOf::Now).unwrap();
        let n = metastrudel_codec::names(&v, lib).unwrap();
        format!("0x{:x}", n.iter().find(|n| n.symbol == name).unwrap().target.0)
    }
    let id = Id(u128::from_str_radix(&lib[2..], 16).unwrap());
    if metastrudel_cli::StoreEngine::of_file(Path::new(store)).unwrap() == metastrudel_cli::StoreEngine::Sqlite {
        find::<metastrudel_store_sqlite::SqliteStore>(store, id, name)
    } else {
        find::<metastrudel_store_redb::RedbStore>(store, id, name)
    }
}

// @tg: verifies:: [[openspec:command-line#Import stores names#A declared name is found by a query]] {level: e2e}
#[test]
fn sparql_finds_the_names() {
    on_both(|store| {
        let text = "{\"kind\": \"type\", \"name\": \"Person\"}\n{\"kind\": \"atom\", \"name\": \"alice\", \"type\": \"Person\"}\n";
        let lib = library(&json(&import_text(store, None, text)));
        let r = json(&cli(&["query", "--lang", "sparql", "--store", store, "--home", &lib, "SELECT ?x WHERE { ?x a ms:Person }"]));
        assert_eq!(r["results"]["bindings"].as_array().unwrap().len(), 1, "{r}");
    });
}

// @tg: verifies:: [[openspec:command-line#Repeating an import changes nothing#The same file twice]] {level: e2e}
#[test]
fn the_same_file_twice_makes_no_commit() {
    on_both(|store| {
        let lib = library(&json(&cli(&["import", "--store", store, PEOPLE])));
        let r = json(&cli(&["import", "--store", store, "--home", &lib, PEOPLE]));
        assert_eq!((&r["asserted"], &r["tx"]), (&Json::from(0), &Json::Null));
        // 6 names, 2 ages, 1 knows
        assert_eq!(r["unchanged"], 9);
    });
}

// @tg: verifies:: [[openspec:command-line#Import is one checked commit#A faulty last line changes nothing]] {level: e2e}
// @tg: verifies:: [[openspec:command-line#Import is one checked commit#A violation changes nothing]] {level: e2e}
#[test]
fn a_failed_import_changes_nothing() {
    on_both(|store| {
        let lib = library(&json(&cli(&["import", "--store", store, PEOPLE])));
        let carol = r#"{"kind": "atom", "name": "carol", "type": "Person"}"#;
        failed(&import_text(store, Some(&lib), &format!("{carol}\n{{\"kind\": \"atom\"}}\n")), "line 2: ");
        // Person below itself: a cycle that only the check of the whole graph can see
        let cycle = "{\"kind\": \"type\", \"name\": \"P1\", \"sub_of\": \"P2\"}\n{\"kind\": \"type\", \"name\": \"P2\", \"sub_of\": \"P1\"}";
        let o = import_text(store, Some(&lib), &format!("{carol}\n{cycle}\n"));
        failed(&o, "violation(s), nothing imported");
        assert!(String::from_utf8_lossy(&o.stderr).contains("P1 -sub_of-> P2 (line 2)"), "{}", String::from_utf8_lossy(&o.stderr));
        let people = json(&cli(&["query", "--lang", "cypher", "--store", store, "--home", &lib, "MATCH (p:Person) RETURN p"]));
        assert_eq!(people["rows"].as_array().unwrap().len(), 2, "no carol");
    });
}

// @tg: verifies:: [[openspec:command-line#Import chooses and reports the library#A home that is not a library]] {level: e2e}
#[test]
fn a_home_that_is_not_a_library_is_refused() {
    on_both(|store| {
        for home in ["1", "0x123456"] {
            failed(&import_text(store, Some(home), ""), "no such library");
        }
    });
}

// @tg: verifies:: [[openspec:command-line#Stores are created explicitly#Import does not create a store]] {level: e2e}
// @tg: verifies:: [[openspec:command-line#Exit codes#Failures print no result]] {level: e2e}
#[test]
fn failures_print_no_result() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("none.db");
    let p = path.to_str().unwrap();
    failed(&cli(&["import", "--store", p, PEOPLE]), "no such store");
    failed(&cli(&["query", "--lang", "cypher", "--store", p, "--home", "1", "MATCH (p) RETURN p"]), "no such store");
    assert!(!path.exists());
    for args in [&["import", "--store", p][..], &["import", PEOPLE], &["import", "--store", p, "--force", PEOPLE], &["import", "--store", p, "a", "b"]] {
        let o = cli(args);
        assert_eq!(o.status.code(), Some(2), "{args:?}");
        assert!(o.stdout.is_empty());
    }
}

/// The example of the README: its file is the one in `examples/`, and its query gives the ages.
#[test]
fn the_readme_example_works() {
    let readme = include_str!("../../../README.md");
    assert!(readme.contains(std::fs::read_to_string(PEOPLE).unwrap().trim()), "the README shows examples/people.jsonl");
    let q = "MATCH (a:Person)-[:knows]->(b:Person) RETURN a.age, b.age";
    assert!(readme.contains(q));
    on_both(|store| {
        let lib = library(&json(&cli(&["import", "--store", store, PEOPLE])));
        let r = json(&cli(&["query", "--lang", "cypher", "--store", store, "--home", &lib, q]));
        assert_eq!(r["rows"].as_array().unwrap().len(), 1);
        let row = r["rows"][0].to_string();
        assert!(row.contains("30") && row.contains("25"), "{row}");
    });
}
