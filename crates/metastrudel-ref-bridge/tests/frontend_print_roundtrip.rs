//! Printing then parsing gives the query back (add-query-frontends task 7.5,
//! design D9): for generated SPARQL and Cypher queries, `print` of the parse
//! of the source is a text that parses again to a query that prints to the same
//! text. The Lean `parse` and `print` run in-process through
//! `metastrudel_frontend_print`; the queries are the productions of the
//! differential generators (`frontend_gen`), so the AST is drawn from every
//! production the front-ends accept.
//!
//! `cargo test -p metastrudel-ref-bridge --release --test frontend_print_roundtrip`
//! (`PRINT_CASES=n`, default 1000 per language).

mod frontend_gen;

use frontend_gen as g;
use metastrudel_frontends::ffi;
use metastrudel_frontends::{CompileError, Lang};
use metastrudel_ref_bridge::gen::Choices;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, TestRng, TestRunner};

fn cases() -> u32 {
    std::env::var("PRINT_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1000)
}

/// One generated query, printed, reparsed and printed again.
fn round_trip(
    lang: Lang,
    ch: &[u32],
    pool: &'static metastrudel_lean_sys::Pool,
) -> Result<bool, String> {
    let mut c = Choices { ch, i: 0 };
    let view = g::view(&mut c);
    let src = match lang {
        Lang::Sparql => g::sparql(&mut c, view.n),
        Lang::Cypher => g::cypher(&mut c, view.n),
    };
    let printed = match ffi::print(pool, lang, &src) {
        Ok(t) => t,
        // a generated query the checker's phases 1-2 refuse is not a round trip case
        Err(CompileError::Frontend(_)) => return Ok(false),
        Err(e) => return Err(format!("print failed outside FrontendError: {e}\n{src}")),
    };
    let again = ffi::print(pool, lang, &printed).map_err(|e| {
        format!("the printed text does not parse: {e}\nsource:  {src}\nprinted: {printed}")
    })?;
    if again != printed {
        return Err(format!("print . parse . print differs\nsource:   {src}\nprinted:  {printed}\nreprinted: {again}"));
    }
    Ok(true)
}

fn run(lang: Lang) {
    let n = cases();
    let config = Config {
        cases: n,
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner = TestRunner::new_with_rng(
        config,
        TestRng::deterministic_rng(proptest::test_runner::RngAlgorithm::ChaCha),
    );
    let strategy = prop::collection::vec(any::<u32>(), 256..1024);
    let pool = metastrudel_lean_sys::pool().expect("the Lean pool starts");
    let mut checked = 0u32;
    for i in 0..n {
        let ch = strategy.new_tree(&mut runner).unwrap().current();
        match round_trip(lang, &ch, pool) {
            Ok(true) => checked += 1,
            Ok(false) => {}
            Err(e) => panic!("case {i}: {e}"),
        }
    }
    eprintln!("{lang:?}: {checked} of {n} generated queries round-tripped");
    assert!(
        checked * 10 >= n * 9,
        "fewer than 90% of the generated queries round-tripped: {checked} of {n}"
    );
}

// @tg: verifies:: [[openspec:frontends#Printing back#Round trip through text]] {level: integration}
#[test]
fn sparql_print_then_parse_is_stable() {
    run(Lang::Sparql);
}

// @tg: verifies:: [[openspec:frontends#Printing back#Round trip through text]] {level: integration}
#[test]
fn cypher_print_then_parse_is_stable() {
    run(Lang::Cypher);
}
