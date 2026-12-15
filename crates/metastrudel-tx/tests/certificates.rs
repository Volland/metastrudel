//! Certificates (add-certified-checking 7.4): the Rust calls to `metastrudel_cert_build` and
//! `metastrudel_cert_check` give the bytes and the results of every `cert` vector of the reference,
//! and the offline checker records `certified`, `cert-rejected` and the size bound as the spec says.

use metastrudel_codec::LeanCodec;
use metastrudel_core::check::{parse_mode, Mode, Obligation};
use metastrudel_core::kernel::{commit_graph, view, Present};
use metastrudel_core::{identity, vocab, AsOf, Value};
use metastrudel_reason_elpi::checker::{CertBuild, CertCheck, ElpiChecker};
use metastrudel_store_conformance::vectors::{parse_id, parse_request, parse_term};
use serde_json::Value as J;
use std::path::Path;

/// The Lean search path for the Certificate checks, which import `Metastrudel.Cert.Base` in a fresh
/// environment (a deployment must provide it too): `lake env` of the `lean/` project.
fn ensure_lean_path() {
    if std::env::var_os("LEAN_PATH").is_some() {
        return;
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let out = std::process::Command::new("lake")
        .args(["env", "printenv", "LEAN_PATH"])
        .current_dir(dir)
        .output()
        .expect("lake runs");
    std::env::set_var("LEAN_PATH", String::from_utf8(out.stdout).unwrap().trim());
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn obligation(j: &J) -> Obligation {
    let s = |k: &str| j[k].as_str().unwrap_or_else(|| panic!("{k}"));
    Obligation {
        pred: parse_id(&j["pred"]).unwrap(),
        mode: parse_mode(&Value::str(s("mode"))).expect("a stored mode"),
        ctx: parse_id(&j["ctx"]).unwrap(),
        carrier: parse_id(&j["carrier"]).unwrap(),
        subject: parse_term(&j["subject"]).unwrap(),
        refined: parse_id(&j["refined"]).unwrap(),
    }
}

fn live_of(request: &J) -> Present {
    let r = parse_request(request).unwrap();
    let mut g = vocab::base();
    for (d, clock) in &r.commits {
        // a rejected commit leaves the graph, as in the reference
        if let Ok((g2, _)) = commit_graph(identity::blake3, &g, d, *clock) {
            g = g2;
        }
    }
    Present::new(view(&g, AsOf::Now))
}

fn corpus() -> Vec<(String, J)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/certified-checking");
    let mut out = Vec::new();
    let mut stack = vec![dir];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(d).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "json") {
                let j: J = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
                if j["request"]["kind"] == "cert" {
                    out.push((p.display().to_string(), j));
                }
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

// @tg: verifies:: [[openspec:certified-checking#Certificate content#Certificate is deterministic]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#LF checking predicates#LF predicate proves a judgment]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Certificates are checked by the Lean kernel#Certificate round trip]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Certificates are checked by the Lean kernel#Tampered proof term]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Certificates are checked by the Lean kernel#Swapped signature]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Certificate frame#Certificate below the horizon]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Certificate statement#Fact outside the judging view]] {level: differential}
// @tg: verifies:: [[openspec:certified-checking#Certificates add no axioms#Certificate using sorry]] {level: differential}
#[test]
fn certificates_built_and_checked_from_rust_equal_the_reference() {
    ensure_lean_path();
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let elpi = ElpiChecker::new(Box::new(codec))
        .expect("the reasoner starts")
        .offline();
    let (mut built, mut checked) = (0, 0);
    for (name, j) in corpus() {
        let r = &j["request"];
        let live = live_of(&r["request"]);
        if r["op"] == "build" {
            let o = obligation(&r["obligation"]);
            let rules = r["rules"].as_str().unwrap();
            let got = elpi
                .build_certificate(
                    &live,
                    &o,
                    r["judgedAt"].as_i64().unwrap(),
                    rules,
                    r["steps"].as_u64().unwrap(),
                )
                .expect("a build");
            let CertBuild::Built(b) = got else {
                panic!("{name}: {got:?}")
            };
            assert_eq!(
                hex(&b),
                j["expected"]["certificate"].as_str().unwrap(),
                "{name}"
            );
            built += 1;
        } else {
            let cert = unhex(r["certificate"].as_str().unwrap());
            let got = elpi
                .check_certificate(&live.elems, r["horizon"].as_i64().unwrap(), &cert)
                .expect("a check");
            let shown = match got {
                CertCheck::Passed => "passed".to_string(),
                CertCheck::Failed(m) => format!("failed at {m}"),
                CertCheck::Unverifiable(m) => format!("unverifiable: {m}"),
                CertCheck::Malformed(m) => format!("malformed: {m}"),
            };
            assert_eq!(shown, j["expected"]["result"].as_str().unwrap(), "{name}");
            checked += 1;
        }
    }
    assert!(
        built >= 2 && checked >= 6,
        "the cert vectors were not found ({built}, {checked})"
    );
    let _ = Mode::Offline(1);
}
