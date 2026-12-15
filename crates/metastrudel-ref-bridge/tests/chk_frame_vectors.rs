//! The frame digests of `testvectors/v1/certified-checking/` (add-certified-checking 6.1): for every
//! `judge` vector, and its `twin`, the Rust [`FrameView`] over the graph the request commits has
//! exactly the digest the Lean reference wrote, so the two list the same Frame
//! ([[openspec:certified-checking#Frame digest]], [[openspec:certified-checking#Judging view]]), and
//! the ElpiChecker gives the outcome and the steps used that the reference recorded.

use metastrudel_codec::LeanCodec;
use metastrudel_core::check::{parse_mode, FrameView, Mode, Obligation, Outcome};
use metastrudel_reason_elpi::checker::ElpiChecker;
use metastrudel_core::kernel::{commit_graph, view, Present};
use metastrudel_core::{identity, vocab, AsOf, Value};
use metastrudel_store_conformance::vectors::{parse_id, parse_request, parse_term};
use serde_json::Value as J;
use std::path::Path;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn obligation(j: &J) -> Obligation {
    let s = |k: &str| j[k].as_str().unwrap_or_else(|| panic!("{k}"));
    let mode = match s("mode") {
        "commit 0" => Mode::Commit(0),
        m => parse_mode(&Value::str(m)).unwrap_or_else(|| panic!("mode {m}")),
    };
    Obligation {
        pred: parse_id(&j["pred"]).unwrap(),
        mode,
        ctx: parse_id(&j["ctx"]).unwrap(),
        carrier: parse_id(&j["carrier"]).unwrap(),
        subject: parse_term(&j["subject"]).unwrap(),
        refined: parse_id(&j["refined"]).unwrap(),
    }
}

/// The live Elements after the request's commits through the kernel.
fn live_of(serve: &J) -> (Present, i64) {
    let r = parse_request(&serve["request"]).unwrap();
    let mut g = vocab::base();
    let mut last = 0;
    for (i, (d, clock)) in r.commits.iter().enumerate() {
        let (g2, res) = commit_graph(identity::blake3, &g, d, *clock)
            .unwrap_or_else(|vs| panic!("commit {i} ({} ops): {} violations, first {:?}", d.len(), vs.len(), vs.first()));
        g = g2;
        last = res.tx;
    }
    (Present::new(view(&g, AsOf::Now)), last)
}

fn check(name: &str, serve: &J, expected: &J, codec: &LeanCodec) -> usize {
    let (live, last) = live_of(serve);
    let judged = expected["judged"].as_array().expect("judged");
    let checker = ElpiChecker::new(Box::new(*codec)).expect("the checker");
    for jd in judged {
        let o = obligation(&jd["obligation"]);
        let f = FrameView::build(&live, codec, &o, AsOf::Tx(last)).expect("frame");
        assert_eq!(hex(&f.digest()), jd["frameDigest"].as_str().unwrap(), "{name}: frame digest of {o:?}");
        // the same judgment on lean-elpi: the outcome and the exact steps the reference recorded
        let (outcome, steps) = checker.judge_one(&live, AsOf::Tx(last), &o).expect("judged");
        let want = match jd["outcome"].as_str().unwrap() {
            "holds" => Outcome::Holds,
            "fails" => Outcome::Fails,
            "budget" => Outcome::Budget,
            _ => Outcome::Error,
        };
        assert_eq!((outcome, steps), (want, jd["steps"].as_u64().unwrap()), "{name}: judgment of {o:?}");
    }
    judged.len()
}

#[test]
fn rust_frames_have_the_digests_the_reference_wrote() {
    let codec = LeanCodec::new().expect("the Lean pool starts");
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/certified-checking");
    let mut compared = 0;
    let mut stack = vec![dir];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(d).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|x| x == "json") {
                let j: J = serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
                if j["request"]["kind"] != "judge" {
                    continue;
                }
                let name = p.display().to_string();
                compared += check(&name, &j["request"], &j["expected"], &codec);
                if j.get("twin").is_some() {
                    compared += check(&format!("{name} (twin)"), &j["twin"]["request"], &j["twin"]["expected"], &codec);
                }
            }
        }
    }
    assert!(compared >= 3, "the judge vectors were not found ({compared})");
}

