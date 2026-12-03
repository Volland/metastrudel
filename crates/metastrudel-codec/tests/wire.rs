//! The Rust wire mirror against the bytes Lean wrote: every request and every
//! response of the codec vectors (testvectors/v1/query-codec) decodes, and
//! re-encodes to exactly the same bytes.

use base64::Engine;
use metastrudel_codec::wire::{self, code_name, code_of, Payload};
use metastrudel_core::query::{CodecErrorCode, ErrorAt};

struct Call {
    file: String,
    name: String,
    request: Vec<u8>,
    status: u8,
    response: Vec<u8>,
    summary: serde_json::Value,
}

fn calls() -> Vec<Call> {
    let b64 = base64::engine::general_purpose::STANDARD;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/query-codec");
    let mut files = Vec::new();
    for d in std::fs::read_dir(&root).unwrap() {
        for f in std::fs::read_dir(d.unwrap().path()).unwrap() {
            files.push(f.unwrap().path());
        }
    }
    files.sort();
    let mut out = Vec::new();
    for f in files {
        let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&f).unwrap()).unwrap();
        for c in v["request"]["codec"].as_array().cloned().unwrap_or_default() {
            let name = c["name"].as_str().unwrap().to_string();
            let e = &v["expected"]["codec"][name.as_str()];
            let mut response = b64.decode(e["response"].as_str().unwrap()).unwrap();
            let status = response.remove(0);
            out.push(Call {
                file: f.display().to_string(),
                request: b64.decode(c["request"].as_str().unwrap()).unwrap(),
                status,
                response,
                summary: e.clone(),
                name,
            });
        }
    }
    out
}

// @tg: verifies:: [[openspec:query-codec#ABI payloads and statuses]] {level: integration}
#[test]
fn every_vector_buffer_round_trips_through_the_mirror() {
    let calls = calls();
    assert!(calls.len() > 100, "{} calls", calls.len());
    let mut kinds = std::collections::BTreeSet::new();
    for c in &calls {
        let at = format!("{} {}", c.file, c.name);
        match wire::decode(&c.request) {
            Ok(ps) => {
                assert_eq!(wire::encode(&ps), c.request, "request of {at}");
                kinds.extend(ps.iter().map(Payload::kind));
            }
            // Only a request Lean refused may fail to decode here.
            Err(_) => assert_eq!(c.status, 2, "request of {at}"),
        }
        let ps = wire::decode(&c.response).unwrap_or_else(|e| panic!("response of {at}: {e:?}"));
        assert_eq!(wire::encode(&ps), c.response, "response of {at}");
        kinds.extend(ps.iter().map(Payload::kind));
    }
    // Every payload kind appears in some buffer.
    assert_eq!(kinds.into_iter().collect::<Vec<_>>(), (1..=11).collect::<Vec<u8>>());
}

#[test]
fn malformed_buffers_are_refused() {
    let ok = wire::encode(&[Payload::Text("x".into())]);
    assert!(wire::decode(&ok[..ok.len() - 1]).is_err());
    let mut kind = ok.clone();
    kind[5] = 200;
    assert!(wire::decode(&kind).is_err());
    let mut fmt = ok.clone();
    fmt[4] = 2;
    assert!(wire::decode(&fmt).is_err());
    // A program nested past MAX_DEPTH is refused, one level less is not.
    let nest = |n: usize| {
        let mut t = metastrudel_core::query::Term::Var(0);
        for _ in 0..n {
            t = metastrudel_core::query::Term::Lam(0, Box::new(t));
        }
        let c = metastrudel_core::query::Clause { pred: metastrudel_core::types::Id(1), args: vec![t], body: vec![] };
        wire::encode(&[Payload::Program(metastrudel_core::query::Program { clauses: vec![c] })])
    };
    let (ok, deep) = std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || (wire::decode(&nest(wire::MAX_DEPTH - 1)).is_ok(), wire::decode(&nest(wire::MAX_DEPTH)).is_err()))
        .unwrap()
        .join()
        .unwrap();
    assert!(ok && deep);
}

// @tg: verifies:: [[openspec:query-codec#Codec error codes]] {level: integration}
#[test]
fn codec_error_mirror_has_the_sixteen_codes() {
    let all: Vec<CodecErrorCode> = (0..=255u8).filter_map(code_of).collect();
    assert_eq!(all.len(), 16);
    assert!(all.iter().enumerate().all(|(i, c)| *c as u8 == i as u8 + 1));
    let names: Vec<&str> = all.iter().map(|c| code_name(*c)).collect();
    assert_eq!(names, [
        "parse-error", "unsupported-construct", "unsupported-builtin", "float-number", "bad-value",
        "unknown-name", "ambiguous-name", "bad-arity", "bad-slot", "head-not-predicate",
        "not-a-program", "missing-node", "malformed-node", "non-canonical", "too-large", "not-a-clause",
    ]);
    // Every codec error Lean returned decodes to the code, position and detail of its summary.
    let mut seen = std::collections::BTreeSet::new();
    for c in calls().into_iter().filter(|c| c.status == 1) {
        let s = &c.summary["error"];
        match wire::decode(&c.response).unwrap().as_slice() {
            [Payload::CodecError(e)] => {
                assert_eq!(code_name(e.code), s["code"].as_str().unwrap(), "{} {}", c.file, c.name);
                assert_eq!(e.detail, s["detail"].as_str().unwrap());
                match e.at {
                    ErrorAt::Pos { line, col } => {
                        assert_eq!((line as u64, col as u64), (s["at"]["line"].as_u64().unwrap(), s["at"]["col"].as_u64().unwrap()))
                    }
                    ErrorAt::Id(x) => assert_eq!(format!("{:032x}", x.0), s["at"].as_str().unwrap()),
                    ErrorAt::None => assert!(s["at"].is_null()),
                }
                seen.insert(e.code as u8);
            }
            other => panic!("{other:?}"),
        }
    }
    assert!(seen.len() >= 10, "codes seen in vectors: {seen:?}");
}
