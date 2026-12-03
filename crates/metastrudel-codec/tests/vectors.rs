//! Vector replay (task 9.2): every codec call of `testvectors/v1/query-codec`
//! goes through the ABI on the Lean pool, and its status, response bytes and
//! readable summary must equal the vector's. The golden query ids are checked
//! end to end through `LeanCodec`, and doctored vectors must fail the harness.

use base64::Engine;
use metastrudel_codec::wire::{self, Payload};
use metastrudel_codec::{root_of, Codec, LeanCodec};
use metastrudel_core::query::{ErrorAt, Local};
use metastrudel_core::types::Id;
use metastrudel_lean_sys::{self as sys, EntryPoint, Lane};
use serde_json::{json, Map, Value as J};
use std::path::{Path, PathBuf};

fn b64() -> base64::engine::GeneralPurpose {
    base64::engine::general_purpose::STANDARD
}

fn root_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1")
}

/// Every vector file under `query-codec/`, sorted.
fn vector_files() -> Vec<PathBuf> {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        for e in std::fs::read_dir(d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "json") {
                out.push(p);
            }
        }
    }
    let mut out = Vec::new();
    walk(&root_dir().join("query-codec"), &mut out);
    out.sort();
    out
}

fn read(p: &Path) -> J {
    serde_json::from_str(&std::fs::read_to_string(p).unwrap()).unwrap()
}

fn entry(call: &str) -> Option<EntryPoint> {
    Some(match call {
        "parse" => sys::metastrudel_parse,
        "print" => sys::metastrudel_print,
        "encode" => sys::metastrudel_encode,
        "decode" => sys::metastrudel_decode,
        "clauses" => sys::metastrudel_clauses,
        "retract" => sys::metastrudel_retract,
        "echo" => sys::metastrudel_echo,
        _ => return None,
    })
}

fn hex(x: Id) -> String {
    format!("{:032x}", x.0)
}

fn local_j(l: &Local) -> J {
    match l {
        Local::Pred { name, arity } => json!(format!("{name}/{arity}")),
        Local::Sym { name } => json!(name.as_str()),
    }
}

fn at_j(a: &ErrorAt) -> J {
    match a {
        ErrorAt::None => J::Null,
        ErrorAt::Pos { line, col } => json!({"line": line, "col": col}),
        ErrorAt::Id(x) => json!(hex(*x)),
    }
}

/// The readable summary of a response, as `CodecVectors.summary` writes it.
/// The root of a program is its encoding's `q:Program` atom (`rootId`).
fn summary(codec: &LeanCodec, home: Option<Id>, ps: &[Payload]) -> Result<Map<String, J>, String> {
    let root = |q, ls: &[Local]| -> Result<J, String> {
        let h = home.ok_or("no home in the request")?;
        let els = codec.encode(h, q, ls).map_err(|e| format!("encode for the root: {e:?}"))?;
        Ok(json!(hex(root_of(&els).ok_or("no q:Program")?)))
    };
    let mut m = Map::new();
    match ps {
        [Payload::CodecError(e)] => {
            m.insert("error".into(), json!({"code": wire::code_name(e.code), "at": at_j(&e.at), "detail": e.detail}));
        }
        [Payload::Program(q), Payload::Locals(ls), Payload::Hints(hs)] => {
            m.insert("root".into(), root(q, ls)?);
            m.insert("locals".into(), ls.iter().map(local_j).collect());
            m.insert("hints".into(), json!(hs));
        }
        [Payload::Program(q), Payload::Locals(ls)] => {
            m.insert("root".into(), root(q, ls)?);
            m.insert("locals".into(), ls.iter().map(local_j).collect());
        }
        [Payload::NewElements(ns)] => {
            m.insert("root".into(), root_of(ns).map_or(J::Null, |r| json!(hex(r))));
            m.insert("elements".into(), json!(ns.len()));
        }
        [Payload::Text(t)] => {
            m.insert("text".into(), json!(t));
        }
        [Payload::Ids(is)] => {
            m.insert("ids".into(), is.iter().map(|x| json!(hex(*x))).collect());
        }
        [Payload::Clauses(cs)] => {
            m.insert("clauses".into(), json!(cs.len()));
        }
        _ => {}
    }
    Ok(m)
}

/// Replays the codec calls of one vector; the number of calls, or the first mismatch.
fn replay(codec: &LeanCodec, v: &J) -> Result<usize, String> {
    let pool = sys::pool().map_err(|e| format!("pool: {e:?}"))?;
    let none = Vec::new();
    let calls = v["request"]["codec"].as_array().unwrap_or(&none);
    for c in calls {
        let name = c["name"].as_str().ok_or("call without a name")?;
        let f = entry(c["call"].as_str().unwrap_or("")).ok_or(format!("{name}: unknown call"))?;
        let req = b64().decode(c["request"].as_str().unwrap_or("")).map_err(|e| format!("{name}: {e}"))?;
        let exp = &v["expected"]["codec"][name];
        let exp_resp = b64().decode(exp["response"].as_str().unwrap_or("")).map_err(|e| format!("{name}: {e}"))?;

        let r = req.clone();
        // SAFETY: `f` is an entry point of the shim, and `r` lives until it returns.
        let (status, body) = pool
            .run(Lane::Reserved, move || unsafe { sys::call_raw(f, &r) })
            .map_err(|e| format!("{name}: {e:?}"))?;
        if Some(status as i64) != exp["status"].as_i64() {
            return Err(format!("{name}: status {status}, expected {}", exp["status"]));
        }
        let mut resp = vec![status as u8];
        resp.extend_from_slice(&body);
        if resp != exp_resp {
            return Err(format!("{name}: the response bytes differ"));
        }

        let home = match wire::decode(&req).ok().as_deref() {
            Some([Payload::Id(h), ..]) => Some(*h),
            _ => None,
        };
        let got = match wire::decode(&body) {
            Ok(ps) => summary(codec, home, &ps).map_err(|e| format!("{name}: {e}"))?,
            Err(_) => Map::new(),
        };
        let mut want = exp.as_object().cloned().unwrap_or_default();
        want.remove("status");
        want.remove("response");
        if got != want {
            return Err(format!("{name}: summary {} differs from {}", J::Object(got), J::Object(want)));
        }
    }
    Ok(calls.len())
}

fn codec() -> LeanCodec {
    LeanCodec::new().expect("the Lean pool starts")
}

// @tg: verifies:: [[openspec:query-codec#Codec test vectors#Codec vector replay]] {level: integration}
#[test]
fn every_codec_vector_replays_through_the_abi() {
    let c = codec();
    let files = vector_files();
    assert!(files.len() >= 80, "the corpus has {} vectors", files.len());
    let mut calls = 0;
    let mut failures = Vec::new();
    for f in &files {
        match replay(&c, &read(f)) {
            Ok(n) => calls += n,
            Err(e) => failures.push(format!("{}: {e}", f.display())),
        }
    }
    assert!(failures.is_empty(), "{} vectors fail:\n{}", failures.len(), failures.join("\n"));
    assert!(calls >= 200, "only {calls} codec calls replayed");
}

// @tg: verifies:: [[openspec:query-codec#Query content ids#Golden query ids are stable]] {level: unit}
#[test]
fn golden_query_ids_are_stable() {
    let c = codec();
    let g = read(&root_dir().join("golden-query-ids.json"));
    assert_eq!((g["format"].as_i64(), g["hash"].as_str()), (Some(1), Some("blake3")));
    let home = Id(u128::from_str_radix(g["home"].as_str().unwrap(), 16).unwrap());
    // The name table of each program is the one its golden vector parsed with.
    let v = read(&root_dir().join("query-codec/query-content-ids/golden-query-ids-are-stable.json"));
    let programs = g["programs"].as_array().unwrap();
    assert_eq!(programs.len(), 5);
    for p in programs {
        let name = p["name"].as_str().unwrap();
        let call = v["request"]["codec"].as_array().unwrap().iter().find(|c| c["name"] == name).unwrap();
        let req = wire::decode(&b64().decode(call["request"].as_str().unwrap()).unwrap()).unwrap();
        let [Payload::Id(h), Payload::NameTable(names), Payload::Text(text)] = req.as_slice() else {
            panic!("{name}: not a parse request");
        };
        assert_eq!((*h, text.as_str()), (home, p["text"].as_str().unwrap()), "{name}");
        let (q, ls, _) = c.parse(text, names, home).unwrap();
        let root = root_of(&c.encode(home, &q, &ls).unwrap()).unwrap();
        assert_eq!(hex(root), p["root"].as_str().unwrap(), "{name}: the golden root id moved");
    }
}

#[test]
fn a_doctored_vector_fails_the_harness() {
    let c = codec();
    let path = root_dir().join("query-codec/query-content-ids/golden-query-ids-are-stable.json");
    let v = read(&path);
    assert_eq!(replay(&c, &v), Ok(15));

    let doctor = |f: &dyn Fn(&mut J)| {
        let mut d = v.clone();
        f(&mut d);
        replay(&c, &d)
    };
    // A changed status, response byte, root, text or hint each fails.
    type Doctoring<'a> = (&'a str, Box<dyn Fn(&mut J)>);
    let cases: Vec<Doctoring> = vec![
        ("status", Box::new(|d| d["expected"]["codec"]["owners"]["status"] = json!(1))),
        ("response", Box::new(|d| {
            let e = &mut d["expected"]["codec"]["owners.encode"]["response"];
            let mut b = b64().decode(e.as_str().unwrap()).unwrap();
            let last = b.len() - 1;
            b[last] ^= 1;
            *e = json!(b64().encode(b));
        })),
        ("root", Box::new(|d| d["expected"]["codec"]["reach.encode"]["root"] = json!("0".repeat(32)))),
        ("text", Box::new(|d| d["expected"]["codec"]["blocks.print"]["text"] = json!("p X.\n"))),
        ("hints", Box::new(|d| d["expected"]["codec"]["scoped"]["hints"] = json!(["A B"]))),
    ];
    for (what, f) in cases {
        assert!(doctor(&*f).is_err(), "a doctored {what} passed the harness");
    }
}

// @tg: verifies:: [[openspec:query-codec#Codec exported over the C ABI#Encode through the ABI]] {level: integration}
#[test]
fn encode_through_the_abi() {
    let v = read(&root_dir().join("query-codec/codec-exported-over-the-c-abi/encode-through-the-abi.json"));
    let calls = v["request"]["codec"].as_array().unwrap();
    assert!(calls.iter().any(|c| c["call"] == "encode"), "the vector has an encode call");
    // The response bytes equal the ones metastrudel-ref wrote.
    assert_eq!(replay(&codec(), &v), Ok(calls.len()));
}
