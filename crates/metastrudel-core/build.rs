//! Generate the prelude and shipped-vocabulary tables from
//! `testvectors/v1/prelude.json` and `testvectors/v1/q-vocab.json`, which
//! `metastrudel-ref gen` writes from `Prelude.lean` and `Vocab.lean`.
use std::{env, fs, path::Path};

/// Standard base64 (with padding), enough for the vector files.
fn b64(s: &str) -> Vec<u8> {
    let val = |c: u8| match c {
        b'A'..=b'Z' => c - b'A',
        b'a'..=b'z' => c - b'a' + 26,
        b'0'..=b'9' => c - b'0' + 52,
        b'+' => 62,
        b'/' => 63,
        _ => panic!("bad base64 byte {c}"),
    };
    let bytes: Vec<u8> = s.bytes().filter(|&c| c != b'=').collect();
    let mut out = Vec::new();
    for chunk in bytes.chunks(4) {
        let v: Vec<u32> = chunk.iter().map(|&c| val(c) as u32).collect();
        let n = v.iter().enumerate().fold(0u32, |a, (i, x)| a | x << (18 - 6 * i));
        out.push((n >> 16) as u8);
        if v.len() > 2 {
            out.push((n >> 8) as u8);
        }
        if v.len() > 3 {
            out.push(n as u8);
        }
    }
    out
}

/// The shipped `q:` vocabulary from `testvectors/v1/q-vocab.json` (design D1).
fn vocab() {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/q-vocab.json");
    println!("cargo:rerun-if-changed={}", src.display());
    let j: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&src).expect("q-vocab.json")).unwrap();
    let hex = |v: &serde_json::Value| format!("0x{}", v.as_str().unwrap());
    let mut rows = String::new();
    for e in j["elements"].as_array().unwrap() {
        let link = match &e["link"] {
            serde_json::Value::Null => "None".to_string(),
            l => {
                let o = &l["object"];
                let obj = if let Some(r) = o.get("ref") {
                    format!("VocabObject::Ref({})", hex(r))
                } else {
                    let s = o["val"]["str"].as_str().expect("a card object is a Str");
                    format!("VocabObject::Str({:?})", String::from_utf8(b64(s)).unwrap())
                };
                format!("Some(({}, {obj}))", hex(&l["subject"]))
            }
        };
        rows.push_str(&format!(
            "    ({}, {}, {}, {}),\n",
            hex(&e["id"]),
            hex(&e["home"]),
            hex(&e["type"]),
            link
        ));
    }
    let list = |key: &str, field: &str| {
        let mut s = String::new();
        for n in j[key].as_array().unwrap() {
            s.push_str(&format!("    ({}, {:?}),\n", hex(&n["id"]), n[field].as_str().unwrap()));
        }
        s
    };
    let (names, builtins) = (list("names", "name"), list("builtins", "spelling"));
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("vocab_table.rs");
    fs::write(
        out,
        format!(
            "/// (id, home, type, link (subject, object)) of a shipped `q:` element.\n\
             pub type VocabRow = (u128, u128, u128, Option<(u128, VocabObject)>);\n\
             /// Every shipped `q:` element, in the order of the Lean table.\n\
             pub const VOCAB_ROWS: &[VocabRow] = &[\n{rows}];\n\
             /// Names of the shipped elements.\n\
             pub const VOCAB_NAMES: &[(u128, &str)] = &[\n{names}];\n\
             /// Surface spellings of the shipped builtins.\n\
             pub const BUILTIN_SPELLINGS: &[(u128, &str)] = &[\n{builtins}];\n"
        ),
    )
    .unwrap();
}

/// The shipped `chk:` vocabulary from `testvectors/v1/chk-vocabulary.json` (add-certified-checking
/// design D6): atoms only, so a row is `(id, home, type)`.
fn chk() {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/chk-vocabulary.json");
    println!("cargo:rerun-if-changed={}", src.display());
    let j: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&src).expect("chk-vocabulary.json")).unwrap();
    let hex = |v: &serde_json::Value| format!("0x{}", v.as_str().unwrap());
    let mut rows = String::new();
    for e in j["elements"].as_array().unwrap() {
        assert!(e["link"].is_null(), "a chk: element is an atom");
        rows.push_str(&format!("    ({}, {}, {}),\n", hex(&e["id"]), hex(&e["home"]), hex(&e["type"])));
    }
    let mut names = String::new();
    for n in j["names"].as_array().unwrap() {
        names.push_str(&format!("    ({}, {:?}),\n", hex(&n["id"]), n["name"].as_str().unwrap()));
    }
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("chk_table.rs");
    fs::write(
        out,
        format!(
            "/// (id, home, type) of a shipped `chk:` element.\npub type ChkRow = (u128, u128, u128);\n\
             /// Every shipped `chk:` element, in the order of the Lean table.\n\
             pub const CHK_ROWS: &[ChkRow] = &[\n{rows}];\n\
             /// Names of the shipped `chk:` elements.\n\
             pub const CHK_NAMES: &[(u128, &str)] = &[\n{names}];\n"
        ),
    )
    .unwrap();
}

fn main() {
    vocab();
    chk();
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testvectors/v1/prelude.json");
    println!("cargo:rerun-if-changed={}", src.display());
    let j: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&src).expect("prelude.json")).unwrap();
    let hex = |v: &serde_json::Value| format!("0x{}", v.as_str().unwrap());
    let mut rows = String::new();
    for e in j["elements"].as_array().unwrap() {
        let link = match &e["link"] {
            serde_json::Value::Null => "None".to_string(),
            l => format!(
                "Some(({}, {}))",
                hex(&l["subject"]),
                hex(&l["object"]["ref"])
            ),
        };
        rows.push_str(&format!(
            "    ({}, {}, {}, {}),\n",
            hex(&e["id"]),
            hex(&e["home"]),
            hex(&e["type"]),
            link
        ));
    }
    let mut names = String::new();
    for n in j["names"].as_array().unwrap() {
        names.push_str(&format!(
            "    ({}, {:?}),\n",
            hex(&n["id"]),
            n["name"].as_str().unwrap()
        ));
    }
    let out = Path::new(&env::var("OUT_DIR").unwrap()).join("prelude_table.rs");
    fs::write(
        out,
        format!(
            "/// (id, home, type, link (subject, object)) of a prelude element.\npub type PreludeRow = (u128, u128, u128, Option<(u128, u128)>);\n/// Every prelude element.\npub const PRELUDE_ROWS: &[PreludeRow] = &[\n{rows}];\n\
             pub const PRELUDE_NAMES: &[(u128, &str)] = &[\n{names}];\n"
        ),
    )
    .unwrap();
}
