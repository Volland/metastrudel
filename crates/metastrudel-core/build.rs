//! Generate the prelude table from `testvectors/v1/prelude.json`, which
//! `metastrudel-ref gen` writes from `lean/Metastrudel/Prelude.lean`.
use std::{env, fs, path::Path};

fn main() {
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
