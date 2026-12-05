//! `cargo xtask save-vector [LOG|-] [--name NAME]`: take the `VECTOR: {...}`
//! line that a failing differential test prints (its shrunk sequence in
//! vector format) and write it to `testvectors/v1/regressions/NAME.json`, or,
//! for a format 2 vector (a query divergence), to `testvectors/v2/regressions/NAME.json`,
//! and for a format 3 vector (a divergence with compaction, reopen or retain
//! steps, add-persistent-stores 9.2), to `testvectors/v3/regressions/NAME.json`.

mod agent_bench;

use std::io::Read;
use std::path::PathBuf;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("save-vector") => save_vector(&args[1..]),
        Some("agent-bench-serve") => agent_bench::serve(),
        _ => {
            eprintln!("usage: cargo xtask <save-vector [LOG|-] [--name NAME] | agent-bench-serve>");
            std::process::exit(2)
        }
    }
}

fn save_vector(args: &[String]) {
    let src = args.iter().find(|a| {
        !a.starts_with("--")
            && args
                .iter()
                .position(|x| x == "--name")
                .is_none_or(|i| args.get(i + 1) != Some(a))
    });
    let mut text = String::new();
    match src.map(String::as_str) {
        None | Some("-") => {
            std::io::stdin().read_to_string(&mut text).unwrap();
        }
        Some(path) => {
            text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"))
        }
    }
    let line = text
        .lines()
        .rev()
        .find_map(|l| l.split_once("VECTOR: ").map(|(_, v)| v.trim().to_string()));
    let Some(json) = line else {
        eprintln!("no `VECTOR: ` line found");
        std::process::exit(1)
    };
    // the JSON value may be followed by the rest of the test's message
    let mut v: serde_json::Value = serde_json::Deserializer::from_str(&json)
        .into_iter::<serde_json::Value>()
        .next()
        .expect("a vector")
        .expect("vector JSON");
    let name = args
        .iter()
        .position(|a| a == "--name")
        .and_then(|i| args.get(i + 1))
        .cloned()
        .unwrap_or_else(|| {
            format!(
                "divergence-{}",
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_secs()
            )
        });
    v["scenario"] = serde_json::json!(name);
    let corpus = match v["format"].as_u64() {
        Some(3) => "v3",
        Some(2) => "v2",
        _ => "v1",
    };
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../testvectors").join(corpus).join("regressions");
    std::fs::create_dir_all(&dir).unwrap();
    let out = dir.join(format!("{name}.json"));
    std::fs::write(&out, serde_json::to_string_pretty(&v).unwrap() + "\n").unwrap();
    println!("wrote {}", out.display());
}
