#![allow(dead_code)]
//! Hand-written wire buffers for the ABI tests (the Rust wire module is task 8.1).

pub const HEADER: [u8; 4] = *b"MSQW";

pub fn payload(kind: u8, body: &[u8]) -> Vec<u8> {
    let mut v = HEADER.to_vec();
    v.push(1);
    v.push(kind);
    v.extend_from_slice(body);
    v
}

pub fn text(s: &str) -> Vec<u8> {
    let mut body = (s.len() as u32).to_be_bytes().to_vec();
    body.extend_from_slice(s.as_bytes());
    payload(7, &body)
}

pub fn id(i: u128) -> Vec<u8> {
    payload(9, &i.to_be_bytes())
}

pub fn no_elements() -> Vec<u8> {
    payload(2, &0u32.to_be_bytes())
}

/// One codec call of a test vector: its name, the entry point, the request
/// bytes and the expected status and response bytes.
pub struct VectorCall {
    pub name: String,
    pub call: String,
    pub request: Vec<u8>,
    pub status: i32,
    pub response: Vec<u8>,
}

/// The codec calls of `testvectors/v1/query-codec/<rel>`.
pub fn vector_calls(rel: &str) -> Vec<VectorCall> {
    use base64::Engine;
    let b64 = base64::engine::general_purpose::STANDARD;
    let path = format!("{}/../../testvectors/v1/query-codec/{rel}", env!("CARGO_MANIFEST_DIR"));
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let expected = &v["expected"]["codec"];
    let none = Vec::new();
    v["request"]["codec"]
        .as_array()
        .unwrap_or(&none)
        .iter()
        .map(|c| {
            let name = c["name"].as_str().unwrap().to_string();
            let e = &expected[name.as_str()];
            let mut response = b64.decode(e["response"].as_str().unwrap()).unwrap();
            // The vector's response is the status byte, then the body.
            response.remove(0);
            VectorCall {
                call: c["call"].as_str().unwrap().to_string(),
                request: b64.decode(c["request"].as_str().unwrap()).unwrap(),
                status: e["status"].as_i64().unwrap() as i32,
                response,
                name,
            }
        })
        .collect()
}

/// The entry point a vector call names.
pub fn entry(call: &str) -> metastrudel_lean_sys::EntryPoint {
    use metastrudel_lean_sys::*;
    match call {
        "parse" => metastrudel_parse,
        "print" => metastrudel_print,
        "encode" => metastrudel_encode,
        "decode" => metastrudel_decode,
        "clauses" => metastrudel_clauses,
        "heads" => metastrudel_heads,
        "retract" => metastrudel_retract,
        "echo" => metastrudel_echo,
        other => panic!("unknown codec call {other}"),
    }
}

/// Every encode call of the codec vectors, with a request and expected reply.
pub fn encode_calls() -> Vec<VectorCall> {
    let root = format!("{}/../../testvectors/v1/query-codec", env!("CARGO_MANIFEST_DIR"));
    let mut files: Vec<String> = Vec::new();
    for d in std::fs::read_dir(&root).unwrap() {
        let d = d.unwrap().path();
        for f in std::fs::read_dir(&d).unwrap() {
            let f = f.unwrap().path();
            files.push(f.strip_prefix(&root).unwrap().to_string_lossy().into_owned());
        }
    }
    files.sort();
    files.iter().flat_map(|f| vector_calls(f)).filter(|c| c.call == "encode").collect()
}
