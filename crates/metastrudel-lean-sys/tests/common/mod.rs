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
