//! The codec ABI under arbitrary bytes (add-query-codec task 9.5): every call
//! to `metastrudel_echo` and `metastrudel_decode` returns a defined status
//! (0–4) and never crashes or aborts, and Lean accepts a request exactly when
//! the Rust mirror of the wire format decodes it.
#![no_main]
use libfuzzer_sys::fuzz_target;
use metastrudel_codec::wire;
use metastrudel_lean_sys::{self as sys, Lane};

// @tg: verifies:: [[openspec:query-codec#ABI request limits]] {level: integration}
fuzz_target!(|data: &[u8]| {
    let pool = sys::pool().expect("the Lean pool starts");
    for f in [sys::metastrudel_echo as sys::EntryPoint, sys::metastrudel_decode] {
        let req = data.to_vec();
        // SAFETY: an entry point of the shim; `req` lives until it returns.
        let (status, _) = pool.run(Lane::Reserved, move || unsafe { sys::call_raw(f, &req) }).expect("no panic on the worker");
        assert!((0..=4).contains(&status), "undefined status {status}");
        assert_ne!(status, 4, "a Lean exception on bytes the decoder should refuse");
    }
    let req = data.to_vec();
    let (status, _) = pool.run(Lane::Reserved, move || unsafe { sys::call_raw(sys::metastrudel_echo, &req) }).unwrap();
    let rust = pool.run(Lane::Reserved, { let d = data.to_vec(); move || wire::decode(&d).is_ok() }).unwrap();
    assert_eq!(status == 0, rust, "Lean and the Rust wire mirror disagree on a request");
});
