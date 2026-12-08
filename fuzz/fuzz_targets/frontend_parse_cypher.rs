//! The Cypher parser under arbitrary text (add-query-frontends task 7.5): `names`
//! parses through the FFI and returns the surface names or a `FrontendError`,
//! and never panics, aborts or surfaces a Lean exception.
#![no_main]
use libfuzzer_sys::fuzz_target;
use metastrudel_frontends::ffi;
use metastrudel_frontends::{CompileError, Lang};
use metastrudel_lean_sys as sys;

// @tg: verifies:: [[openspec:frontends#First fault is reported]] {level: integration}
fuzz_target!(|data: &[u8]| {
    let Ok(src) = std::str::from_utf8(data) else { return };
    let pool = sys::pool().expect("the Lean pool starts");
    match ffi::names(pool, Lang::Cypher, src) {
        Ok(_) | Err(CompileError::Frontend(_)) => {}
        Err(e) => panic!("parser failed outside FrontendError: {e}"),
    }
});
