//! The Uninitialised row of the lifecycle table. Nothing in this binary calls
//! `init`, so every test sees the runtime Uninitialised. (`init` from
//! Uninitialised is the first step of `lifecycle_ready`.)

mod common;
use common::*;
use metastrudel_lean_sys::*;

// @tg: verifies:: [[openspec:query-codec#Lean runtime lifecycle]] {level: integration}
#[test]
fn uninitialised_codec_calls_are_status_3() {
    for f in [metastrudel_encode, metastrudel_decode, metastrudel_clauses, metastrudel_heads, metastrudel_parse,
              metastrudel_print, metastrudel_retract, metastrudel_echo] {
        assert_eq!(unsafe { call_raw(f, &text("x")) }.0, STATUS_NOT_READY);
    }
}

#[test]
fn uninitialised_finalize_is_status_3() {
    assert_eq!(unsafe { metastrudel_finalize() }, STATUS_NOT_READY);
    // ...and leaves the runtime Uninitialised.
    assert_eq!(unsafe { call_raw(metastrudel_echo, &text("x")) }.0, STATUS_NOT_READY);
}

#[test]
fn uninitialised_abi_version_is_1() {
    assert_eq!(unsafe { metastrudel_abi_version() }, ABI_VERSION);
}

#[test]
fn uninitialised_buf_free_accepts_null_and_malloc() {
    unsafe {
        metastrudel_buf_free(std::ptr::null_mut());
        extern "C" { fn malloc(n: usize) -> *mut u8; }
        metastrudel_buf_free(malloc(16));
    }
}
