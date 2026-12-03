//! The Finalised row of the lifecycle table, in its own binary: `finalised()`
//! starts the pool (Ready), then finalises once (Ready → Finalised).

mod common;
use common::*;
use metastrudel_lean_sys::*;
use std::sync::Once;

static FINALISE: Once = Once::new();

fn finalised() -> &'static Pool {
    let p = pool().expect("the pool starts");
    FINALISE.call_once(|| {
        assert_eq!(unsafe { metastrudel_finalize() }, STATUS_OK, "Ready → Finalised");
    });
    p
}

// @tg: verifies:: [[openspec:query-codec#Lean runtime lifecycle#Call after finalize]] {level: integration}
#[test]
fn finalised_codec_calls_are_status_3() {
    let p = finalised();
    let dec = [id(70100), id(1), no_elements()].concat();
    assert_eq!(p.call(Lane::Reserved, metastrudel_decode, dec.clone()), Err(CallError::NotReady));
    assert_eq!(p.call(Lane::Offline, metastrudel_encode, dec), Err(CallError::NotReady));
}

// @tg: verifies:: [[openspec:query-codec#Lean runtime lifecycle#No re-initialisation]] {level: integration}
#[test]
fn finalised_init_is_status_3_and_calls_stay_refused() {
    let p = finalised();
    assert_eq!(unsafe { metastrudel_init() }, STATUS_NOT_READY);
    assert_eq!(p.call(Lane::Reserved, metastrudel_echo, text("x")), Err(CallError::NotReady));
    // A new pool cannot start either: its init is refused.
    assert_eq!(Pool::start(Config::default()).err(), Some(StartError::Init(STATUS_NOT_READY)));
}

#[test]
fn finalised_finalize_does_nothing() {
    finalised();
    assert_eq!(unsafe { metastrudel_finalize() }, STATUS_OK);
}

#[test]
fn finalised_abi_version_and_buf_free_work() {
    finalised();
    assert_eq!(unsafe { metastrudel_abi_version() }, ABI_VERSION);
    unsafe { metastrudel_buf_free(std::ptr::null_mut()) };
}
