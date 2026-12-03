//! The Ready row of the lifecycle table: every test starts the pool, whose
//! reserved worker calls `init` (Uninitialised → Ready, or nothing in Ready).
//! Nothing in this binary calls `finalize`.

mod common;
use common::*;
use metastrudel_lean_sys::*;

fn ready() -> &'static Pool {
    pool().expect("the pool starts and initialises the runtime")
}

// @tg: verifies:: [[openspec:query-codec#Lean runtime lifecycle]] {level: integration}
#[test]
fn init_moves_to_ready_and_does_nothing_in_ready() {
    ready();
    assert_eq!(unsafe { metastrudel_init() }, STATUS_OK);
    assert_eq!(ready().run(Lane::Reserved, || unsafe { metastrudel_init() }), Ok(STATUS_OK));
}

#[test]
fn ready_codec_calls_run() {
    let p = ready();
    let req = [id(70100), text("owners")].concat();
    assert_eq!(p.call(Lane::Reserved, metastrudel_echo, req.clone()), Ok(req.clone()));
    assert_eq!(p.call(Lane::Offline, metastrudel_echo, req.clone()), Ok(req));
    let dec = [id(70100), id(1), no_elements()].concat();
    assert!(matches!(p.call(Lane::Reserved, metastrudel_decode, dec), Err(CallError::Codec(_))));
}

#[test]
fn ready_abi_version_is_1() {
    ready();
    assert_eq!(unsafe { metastrudel_abi_version() }, ABI_VERSION);
}

#[test]
fn ready_buf_free_frees_a_response() {
    ready();
    let req = text("x");
    let r = ready().run(Lane::Reserved, move || unsafe {
        let mut out: *mut u8 = std::ptr::null_mut();
        let mut n = 0usize;
        let st = metastrudel_echo(req.as_ptr(), req.len(), &mut out, &mut n);
        let freed = !out.is_null();
        metastrudel_buf_free(out);
        metastrudel_buf_free(std::ptr::null_mut());
        (st, freed)
    });
    assert_eq!(r, Ok((STATUS_OK, true)));
}
