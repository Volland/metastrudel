//! A library with another ABI version: the pool refuses to start and never
//! calls `init`.

mod common;
use common::*;
use metastrudel_lean_sys::*;

fn stub_version() -> u32 {
    ABI_VERSION + 1
}

// @tg: verifies:: [[openspec:query-codec#Lean worker pool]] {level: integration}
#[test]
fn abi_version_mismatch_refuses_to_start() {
    let r = Pool::start(Config { workers: 2, abi_version: stub_version });
    assert_eq!(r.err(), Some(StartError::AbiMismatch { found: ABI_VERSION + 1 }));
    // init was not called: the runtime is still Uninitialised.
    assert_eq!(unsafe { call_raw(metastrudel_echo, &text("x")) }.0, STATUS_NOT_READY);
    assert_eq!(unsafe { metastrudel_finalize() }, STATUS_NOT_READY);
}

#[test]
fn one_worker_pool_serves_both_lanes() {
    let p = Pool::start(Config { workers: 1, abi_version }).unwrap();
    assert_eq!(p.offline_workers(), 0);
    let req = text("x");
    assert_eq!(p.call(Lane::Offline, metastrudel_echo, req.clone()), Ok(req.clone()));
    assert_eq!(p.call(Lane::Reserved, metastrudel_echo, req.clone()), Ok(req));
}
