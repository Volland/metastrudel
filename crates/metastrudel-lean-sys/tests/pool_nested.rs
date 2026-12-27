//! A job that calls the pool again from its own worker (a host callback that needs the codec).
//! Each case runs on its own thread with a time limit, because the failure is a deadlock.

mod common;
use common::*;
use metastrudel_lean_sys::*;
use std::sync::mpsc::channel;
use std::time::Duration;

fn within<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    let (tx, rx) = channel();
    std::thread::spawn(move || tx.send(f()));
    rx.recv_timeout(Duration::from_secs(20)).expect("a nested call on a pool worker must not wait for itself")
}

// @tg: verifies:: [[openspec:reasoning#Lean runtime threading#A job calls the pool from its worker]] {level: integration}
#[test]
fn a_job_may_call_the_pool_from_its_own_worker() {
    let p = pool().unwrap();
    let req = [id(70100), text("nested")].concat();
    for outer in [Lane::Reserved, Lane::Offline] {
        for inner in [Lane::Reserved, Lane::Offline] {
            let r = req.clone();
            let got = within(move || p.run(outer, move || p.call(inner, metastrudel_echo, r)));
            assert_eq!(got, Ok(Ok(req.clone())), "{outer:?} calls {inner:?}");
            let until = within(move || p.run(outer, move || p.run_until(inner, &|| false, || 7)));
            assert_eq!(until, Ok(Ok(Some(7))), "{outer:?} waits on {inner:?}");
        }
    }
    let panicked = within(move || p.run(Lane::Reserved, move || p.run(Lane::Reserved, || -> u8 { panic!("inner") })));
    assert_eq!(panicked, Ok(Err(CallError::Internal)), "a nested panic stays an error");
}
