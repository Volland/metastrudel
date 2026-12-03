//! The Lean worker pool and the statuses of the codec ABI, through
//! [`metastrudel_lean_sys::pool`]. The runtime stays Ready in this binary.

mod common;
use common::*;
use metastrudel_lean_sys::*;
use std::sync::mpsc::channel;
use std::sync::{Arc, Barrier};
use std::time::{Duration, Instant};

fn replay(rel: &str) -> Vec<(VectorCall, Result<Vec<u8>, CallError>)> {
    let p = pool().unwrap();
    vector_calls(rel)
        .into_iter()
        .map(|c| {
            let r = p.call(Lane::Reserved, entry(&c.call), c.request.clone());
            (c, r)
        })
        .collect()
}

// @tg: verifies:: [[openspec:query-codec#Lean worker pool#Concurrent callers]] {level: integration}
#[test]
fn eight_concurrent_encodes_each_get_their_own_result() {
    let mut seen = std::collections::HashSet::new();
    let calls: Vec<VectorCall> = encode_calls()
        .into_iter()
        .filter(|c| c.status == STATUS_OK && seen.insert(c.request.clone()))
        .take(8)
        .collect();
    assert_eq!(calls.len(), 8, "eight different programs");
    let p = pool().unwrap();
    let start = Arc::new(Barrier::new(8));
    let threads: Vec<_> = calls
        .into_iter()
        .map(|c| {
            let start = start.clone();
            std::thread::spawn(move || {
                start.wait();
                // Alternate the lanes so both kinds of worker run encodes at once.
                let mut out = Vec::new();
                for lane in [Lane::Reserved, Lane::Offline] {
                    out.push(p.call(lane, metastrudel_encode, c.request.clone()));
                }
                (c, out)
            })
        })
        .collect();
    for t in threads {
        let (c, out) = t.join().unwrap();
        for r in out {
            assert_eq!(r.as_ref(), Ok(&c.response), "{}", c.name);
        }
    }
}

// @tg: verifies:: [[openspec:query-codec#Lean worker pool#Codec call while solves fill the pool]] {level: integration}
#[test]
fn codec_call_runs_on_the_reserved_worker_while_offline_workers_are_busy() {
    let p = pool().unwrap();
    let busy = p.offline_workers();
    let (started_tx, started_rx) = channel::<()>();
    let (release_tx, release_rx) = channel::<()>();
    let release_rx = Arc::new(std::sync::Mutex::new(release_rx));
    // One long "solve" per offline worker, each holding its worker until released.
    let solves: Vec<_> = (0..busy)
        .map(|_| {
            let started = started_tx.clone();
            let release = release_rx.clone();
            std::thread::spawn(move || {
                p.run(Lane::Offline, move || {
                    started.send(()).unwrap();
                    release.lock().unwrap().recv().unwrap();
                })
            })
        })
        .collect();
    for _ in 0..busy {
        started_rx.recv_timeout(Duration::from_secs(30)).expect("every offline worker is busy");
    }
    let c = encode_calls().into_iter().find(|c| c.status == STATUS_OK).unwrap();
    let t = Instant::now();
    assert_eq!(p.call(Lane::Reserved, metastrudel_encode, c.request.clone()), Ok(c.response));
    assert!(t.elapsed() < Duration::from_secs(10));
    // The solves are still running: none has been released yet.
    assert!(solves.iter().all(|s| !s.is_finished()));
    for _ in 0..busy {
        release_tx.send(()).unwrap();
    }
    for s in solves {
        assert_eq!(s.join().unwrap(), Ok(()));
    }
}

// @tg: verifies:: [[openspec:query-codec#ABI payloads and statuses#Codec error is returned as data]] {level: integration}
#[test]
fn status_1_carries_the_codec_error() {
    for rel in ["abi-payloads-and-statuses/codec-error-is-returned-as-data.json",
                "codec-error-codes/value-in-a-subject-slot.json"] {
        for (c, r) in replay(rel) {
            assert_eq!(c.status, STATUS_CODEC_ERROR);
            assert_eq!(r, Err(CallError::Codec(c.response)), "{}", c.name);
        }
    }
}

// @tg: verifies:: [[openspec:query-codec#ABI payloads and statuses#Malformed request]] {level: integration}
#[test]
fn status_2_for_a_truncated_request_and_the_process_continues() {
    for (c, r) in replay("abi-payloads-and-statuses/malformed-request.json") {
        assert_eq!(c.status, STATUS_MALFORMED);
        assert_eq!(r, Err(CallError::Malformed));
    }
    let p = pool().unwrap();
    let req = [id(70100), text("still here")].concat();
    assert_eq!(p.call(Lane::Reserved, metastrudel_echo, req.clone()), Ok(req));
}

// @tg: verifies:: [[openspec:query-codec#ABI request limits#Deep nesting is refused]] {level: integration}
#[test]
fn status_2_for_deep_nesting() {
    for (c, r) in replay("abi-request-limits/deep-nesting-is-refused.json") {
        assert_eq!(c.status, STATUS_MALFORMED);
        assert_eq!(r, Err(CallError::Malformed));
    }
}

// @tg: verifies:: [[openspec:query-codec#ABI request limits#Unknown payload kind]] {level: integration}
#[test]
fn status_2_for_an_unknown_payload_kind() {
    for (c, r) in replay("abi-request-limits/unknown-payload-kind.json") {
        assert_eq!(c.status, STATUS_MALFORMED);
        assert_eq!(r, Err(CallError::Malformed));
    }
    let p = pool().unwrap();
    assert_eq!(p.call(Lane::Offline, metastrudel_echo, payload(200, &[])), Err(CallError::Malformed));
}

unsafe extern "C" fn internal_stub(_: *const u8, _: usize, out: *mut *mut u8, out_len: *mut usize) -> i32 {
    *out = std::ptr::null_mut();
    *out_len = 0;
    STATUS_INTERNAL
}

unsafe extern "C" fn unknown_status_stub(_: *const u8, _: usize, out: *mut *mut u8, out_len: *mut usize) -> i32 {
    *out = std::ptr::null_mut();
    *out_len = 0;
    9
}

// @tg: verifies:: [[openspec:query-codec#ABI payloads and statuses]] {level: integration}
#[test]
fn status_4_a_panic_and_an_unknown_status_are_internal() {
    let p = pool().unwrap();
    assert_eq!(p.call(Lane::Reserved, internal_stub, vec![]), Err(CallError::Internal));
    assert_eq!(p.call(Lane::Reserved, unknown_status_stub, vec![]), Err(CallError::Internal));
    // A panic in a job stays on the worker, and the worker keeps serving.
    assert_eq!(p.run(Lane::Reserved, || -> u8 { panic!("boom") }), Err(CallError::Internal));
    assert_eq!(p.run(Lane::Offline, || -> u8 { panic!("boom") }), Err(CallError::Internal));
    let req = text("after the panic");
    assert_eq!(p.call(Lane::Reserved, metastrudel_echo, req.clone()), Ok(req));
}
