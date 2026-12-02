//! The Lean runtime lifecycle, Uninitialised → Ready → Finalised, in one
//! process (the state is global, so the steps run in order in one test).

mod common;
use common::*;
use metastrudel_lean_sys::*;

// @tg: verifies:: [[openspec:query-codec#Lean runtime lifecycle#Call after finalize]] {level: integration}
// @tg: verifies:: [[openspec:query-codec#Lean runtime lifecycle#No re-initialisation]] {level: integration}
#[test]
fn lifecycle_cells_in_order() {
    unsafe {
        // Uninitialised: codec calls and finalize are status 3; abi_version and buf_free work.
        assert_eq!(metastrudel_abi_version(), ABI_VERSION);
        assert_eq!(call_raw(metastrudel_echo, &text("x")).0, STATUS_NOT_READY);
        assert_eq!(metastrudel_finalize(), STATUS_NOT_READY);
        metastrudel_buf_free(std::ptr::null_mut());

        // Uninitialised → Ready; init again does nothing.
        assert_eq!(metastrudel_init(), STATUS_OK);
        assert_eq!(metastrudel_init(), STATUS_OK);

        // Ready: echo writes payloads back, from this and from another thread.
        let req = [id(70100), text("owners")].concat();
        assert_eq!(call_raw(metastrudel_echo, &req), (STATUS_OK, req.clone()));
        let r2 = req.clone();
        let other = std::thread::spawn(move || call_raw(metastrudel_echo, &r2)).join().unwrap();
        assert_eq!(other, (STATUS_OK, req));

        // Ready: a decode error is data (status 1); a truncated request is status 2.
        let dec = [id(70100), id(1), no_elements()].concat();
        let (st, body) = call_raw(metastrudel_decode, &dec);
        assert_eq!(st, STATUS_CODEC_ERROR);
        assert_eq!(&body[..6], &[b'M', b'S', b'Q', b'W', 1, 6]); // one CodecError payload
        assert_eq!(call_raw(metastrudel_decode, &dec[..dec.len() - 1]).0, STATUS_MALFORMED);
        assert_eq!(call_raw(metastrudel_echo, &payload(200, &[])).0, STATUS_MALFORMED);
        // retract of a root that is not a program of the home is a codec error.
        assert_eq!(call_raw(metastrudel_retract, &dec).0, STATUS_CODEC_ERROR);
        // parse: a syntax error is a codec error; a request of the wrong shape is malformed.
        assert_eq!(call_raw(metastrudel_parse, &[id(70100), payload(4, &[0, 0, 0, 0]), text("p (")].concat()).0,
            STATUS_CODEC_ERROR);
        assert_eq!(call_raw(metastrudel_parse, &dec).0, STATUS_MALFORMED);
        // print: a request of the wrong shape is malformed.
        assert_eq!(call_raw(metastrudel_print, &dec).0, STATUS_MALFORMED);

        // Ready → Finalised; finalize again does nothing; everything else is status 3.
        assert_eq!(metastrudel_finalize(), STATUS_OK);
        assert_eq!(metastrudel_finalize(), STATUS_OK);
        assert_eq!(call_raw(metastrudel_decode, &dec).0, STATUS_NOT_READY);
        assert_eq!(metastrudel_init(), STATUS_NOT_READY);
        assert_eq!(call_raw(metastrudel_encode, &dec).0, STATUS_NOT_READY);
        assert_eq!(metastrudel_abi_version(), ABI_VERSION);
    }
}
