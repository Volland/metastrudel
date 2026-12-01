//! Canonicity of the storage codec: decode(b) = Ok(e) ⇒ encode(e) = b.
#![no_main]
use libfuzzer_sys::fuzz_target;
use metastrudel_core::codec::{decode, encode};

// @tg: verifies:: [[openspec:kernel#Canonical byte encoding#Non-canonical bytes rejected]] {level: unit}
fuzz_target!(|data: &[u8]| {
    if let Ok(e) = decode(data) {
        assert_eq!(encode(&e), data, "decoded bytes must be canonical");
    }
});
