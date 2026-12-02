//! The raw C ABI of the Lean codec (`lean/ffi/metastrudel.c`, design D9 of the
//! query codec), linked statically with the Lean runtime.
//!
//! Task 1.2 links the library and exposes the ABI version. The worker pool,
//! the lifecycle and the codec entry points come with task 7.1.

// @tg: implements:: [[openspec:query-codec#Codec exported over the C ABI]] {confidence: partial}

/// The ABI version this crate is written against.
pub const ABI_VERSION: u32 = 1;

extern "C" {
    /// The ABI version of the linked library. Safe before `metastrudel_init`.
    pub fn metastrudel_abi_version() -> u32;
}

/// The ABI version of the linked Lean library.
pub fn abi_version() -> u32 {
    // SAFETY: the shim function takes no arguments and touches no Lean object.
    unsafe { metastrudel_abi_version() }
}

#[cfg(test)]
mod tests {
    #[test]
    fn linked_library_has_the_expected_abi_version() {
        assert_eq!(super::abi_version(), super::ABI_VERSION);
    }
}
