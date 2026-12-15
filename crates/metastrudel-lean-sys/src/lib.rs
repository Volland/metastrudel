//! The raw C ABI of the Lean codec (`lean/ffi/metastrudel.c`, design D9 of the
//! query codec), linked statically with the Lean runtime.
//!
//! Every codec entry point takes a request (payloads in the wire format of
//! `Wire.lean`) and writes a malloc'd response that the caller frees with
//! [`metastrudel_buf_free`]. The status is one of the `STATUS_*` constants.
//! The lifecycle is Uninitialised → Ready → Finalised, with no
//! re-initialisation. Callers outside this crate go through [`pool`], which
//! checks the ABI version, initialises the runtime once and runs every call on a
//! Lean worker.

// @tg: implements:: [[openspec:query-codec#Codec exported over the C ABI]]

// @tg: implements:: [[openspec:query-codec#Lean worker pool]]
// @tg: implements:: [[openspec:query-codec#Lean runtime lifecycle]]
pub mod pool;
pub use pool::{pool, CallError, Config, Lane, Pool, StartError};

/// The ABI version this crate is written against.
pub const ABI_VERSION: u32 = 1;

pub const STATUS_OK: i32 = 0;
pub const STATUS_CODEC_ERROR: i32 = 1;
pub const STATUS_MALFORMED: i32 = 2;
pub const STATUS_NOT_READY: i32 = 3;
pub const STATUS_INTERNAL: i32 = 4;
pub const STATUS_FRONTEND_ERROR: i32 = 5;

/// A codec entry point: request bytes in, a malloc'd response out.
pub type EntryPoint =
    unsafe extern "C" fn(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;

extern "C" {
    /// The ABI version of the linked library. Safe in every state.
    pub fn metastrudel_abi_version() -> u32;
    /// Uninitialised → Ready (0); 0 in Ready; 3 when Finalised; 4 if a module initialiser fails.
    pub fn metastrudel_init() -> i32;
    /// Ready → Finalised (0); 0 when Finalised; 3 when Uninitialised.
    pub fn metastrudel_finalize() -> i32;
    /// Frees a response buffer. Safe in every state, and on null.
    pub fn metastrudel_buf_free(buf: *mut u8);
    /// `[id h, program q, locals ls]` → `[newElements]`.
    pub fn metastrudel_encode(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[id h, id root, elements g]` → `[program, locals]`.
    pub fn metastrudel_decode(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[id h, id pred, elements g]` → `[clauses]`.
    pub fn metastrudel_clauses(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[id h, elements g]` → `[ids xs, ids ps]`: each `q:Clause` of h whose head reads,
    /// with the predicate its head Calls, read before decoding.
    pub fn metastrudel_heads(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[id h, nameTable n, text t]` → `[program, locals, hints]`: parse and normalise.
    pub fn metastrudel_parse(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[id h, nameTable n, program q, locals ls, hints hs]` → `[text]`: present and print
    /// (an empty hint means none).
    pub fn metastrudel_print(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[id h, id root, elements g]` → `[ids]`: the retracts of a stored program, root first.
    pub fn metastrudel_retract(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// Any payloads, written back.
    pub fn metastrudel_echo(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [scopeKind, scope, pred, budget, tx], clauses [goal], elements view, text extra]` →
    /// `[ids [ok], id handle, text message]`: start a lean-elpi solve (task 6.3).
    pub fn metastrudel_solve_start(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [handle, n]]` → `[ids [status, used], clauses answer, text message]`: run one slice.
    pub fn metastrudel_solve_slice(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[text signature, text hostFamilies, text facts]` → `[ids [ok], id handle, text message]`: load an LF
    /// signature with its host judgments and their facts (task 6.3).
    pub fn metastrudel_solve_start_lf(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [handle, budget], text goal]` → `[ids [status, used], text proof, text leaves, text bindings, text message]`.
    pub fn metastrudel_solve_lf(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [handle]]` or `[ids [handle, 1]]` (an LF session) → `[]`: free a solve.
    pub fn metastrudel_solve_drop(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[elements g, ids [horizon], text certHex]` → `[ids [status], text message]`: check a Certificate;
    /// status 0 passed, 1 failed, 3 unverifiable, 2 malformed (add-certified-checking D8).
    pub fn metastrudel_cert_check(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[elements g, text rules, text goal, ids [pred, ctx, carrier, refined, judgedAt, steps, offlineN],
    /// text subjectHex]` → `[ids [status], text certHex or message]`: build a Certificate; status 0
    /// built, 1 no answer, 2 failed.
    pub fn metastrudel_cert_build(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [lang], text src]` → `[text names]` (NUL-separated); status 5 on `FrontendError`.
    pub fn metastrudel_frontend_names(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [lang], text src]` → `[text printed]`: the source parsed and printed back; status 5 on `FrontendError`.
    pub fn metastrudel_frontend_print(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [lang], id home, nameTable nt, ids valueClasses, text src]` →
    /// `[program, locals, id entry, ids layout, text columns]`; status 5 on `FrontendError`.
    pub fn metastrudel_frontend_compile(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [lang], nameTable nt, program, locals, id entry, ids layout, text columns]` →
    /// `[text rendered]`; status 5 on `FrontendError` (`not-expressible`).
    pub fn metastrudel_frontend_render(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
    /// `[ids [lang, n], clauses [answer]]` → `[clauses [row]]`.
    pub fn metastrudel_frontend_assemble(req: *const u8, len: usize, out: *mut *mut u8, out_len: *mut usize) -> i32;
}

/// Calls an entry point and copies the response out: the status and the response bytes.
///
/// # Safety
/// `f` must be one of the codec entry points of this crate.
pub unsafe fn call_raw(f: EntryPoint, req: &[u8]) -> (i32, Vec<u8>) {
    let mut out: *mut u8 = std::ptr::null_mut();
    let mut out_len: usize = 0;
    let status = f(req.as_ptr(), req.len(), &mut out, &mut out_len);
    let bytes = if out.is_null() {
        Vec::new()
    } else {
        let v = std::slice::from_raw_parts(out, out_len).to_vec();
        metastrudel_buf_free(out);
        v
    };
    (status, bytes)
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
