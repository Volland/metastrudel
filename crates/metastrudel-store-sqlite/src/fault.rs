//! The SQLite fault layer (task 8.2, design D8): a VFS shim, registered under
//! a name of its own, that wraps the default VFS. It counts and fails the
//! reads, writes and syncs of the database files (the main file and its
//! write-ahead log; the `-shm` and temporary files pass through), holds
//! syncs, and keeps every write to a file after that file's last sync in
//! memory, so that a simulated power loss can drop them, keep a seeded
//! subset, or tear the last one at a sector boundary (ADR 0085). Reads see
//! the pending writes, as they would see the operating system's cache.
//! Built only with the `fault-injection` feature; the only unsafe code of
//! the crate.
#![allow(unsafe_code)]

use crate::backend::FaultHook;
use rusqlite::ffi;
use std::alloc::{alloc_zeroed, dealloc, Layout};
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::io;
use std::ptr;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};

#[derive(Debug, Default)]
struct St {
    writes: u64,
    reads: u64,
    syncs: u64,
    fail_write: Option<(u64, bool)>,
    fail_read: Option<u64>,
    fail_sync: Option<u64>,
    held: u32,
    /// The files the pending writes belong to.
    paths: Vec<String>,
    /// Writes since their file's last sync, in order: (file, offset, bytes).
    pending: Vec<(usize, u64, Vec<u8>)>,
    /// After a simulated power loss: later writes, syncs, truncations and
    /// deletions reach nothing.
    crashed: bool,
}

impl St {
    fn path_id(&mut self, path: &str) -> usize {
        match self.paths.iter().position(|p| p == path) {
            Some(i) => i,
            None => {
                self.paths.push(path.to_string());
                self.paths.len() - 1
            }
        }
    }
    /// The end of the last pending write to `file`.
    fn pending_end(&self, file: usize) -> u64 {
        self.pending.iter().filter(|w| w.0 == file).map(|w| w.1 + w.2.len() as u64).max().unwrap_or(0)
    }
    /// Write pending writes to the files through ordinary file handles.
    fn spill(&self, writes: &[(usize, u64, Vec<u8>)]) {
        for (f, off, data) in writes {
            if let Ok(file) = std::fs::OpenOptions::new().write(true).open(&self.paths[*f]) {
                let _ = write_at(&file, data, *off);
            }
        }
    }
}

#[cfg(unix)]
fn write_at(f: &std::fs::File, data: &[u8], off: u64) -> io::Result<()> {
    use std::os::unix::fs::FileExt;
    f.write_all_at(data, off)
}

#[cfg(windows)]
fn write_at(f: &std::fs::File, mut data: &[u8], mut off: u64) -> io::Result<()> {
    use std::os::windows::fs::FileExt;
    while !data.is_empty() {
        let n = f.seek_write(data, off)?;
        data = &data[n..];
        off += n as u64;
    }
    Ok(())
}

/// The fault plan of one SQLite fixture, shared by every connection it opens
/// through its VFS.
// @tg: implements:: [[openspec:persistence#Fault-injection testing]]
pub struct Faults {
    st: Mutex<St>,
    released: Condvar,
    vfs: OnceLock<Registered>,
}

impl std::fmt::Debug for Faults {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Faults").field("vfs", &self.vfs.get().map(|r| r.name.clone())).finish_non_exhaustive()
    }
}

impl Faults {
    /// A fault plan with its VFS registered.
    pub fn new() -> Arc<Faults> {
        let f = Arc::new(Faults { st: Mutex::new(St::default()), released: Condvar::new(), vfs: OnceLock::new() });
        // SAFETY: the VFS points at `f`'s allocation, which outlives it: the
        // registration is a field of `f` and unregisters on drop, and every
        // connection through it holds the store's `Arc` of `f`.
        let reg = unsafe { register(Arc::as_ptr(&f)) };
        let _ = f.vfs.set(reg);
        f
    }
    /// Fail the n-th write from now (1-based); `disk_full` reports `SQLITE_FULL`.
    pub fn fail_write(&self, n: u64, disk_full: bool) {
        let mut s = self.st.lock().unwrap();
        s.fail_write = Some((s.writes + n, disk_full));
    }
    pub fn fail_read(&self, n: u64) {
        let mut s = self.st.lock().unwrap();
        s.fail_read = Some(s.reads + n);
    }
    pub fn fail_sync(&self, n: u64) {
        let mut s = self.st.lock().unwrap();
        s.fail_sync = Some(s.syncs + n);
    }
    /// Hold every sync until the returned release runs.
    pub fn hold_sync(&self) {
        self.st.lock().unwrap().held += 1;
    }
    pub fn release_sync(&self) {
        let mut s = self.st.lock().unwrap();
        s.held = s.held.saturating_sub(1);
        self.released.notify_all();
    }
    /// Power loss: every unsynced write is lost.
    pub fn drop_unsynced(&self) {
        let mut s = self.st.lock().unwrap();
        s.pending.clear();
        s.crashed = true;
    }
    /// Power loss: a seeded subset of the unsynced writes reaches the files.
    pub fn keep_unsynced_subset(&self, seed: u64) {
        let mut s = self.st.lock().unwrap();
        let mut x = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let pending = std::mem::take(&mut s.pending);
        let kept: Vec<_> = pending
            .into_iter()
            .filter(|_| {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                x >> 63 == 1
            })
            .collect();
        s.spill(&kept);
        s.crashed = true;
    }
    /// Power loss: every unsynced write but the last reaches the files, and
    /// the last one only up to its last whole sector but one.
    pub fn tear_last_unsynced(&self, sector: usize) {
        let mut s = self.st.lock().unwrap();
        let mut pending = std::mem::take(&mut s.pending);
        if let Some((f, off, mut last)) = pending.pop() {
            let keep = (last.len().saturating_sub(1) / sector.max(1)) * sector.max(1);
            last.truncate(keep);
            pending.push((f, off, last));
            s.spill(&pending);
        }
        s.crashed = true;
    }
    /// Forget every planned fault and the counts.
    pub fn clear(&self) {
        let mut s = self.st.lock().unwrap();
        s.fail_write = None;
        s.fail_read = None;
        s.fail_sync = None;
        s.writes = 0;
        s.reads = 0;
        s.syncs = 0;
    }
    /// Writes seen since the last `clear`.
    pub fn writes(&self) -> u64 {
        self.st.lock().unwrap().writes
    }
}

impl FaultHook for Faults {
    fn vfs(&self) -> String {
        self.vfs.get().expect("the fault VFS is registered").name.to_string_lossy().into_owned()
    }
    /// A new open after a simulated power loss starts from what reached the
    /// files. Otherwise the unsynced writes reach the files, as the
    /// operating system writes its cache back, so that the open (and a test
    /// reading the files) sees them.
    fn opened(&self) {
        let mut s = self.st.lock().unwrap();
        if !s.crashed {
            let pending = std::mem::take(&mut s.pending);
            s.spill(&pending);
        }
        s.pending.clear();
        s.crashed = false;
    }
}

/* ---------- the VFS ---------- */

/// What the VFS's `pAppData` points at.
struct Ctx {
    faults: *const Faults,
    inner: *mut ffi::sqlite3_vfs,
}

struct Registered {
    vfs: *mut ffi::sqlite3_vfs,
    ctx: *mut Ctx,
    name: CString,
}

// SAFETY: the registration is only read after it is made, and dropped once.
unsafe impl Send for Registered {}
unsafe impl Sync for Registered {}

impl Drop for Registered {
    fn drop(&mut self) {
        // SAFETY: both were leaked by `register` and are freed once, after
        // SQLite forgets the VFS.
        unsafe {
            ffi::sqlite3_vfs_unregister(self.vfs);
            drop(Box::from_raw(self.vfs));
            drop(Box::from_raw(self.ctx));
        }
    }
}

/// Register a VFS wrapping the default one, with the fault plan at `faults`.
unsafe fn register(faults: *const Faults) -> Registered {
    static N: AtomicU64 = AtomicU64::new(0);
    ffi::sqlite3_initialize();
    let inner = ffi::sqlite3_vfs_find(ptr::null());
    assert!(!inner.is_null(), "SQLite has a default VFS");
    let name = CString::new(format!("metastrudel-fault-{}", N.fetch_add(1, Ordering::SeqCst))).unwrap();
    let ctx = Box::into_raw(Box::new(Ctx { faults, inner }));
    let vfs = Box::into_raw(Box::new(ffi::sqlite3_vfs {
        iVersion: (*inner).iVersion.min(3),
        szOsFile: std::mem::size_of::<FaultFile>() as c_int,
        mxPathname: (*inner).mxPathname,
        pNext: ptr::null_mut(),
        zName: name.as_ptr(),
        pAppData: ctx as *mut c_void,
        xOpen: Some(x_open),
        xDelete: Some(x_delete),
        xAccess: Some(x_access),
        xFullPathname: Some(x_full_pathname),
        xDlOpen: Some(x_dl_open),
        xDlError: Some(x_dl_error),
        xDlSym: Some(x_dl_sym),
        xDlClose: Some(x_dl_close),
        xRandomness: Some(x_randomness),
        xSleep: Some(x_sleep),
        xCurrentTime: Some(x_current_time),
        xGetLastError: Some(x_get_last_error),
        xCurrentTimeInt64: Some(x_current_time_int64),
        xSetSystemCall: Some(x_set_system_call),
        xGetSystemCall: Some(x_get_system_call),
        xNextSystemCall: Some(x_next_system_call),
    }));
    let rc = ffi::sqlite3_vfs_register(vfs, 0);
    assert_eq!(rc, ffi::SQLITE_OK, "the fault VFS registers");
    Registered { vfs, ctx, name }
}

unsafe fn ctx<'a>(vfs: *mut ffi::sqlite3_vfs) -> &'a Ctx {
    &*((*vfs).pAppData as *const Ctx)
}

/// An open file: the default VFS's file, and the fault plan when the file
/// is the main database or its log.
#[repr(C)]
struct FaultFile {
    base: ffi::sqlite3_file,
    ctx: *const Ctx,
    real: *mut ffi::sqlite3_file,
    real_size: usize,
    /// The file's name when faults apply to it.
    path: *mut String,
}

fn real_layout(size: usize) -> Layout {
    Layout::from_size_align(size.max(8), 16).unwrap()
}

static METHODS: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    // version 2: shared memory, but no memory-mapped reads, which would
    // bypass the pending writes
    iVersion: 2,
    xClose: Some(f_close),
    xRead: Some(f_read),
    xWrite: Some(f_write),
    xTruncate: Some(f_truncate),
    xSync: Some(f_sync),
    xFileSize: Some(f_file_size),
    xLock: Some(f_lock),
    xUnlock: Some(f_unlock),
    xCheckReservedLock: Some(f_check_reserved_lock),
    xFileControl: Some(f_file_control),
    xSectorSize: Some(f_sector_size),
    xDeviceCharacteristics: Some(f_device_characteristics),
    xShmMap: Some(f_shm_map),
    xShmLock: Some(f_shm_lock),
    xShmBarrier: Some(f_shm_barrier),
    xShmUnmap: Some(f_shm_unmap),
    xFetch: None,
    xUnfetch: None,
};

unsafe extern "C" fn x_open(vfs: *mut ffi::sqlite3_vfs, name: ffi::sqlite3_filename, file: *mut ffi::sqlite3_file, flags: c_int, out: *mut c_int) -> c_int {
    let c = ctx(vfs);
    (*file).pMethods = ptr::null();
    let size = (*c.inner).szOsFile as usize;
    let real = alloc_zeroed(real_layout(size)) as *mut ffi::sqlite3_file;
    if real.is_null() {
        return ffi::SQLITE_NOMEM;
    }
    let rc = ((*c.inner).xOpen.unwrap())(c.inner, name, real, flags, out);
    if rc != ffi::SQLITE_OK {
        if !(*real).pMethods.is_null() {
            ((*(*real).pMethods).xClose.unwrap())(real);
        }
        dealloc(real as *mut u8, real_layout(size));
        return rc;
    }
    let tracked = !name.is_null() && flags & (ffi::SQLITE_OPEN_MAIN_DB | ffi::SQLITE_OPEN_WAL) != 0;
    let path = if tracked { Box::into_raw(Box::new(CStr::from_ptr(name).to_string_lossy().into_owned())) } else { ptr::null_mut() };
    ptr::write(file as *mut FaultFile, FaultFile { base: ffi::sqlite3_file { pMethods: &METHODS }, ctx: c, real, real_size: size, path });
    ffi::SQLITE_OK
}

unsafe extern "C" fn x_delete(vfs: *mut ffi::sqlite3_vfs, name: *const c_char, sync_dir: c_int) -> c_int {
    let c = ctx(vfs);
    let faults = &*c.faults;
    let mut s = faults.st.lock().unwrap();
    if s.crashed {
        return ffi::SQLITE_OK;
    }
    if !name.is_null() {
        let p = CStr::from_ptr(name).to_string_lossy();
        if let Some(i) = s.paths.iter().position(|x| *x == p) {
            s.pending.retain(|w| w.0 != i);
        }
    }
    drop(s);
    ((*c.inner).xDelete.unwrap())(c.inner, name, sync_dir)
}

unsafe extern "C" fn x_access(vfs: *mut ffi::sqlite3_vfs, name: *const c_char, flags: c_int, out: *mut c_int) -> c_int {
    let c = ctx(vfs);
    ((*c.inner).xAccess.unwrap())(c.inner, name, flags, out)
}

unsafe extern "C" fn x_full_pathname(vfs: *mut ffi::sqlite3_vfs, name: *const c_char, n: c_int, out: *mut c_char) -> c_int {
    let c = ctx(vfs);
    ((*c.inner).xFullPathname.unwrap())(c.inner, name, n, out)
}

unsafe extern "C" fn x_dl_open(vfs: *mut ffi::sqlite3_vfs, name: *const c_char) -> *mut c_void {
    let c = ctx(vfs);
    ((*c.inner).xDlOpen.unwrap())(c.inner, name)
}

unsafe extern "C" fn x_dl_error(vfs: *mut ffi::sqlite3_vfs, n: c_int, out: *mut c_char) {
    let c = ctx(vfs);
    ((*c.inner).xDlError.unwrap())(c.inner, n, out)
}

unsafe extern "C" fn x_dl_sym(vfs: *mut ffi::sqlite3_vfs, h: *mut c_void, sym: *const c_char) -> Option<unsafe extern "C" fn(*mut ffi::sqlite3_vfs, *mut c_void, *const c_char)> {
    let c = ctx(vfs);
    ((*c.inner).xDlSym.unwrap())(c.inner, h, sym)
}

unsafe extern "C" fn x_dl_close(vfs: *mut ffi::sqlite3_vfs, h: *mut c_void) {
    let c = ctx(vfs);
    ((*c.inner).xDlClose.unwrap())(c.inner, h)
}

unsafe extern "C" fn x_randomness(vfs: *mut ffi::sqlite3_vfs, n: c_int, out: *mut c_char) -> c_int {
    let c = ctx(vfs);
    ((*c.inner).xRandomness.unwrap())(c.inner, n, out)
}

unsafe extern "C" fn x_sleep(vfs: *mut ffi::sqlite3_vfs, us: c_int) -> c_int {
    let c = ctx(vfs);
    ((*c.inner).xSleep.unwrap())(c.inner, us)
}

unsafe extern "C" fn x_current_time(vfs: *mut ffi::sqlite3_vfs, out: *mut f64) -> c_int {
    let c = ctx(vfs);
    ((*c.inner).xCurrentTime.unwrap())(c.inner, out)
}

unsafe extern "C" fn x_get_last_error(vfs: *mut ffi::sqlite3_vfs, n: c_int, out: *mut c_char) -> c_int {
    let c = ctx(vfs);
    match (*c.inner).xGetLastError {
        Some(f) => f(c.inner, n, out),
        None => 0,
    }
}

unsafe extern "C" fn x_current_time_int64(vfs: *mut ffi::sqlite3_vfs, out: *mut ffi::sqlite3_int64) -> c_int {
    let c = ctx(vfs);
    match (*c.inner).xCurrentTimeInt64 {
        Some(f) => f(c.inner, out),
        None => ffi::SQLITE_ERROR,
    }
}

unsafe extern "C" fn x_set_system_call(vfs: *mut ffi::sqlite3_vfs, name: *const c_char, f: ffi::sqlite3_syscall_ptr) -> c_int {
    let c = ctx(vfs);
    match (*c.inner).xSetSystemCall {
        Some(g) => g(c.inner, name, f),
        None => ffi::SQLITE_NOTFOUND,
    }
}

unsafe extern "C" fn x_get_system_call(vfs: *mut ffi::sqlite3_vfs, name: *const c_char) -> ffi::sqlite3_syscall_ptr {
    let c = ctx(vfs);
    match (*c.inner).xGetSystemCall {
        Some(g) => g(c.inner, name),
        None => None,
    }
}

unsafe extern "C" fn x_next_system_call(vfs: *mut ffi::sqlite3_vfs, name: *const c_char) -> *const c_char {
    let c = ctx(vfs);
    match (*c.inner).xNextSystemCall {
        Some(g) => g(c.inner, name),
        None => ptr::null(),
    }
}

/* ---------- files ---------- */

unsafe fn ff<'a>(p: *mut ffi::sqlite3_file) -> &'a FaultFile {
    &*(p as *const FaultFile)
}

unsafe fn real<'a>(f: &FaultFile) -> &'a ffi::sqlite3_io_methods {
    &*(*f.real).pMethods
}

/// The fault plan and file name, when faults apply to the file.
unsafe fn tracked<'a>(f: &FaultFile) -> Option<(&'a Faults, &'a str)> {
    if f.path.is_null() {
        None
    } else {
        Some((&*(*f.ctx).faults, (*f.path).as_str()))
    }
}

unsafe fn real_size(f: &FaultFile) -> Result<u64, c_int> {
    let mut n: ffi::sqlite3_int64 = 0;
    match (real(f).xFileSize.unwrap())(f.real, &mut n) {
        ffi::SQLITE_OK => Ok(n as u64),
        rc => Err(rc),
    }
}

unsafe extern "C" fn f_close(p: *mut ffi::sqlite3_file) -> c_int {
    let f = ff(p);
    let rc = (real(f).xClose.unwrap())(f.real);
    dealloc(f.real as *mut u8, real_layout(f.real_size));
    if !f.path.is_null() {
        drop(Box::from_raw(f.path));
    }
    rc
}

unsafe extern "C" fn f_read(p: *mut ffi::sqlite3_file, buf: *mut c_void, amt: c_int, off: ffi::sqlite3_int64) -> c_int {
    let f = ff(p);
    let Some((faults, path)) = tracked(f) else {
        return (real(f).xRead.unwrap())(f.real, buf, amt, off);
    };
    let mut s = faults.st.lock().unwrap();
    s.reads += 1;
    if s.fail_read == Some(s.reads) {
        return ffi::SQLITE_IOERR_READ;
    }
    let rc = (real(f).xRead.unwrap())(f.real, buf, amt, off);
    if rc != ffi::SQLITE_OK && rc != ffi::SQLITE_IOERR_SHORT_READ {
        return rc;
    }
    let id = s.path_id(path);
    let out = std::slice::from_raw_parts_mut(buf as *mut u8, amt as usize);
    let (lo, hi) = (off as u64, off as u64 + amt as u64);
    for (w, wo, d) in &s.pending {
        let we = wo + d.len() as u64;
        if *w != id || we <= lo || *wo >= hi {
            continue;
        }
        let from = (*wo).max(lo);
        let to = we.min(hi);
        out[(from - lo) as usize..(to - lo) as usize].copy_from_slice(&d[(from - wo) as usize..(to - wo) as usize]);
    }
    if rc == ffi::SQLITE_OK {
        return rc;
    }
    let size = match real_size(f) {
        Ok(n) => n.max(s.pending_end(id)),
        Err(rc) => return rc,
    };
    if hi <= size {
        ffi::SQLITE_OK
    } else {
        ffi::SQLITE_IOERR_SHORT_READ
    }
}

unsafe extern "C" fn f_write(p: *mut ffi::sqlite3_file, buf: *const c_void, amt: c_int, off: ffi::sqlite3_int64) -> c_int {
    let f = ff(p);
    let Some((faults, path)) = tracked(f) else {
        return (real(f).xWrite.unwrap())(f.real, buf, amt, off);
    };
    let mut s = faults.st.lock().unwrap();
    s.writes += 1;
    if let Some((n, full)) = s.fail_write {
        if s.writes == n {
            return if full { ffi::SQLITE_FULL } else { ffi::SQLITE_IOERR_WRITE };
        }
    }
    if !s.crashed {
        let id = s.path_id(path);
        let data = std::slice::from_raw_parts(buf as *const u8, amt as usize).to_vec();
        s.pending.push((id, off as u64, data));
    }
    ffi::SQLITE_OK
}

unsafe extern "C" fn f_truncate(p: *mut ffi::sqlite3_file, size: ffi::sqlite3_int64) -> c_int {
    let f = ff(p);
    let Some((faults, path)) = tracked(f) else {
        return (real(f).xTruncate.unwrap())(f.real, size);
    };
    let mut s = faults.st.lock().unwrap();
    if s.crashed {
        return ffi::SQLITE_OK;
    }
    let id = s.path_id(path);
    let len = size as u64;
    for (w, o, d) in s.pending.iter_mut() {
        if *w != id {
            continue;
        }
        if *o >= len {
            d.clear();
        } else if *o + d.len() as u64 > len {
            d.truncate((len - *o) as usize);
        }
    }
    s.pending.retain(|w| !w.2.is_empty());
    (real(f).xTruncate.unwrap())(f.real, size)
}

unsafe extern "C" fn f_sync(p: *mut ffi::sqlite3_file, flags: c_int) -> c_int {
    let f = ff(p);
    let Some((faults, path)) = tracked(f) else {
        return (real(f).xSync.unwrap())(f.real, flags);
    };
    let mut s = faults.st.lock().unwrap();
    while s.held > 0 {
        s = faults.released.wait(s).unwrap();
    }
    s.syncs += 1;
    if s.fail_sync == Some(s.syncs) {
        return ffi::SQLITE_IOERR_FSYNC;
    }
    if s.crashed {
        return ffi::SQLITE_OK;
    }
    let id = s.path_id(path);
    let (mine, rest): (Vec<_>, Vec<_>) = std::mem::take(&mut s.pending).into_iter().partition(|w| w.0 == id);
    s.pending = rest;
    for (_, off, data) in &mine {
        let rc = (real(f).xWrite.unwrap())(f.real, data.as_ptr() as *const c_void, data.len() as c_int, *off as ffi::sqlite3_int64);
        if rc != ffi::SQLITE_OK {
            return rc;
        }
    }
    (real(f).xSync.unwrap())(f.real, flags)
}

unsafe extern "C" fn f_file_size(p: *mut ffi::sqlite3_file, out: *mut ffi::sqlite3_int64) -> c_int {
    let f = ff(p);
    let Some((faults, path)) = tracked(f) else {
        return (real(f).xFileSize.unwrap())(f.real, out);
    };
    let mut s = faults.st.lock().unwrap();
    let id = s.path_id(path);
    match real_size(f) {
        Ok(n) => {
            *out = n.max(s.pending_end(id)) as ffi::sqlite3_int64;
            ffi::SQLITE_OK
        }
        Err(rc) => rc,
    }
}

unsafe extern "C" fn f_lock(p: *mut ffi::sqlite3_file, l: c_int) -> c_int {
    let f = ff(p);
    (real(f).xLock.unwrap())(f.real, l)
}

unsafe extern "C" fn f_unlock(p: *mut ffi::sqlite3_file, l: c_int) -> c_int {
    let f = ff(p);
    (real(f).xUnlock.unwrap())(f.real, l)
}

unsafe extern "C" fn f_check_reserved_lock(p: *mut ffi::sqlite3_file, out: *mut c_int) -> c_int {
    let f = ff(p);
    (real(f).xCheckReservedLock.unwrap())(f.real, out)
}

unsafe extern "C" fn f_file_control(p: *mut ffi::sqlite3_file, op: c_int, arg: *mut c_void) -> c_int {
    let f = ff(p);
    (real(f).xFileControl.unwrap())(f.real, op, arg)
}

unsafe extern "C" fn f_sector_size(p: *mut ffi::sqlite3_file) -> c_int {
    let f = ff(p);
    (real(f).xSectorSize.unwrap())(f.real)
}

unsafe extern "C" fn f_device_characteristics(p: *mut ffi::sqlite3_file) -> c_int {
    let f = ff(p);
    (real(f).xDeviceCharacteristics.unwrap())(f.real)
}

unsafe extern "C" fn f_shm_map(p: *mut ffi::sqlite3_file, pg: c_int, sz: c_int, extend: c_int, out: *mut *mut c_void) -> c_int {
    let f = ff(p);
    match real(f).xShmMap {
        Some(m) => m(f.real, pg, sz, extend, out),
        None => ffi::SQLITE_IOERR_SHMMAP,
    }
}

unsafe extern "C" fn f_shm_lock(p: *mut ffi::sqlite3_file, off: c_int, n: c_int, flags: c_int) -> c_int {
    let f = ff(p);
    match real(f).xShmLock {
        Some(m) => m(f.real, off, n, flags),
        None => ffi::SQLITE_IOERR_SHMLOCK,
    }
}

unsafe extern "C" fn f_shm_barrier(p: *mut ffi::sqlite3_file) {
    let f = ff(p);
    if let Some(m) = real(f).xShmBarrier {
        m(f.real)
    }
}

unsafe extern "C" fn f_shm_unmap(p: *mut ffi::sqlite3_file, delete: c_int) -> c_int {
    let f = ff(p);
    match real(f).xShmUnmap {
        Some(m) => m(f.real, delete),
        None => ffi::SQLITE_OK,
    }
}
