//! The redb fault layer (task 7.2, design D8): a [`FaultHook`] that counts
//! and fails storage calls, holds syncs, and keeps every write after the
//! last sync in memory, so that a simulated power loss can drop them, keep a
//! seeded subset, or tear the last one at a sector boundary (ADR 0085).
//! Built only with the `fault-injection` feature.
use crate::backend::{read_at, write_at, FaultHook};
use std::fs::File;
use std::io;
use std::sync::{Condvar, Mutex};

#[derive(Debug, Default)]
struct St {
    writes: u64,
    reads: u64,
    syncs: u64,
    fail_write: Option<(u64, bool)>,
    fail_read: Option<u64>,
    fail_sync: Option<u64>,
    held: u32,
    /// Writes since the last sync, in order.
    pending: Vec<(u64, Vec<u8>)>,
    /// After a simulated power loss: later writes and syncs reach nothing.
    crashed: bool,
    /// The file the pending writes belong to.
    file: Option<File>,
}

/// The fault plan of one redb fixture, shared by every backend it opens.
// @tg: implements:: [[openspec:persistence#Fault-injection testing]]
#[derive(Debug, Default)]
pub struct Faults {
    st: Mutex<St>,
    released: Condvar,
}

#[cfg(unix)]
fn same_file(a: &File, b: &File) -> bool {
    use std::os::unix::fs::MetadataExt;
    match (a.metadata(), b.metadata()) {
        (Ok(x), Ok(y)) => (x.dev(), x.ino()) == (y.dev(), y.ino()),
        _ => false,
    }
}

#[cfg(not(unix))]
fn same_file(_: &File, _: &File) -> bool {
    false
}

fn disk_full() -> io::Error {
    io::Error::new(io::ErrorKind::StorageFull, "injected: no space left on device")
}

fn injected() -> io::Error {
    io::Error::other("injected I/O error")
}

impl Faults {
    pub fn new() -> Faults {
        Faults::default()
    }
    /// Fail the n-th write from now (1-based); `disk_full` reports ENOSPC.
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
    /// Power loss: a seeded subset of the unsynced writes reaches the file.
    pub fn keep_unsynced_subset(&self, seed: u64) {
        let mut s = self.st.lock().unwrap();
        let mut x = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let pending = std::mem::take(&mut s.pending);
        if let Some(f) = &s.file {
            for (off, data) in &pending {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                if x >> 63 == 1 {
                    let _ = write_at(f, data, *off);
                }
            }
        }
        s.crashed = true;
    }
    /// Power loss: every unsynced write but the last reaches the file, and
    /// the last one only up to its last whole sector but one.
    pub fn tear_last_unsynced(&self, sector: usize) {
        let mut s = self.st.lock().unwrap();
        let mut pending = std::mem::take(&mut s.pending);
        if let (Some(f), Some((off, last))) = (&s.file, pending.pop()) {
            for (o, d) in &pending {
                let _ = write_at(f, d, *o);
            }
            let keep = (last.len().saturating_sub(1) / sector.max(1)) * sector.max(1);
            let _ = write_at(f, &last[..keep], off);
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
    /// A new open after a simulated power loss starts from what reached the
    /// file. Otherwise unsynced writes stay visible, as in the operating
    /// system's cache: kept for a reopen of the same file, written out to the
    /// old file when another one opens.
    fn opened(&self, file: &File, path: &std::path::Path) {
        let mut s = self.st.lock().unwrap();
        if s.crashed {
            s.pending.clear();
            s.crashed = false;
        } else if !s.file.as_ref().is_some_and(|f| same_file(f, file)) {
            if let Some(old) = &s.file {
                for (o, d) in &s.pending {
                    let _ = write_at(old, d, *o);
                }
            }
            s.pending.clear();
        }
        // a handle of its own: a clone would share, and keep, the store's lock
        s.file = std::fs::OpenOptions::new().read(true).write(true).open(path).ok();
    }
    fn write(&self, _file: &File, offset: u64, data: &[u8]) -> io::Result<()> {
        let mut s = self.st.lock().unwrap();
        s.writes += 1;
        if let Some((n, full)) = s.fail_write {
            if s.writes == n {
                return Err(if full { disk_full() } else { injected() });
            }
        }
        if !s.crashed {
            s.pending.push((offset, data.to_vec()));
        }
        Ok(())
    }
    fn read(&self, file: &File, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        let mut s = self.st.lock().unwrap();
        s.reads += 1;
        if s.fail_read == Some(s.reads) {
            return Err(injected());
        }
        let mut buf = vec![0u8; len];
        let flen = file.metadata()?.len();
        if offset < flen {
            let n = ((flen - offset) as usize).min(len);
            read_at(file, &mut buf[..n], offset)?;
        }
        let end = offset + len as u64;
        for (o, d) in &s.pending {
            let (wo, we) = (*o, *o + d.len() as u64);
            if we <= offset || wo >= end {
                continue;
            }
            let from = wo.max(offset);
            let to = we.min(end);
            buf[(from - offset) as usize..(to - offset) as usize].copy_from_slice(&d[(from - wo) as usize..(to - wo) as usize]);
        }
        Ok(buf)
    }
    fn sync(&self, file: &File) -> io::Result<()> {
        let mut s = self.st.lock().unwrap();
        while s.held > 0 {
            s = self.released.wait(s).unwrap();
        }
        s.syncs += 1;
        if s.fail_sync == Some(s.syncs) {
            return Err(injected());
        }
        if s.crashed {
            return Ok(());
        }
        for (o, d) in std::mem::take(&mut s.pending) {
            write_at(file, &d, o)?;
        }
        file.sync_all()
    }
    fn len(&self, file: &File) -> io::Result<u64> {
        let s = self.st.lock().unwrap();
        let pend = s.pending.iter().map(|(o, d)| o + d.len() as u64).max().unwrap_or(0);
        Ok(file.metadata()?.len().max(pend))
    }
    fn set_len(&self, file: &File, len: u64) -> io::Result<()> {
        let mut s = self.st.lock().unwrap();
        if s.crashed {
            return Ok(());
        }
        for (o, d) in s.pending.iter_mut() {
            if *o >= len {
                d.clear();
            } else if *o + d.len() as u64 > len {
                d.truncate((len - *o) as usize);
            }
        }
        s.pending.retain(|(_, d)| !d.is_empty());
        file.set_len(len)
    }
}
