//! Storage backends handed to redb (design D7, D8): the locked database file,
//! and a read-only overlay used to check a header without writing to the file.
use std::collections::BTreeMap;
use std::fs::File;
use std::io;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

#[cfg(unix)]
use std::os::unix::fs::FileExt;
#[cfg(windows)]
use std::os::windows::fs::FileExt;

/// Counters the store reads to classify a failed storage call (design D4):
/// a fault before the call's first sync applied nothing.
#[derive(Default, Debug)]
pub struct IoStats {
    pub syncs: AtomicU64,
    pub writes: AtomicU64,
    /// A storage call failed: redb refuses every later call until reopened.
    pub failed: std::sync::atomic::AtomicBool,
}

impl IoStats {
    fn note<T>(&self, r: io::Result<T>) -> io::Result<T> {
        if r.is_err() {
            self.failed.store(true, Ordering::SeqCst);
        }
        r
    }
}

/// The fault layer's hold on the storage calls (task 7.2): it may fail a
/// call, buffer writes until a sync, or hold a sync. `None` in a release build.
pub trait FaultHook: Send + Sync + std::fmt::Debug {
    /// A new backend opened on `file`, found at `path` (a new open of the database).
    fn opened(&self, _file: &File, _path: &std::path::Path) {}
    fn write(&self, file: &File, offset: u64, data: &[u8]) -> io::Result<()> {
        write_at(file, data, offset)
    }
    fn read(&self, file: &File, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        let mut buf = vec![0; len];
        read_at(file, &mut buf, offset)?;
        Ok(buf)
    }
    fn sync(&self, file: &File) -> io::Result<()> {
        file.sync_all()
    }
    fn len(&self, file: &File) -> io::Result<u64> {
        Ok(file.metadata()?.len())
    }
    fn set_len(&self, file: &File, len: u64) -> io::Result<()> {
        file.set_len(len)
    }
}

/// The database file, locked by the store before redb reads it: redb gets the
/// file through this backend, so the file is locked once (design D7).
#[derive(Debug)]
pub struct LockedFile {
    file: File,
    pub stats: Arc<IoStats>,
    pub hook: Option<Arc<dyn FaultHook>>,
}

impl LockedFile {
    pub fn new(file: File, path: &std::path::Path, stats: Arc<IoStats>, hook: Option<Arc<dyn FaultHook>>) -> LockedFile {
        if let Some(h) = &hook {
            h.opened(&file, path);
        }
        LockedFile { file, stats, hook }
    }
}

#[cfg(unix)]
pub(crate) fn read_at(f: &File, buf: &mut [u8], off: u64) -> io::Result<()> {
    f.read_exact_at(buf, off)
}
#[cfg(unix)]
pub(crate) fn write_at(f: &File, data: &[u8], off: u64) -> io::Result<()> {
    f.write_all_at(data, off)
}
#[cfg(windows)]
pub(crate) fn read_at(f: &File, mut buf: &mut [u8], mut off: u64) -> io::Result<()> {
    while !buf.is_empty() {
        let n = f.seek_read(buf, off)?;
        if n == 0 {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        buf = &mut buf[n..];
        off += n as u64;
    }
    Ok(())
}
#[cfg(windows)]
pub(crate) fn write_at(f: &File, mut data: &[u8], mut off: u64) -> io::Result<()> {
    while !data.is_empty() {
        let n = f.seek_write(data, off)?;
        data = &data[n..];
        off += n as u64;
    }
    Ok(())
}

impl redb::StorageBackend for LockedFile {
    fn len(&self) -> io::Result<u64> {
        self.stats.note(match &self.hook {
            Some(h) => h.len(&self.file),
            None => self.file.metadata().map(|m| m.len()),
        })
    }
    fn read(&self, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        self.stats.note(match &self.hook {
            Some(h) => h.read(&self.file, offset, len),
            None => {
                let mut buf = vec![0; len];
                read_at(&self.file, &mut buf, offset).map(|()| buf)
            }
        })
    }
    fn set_len(&self, len: u64) -> io::Result<()> {
        self.stats.note(match &self.hook {
            Some(h) => h.set_len(&self.file, len),
            None => self.file.set_len(len),
        })
    }
    /// Always a full sync: `std` uses `F_FULLFSYNC` on Apple platforms. The
    /// sync is counted when it starts: a failed sync may have applied anything.
    fn sync_data(&self, _eventual: bool) -> io::Result<()> {
        self.stats.syncs.fetch_add(1, Ordering::SeqCst);
        self.stats.note(match &self.hook {
            Some(h) => h.sync(&self.file),
            None => self.file.sync_all(),
        })
    }
    fn write(&self, offset: u64, data: &[u8]) -> io::Result<()> {
        self.stats.note(match &self.hook {
            Some(h) => h.write(&self.file, offset, data),
            None => write_at(&self.file, data, offset),
        })?;
        self.stats.writes.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
}

const BLOCK: u64 = 4096;

/// A read-only view of a file whose writes stay in memory: opening redb on it
/// checks a header, and repairs if redb must, without changing the file
/// (`openspec:persistence#Refusal leaves the files unchanged`).
#[derive(Debug)]
pub struct Overlay {
    file: File,
    state: Mutex<OverlayState>,
}

#[derive(Debug)]
struct OverlayState {
    len: u64,
    blocks: BTreeMap<u64, Vec<u8>>,
}

impl Overlay {
    pub fn new(file: File) -> io::Result<Overlay> {
        let len = file.metadata()?.len();
        Ok(Overlay { file, state: Mutex::new(OverlayState { len, blocks: BTreeMap::new() }) })
    }

    fn block(&self, st: &mut OverlayState, b: u64) -> io::Result<()> {
        if st.blocks.contains_key(&b) {
            return Ok(());
        }
        let mut buf = vec![0u8; BLOCK as usize];
        let flen = self.file.metadata()?.len();
        let start = b * BLOCK;
        if start < flen {
            let n = (flen - start).min(BLOCK) as usize;
            read_at(&self.file, &mut buf[..n], start)?;
        }
        st.blocks.insert(b, buf);
        Ok(())
    }
}

impl redb::StorageBackend for Overlay {
    fn len(&self) -> io::Result<u64> {
        Ok(self.state.lock().unwrap().len)
    }
    fn read(&self, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        let mut st = self.state.lock().unwrap();
        if offset + len as u64 > st.len {
            return Err(io::ErrorKind::UnexpectedEof.into());
        }
        let mut out = Vec::with_capacity(len);
        let mut pos = offset;
        let end = offset + len as u64;
        while pos < end {
            let b = pos / BLOCK;
            let within = (pos % BLOCK) as usize;
            let take = ((BLOCK as usize - within) as u64).min(end - pos) as usize;
            if let Some(data) = st.blocks.get(&b) {
                out.extend_from_slice(&data[within..within + take]);
            } else {
                self.block(&mut st, b)?;
                out.extend_from_slice(&st.blocks[&b][within..within + take]);
            }
            pos += take as u64;
        }
        Ok(out)
    }
    fn set_len(&self, len: u64) -> io::Result<()> {
        let mut st = self.state.lock().unwrap();
        if len < st.len {
            let first_gone = len.div_ceil(BLOCK);
            st.blocks.retain(|&b, _| b < first_gone);
            if !len.is_multiple_of(BLOCK) {
                let b = len / BLOCK;
                self.block(&mut st, b)?;
                let cut = (len % BLOCK) as usize;
                st.blocks.get_mut(&b).unwrap()[cut..].fill(0);
            }
        }
        st.len = len;
        Ok(())
    }
    fn sync_data(&self, _: bool) -> io::Result<()> {
        Ok(())
    }
    fn write(&self, offset: u64, data: &[u8]) -> io::Result<()> {
        let mut st = self.state.lock().unwrap();
        let mut pos = offset;
        let mut rest = data;
        while !rest.is_empty() {
            let b = pos / BLOCK;
            let within = (pos % BLOCK) as usize;
            let take = (BLOCK as usize - within).min(rest.len());
            self.block(&mut st, b)?;
            st.blocks.get_mut(&b).unwrap()[within..within + take].copy_from_slice(&rest[..take]);
            rest = &rest[take..];
            pos += take as u64;
        }
        st.len = st.len.max(offset + data.len() as u64);
        Ok(())
    }
}

/// CRC32C of `data` (the primary records' checksum, design D5).
pub use metastrudel_core::codec::crc32c;

/* ---------- Network file systems (design D7) ---------- */

/// The name of the network file system `dir` lives on, if it does.
#[cfg(target_os = "linux")]
pub fn network_fs(dir: &std::path::Path) -> Option<String> {
    use nix::sys::statfs::{statfs, NFS_SUPER_MAGIC, SMB_SUPER_MAGIC};
    let st = statfs(dir).ok()?;
    let t = st.filesystem_type();
    let raw = t.0 as i64;
    let name = if t == NFS_SUPER_MAGIC {
        "nfs"
    } else if t == SMB_SUPER_MAGIC {
        "smb"
    } else if raw == 0xFF53_4D42 {
        "cifs"
    } else if raw == 0xFE53_4D42 {
        "smb2"
    } else if raw == 0x0102_1997 {
        "9p"
    } else {
        return None;
    };
    Some(name.to_string())
}

/// The name of the network file system `dir` lives on, if it does.
#[cfg(all(unix, not(target_os = "linux")))]
pub fn network_fs(dir: &std::path::Path) -> Option<String> {
    let st = nix::sys::statfs::statfs(dir).ok()?;
    let name = st.filesystem_type_name().to_string();
    ["nfs", "smbfs", "afpfs", "webdav", "cifs", "osxfuse", "macfuse", "fusefs.sshfs"]
        .iter()
        .any(|n| name == *n || name.starts_with(n))
        .then_some(name)
}

/// The name of the network file system `dir` lives on, if it does.
#[cfg(not(unix))]
pub fn network_fs(_dir: &std::path::Path) -> Option<String> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn crc32c_check_value() {
        assert_eq!(crc32c(b"123456789"), 0xE306_9283);
    }
}
