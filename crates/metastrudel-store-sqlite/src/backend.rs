//! What the SQLite store keeps beside SQLite (design D7, D8): the database
//! lock, the network-file-system check and the hook of the fault layer.
use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};

/// The fault layer's hold on the storage calls (task 8.2): a registered SQLite
/// VFS that every connection to the database opens through. `None` in a
/// release build.
pub trait FaultHook: Send + Sync + std::fmt::Debug {
    /// The name of the registered VFS.
    fn vfs(&self) -> String;
    /// A new open of a database (not a reconnect of the store's connections).
    fn opened(&self) {}
}

/// The exclusive lock on a database (design D7), held until dropped. It is
/// released after the store's connections close, because the store drops its
/// connections before it.
///
/// On Linux it is a `flock` on the main database file itself: `flock` and
/// SQLite's POSIX record locks do not conflict there. On macOS (and the other
/// BSD-derived systems) they do: an exclusive `flock` on the main file makes
/// SQLite's own `fcntl` locks on it fail, in the same process and in others
/// (task 8.1). There the store locks a lock file beside the database, named
/// by the main file's device and inode, so every spelling of the path (a
/// symlink, `..`, a relative path) reaches the same lock.
// @tg: implements:: [[openspec:persistence#One process per database]]
#[derive(Debug)]
pub struct DbLock {
    _file: File,
}

/// The lock file of the database at `path` (not on Linux).
pub fn lock_file(path: &Path) -> io::Result<PathBuf> {
    let real = std::fs::canonicalize(path)?;
    let dir = real.parent().unwrap_or(Path::new("/")).to_path_buf();
    #[cfg(unix)]
    let name = {
        use std::os::unix::fs::MetadataExt;
        let m = std::fs::metadata(&real)?;
        format!(".metastrudel-{:x}-{:x}.lock", m.dev(), m.ino())
    };
    #[cfg(not(unix))]
    let name = format!(".metastrudel-{:016x}.lock", {
        let s = real.to_string_lossy().to_lowercase();
        s.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3))
    });
    Ok(dir.join(name))
}

/// Take the lock of the database at `path` without waiting: `None` when
/// another open holds it, in this process or another.
pub fn lock(path: &Path) -> io::Result<Option<DbLock>> {
    use fs4::fs_std::FileExt;
    #[cfg(target_os = "linux")]
    let file = std::fs::OpenOptions::new().read(true).write(true).open(path)?;
    #[cfg(not(target_os = "linux"))]
    let file = std::fs::OpenOptions::new().read(true).write(true).create(true).truncate(false).open(lock_file(path)?)?;
    Ok(file.try_lock_exclusive()?.then_some(DbLock { _file: file }))
}

/* ---------- Network file systems (design D7) ---------- */

/// The name of the network file system `dir` lives on, if it does.
#[cfg(target_os = "linux")]
pub fn network_fs(dir: &Path) -> Option<String> {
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
pub fn network_fs(dir: &Path) -> Option<String> {
    let st = nix::sys::statfs::statfs(dir).ok()?;
    let name = st.filesystem_type_name().to_string();
    ["nfs", "smbfs", "afpfs", "webdav", "cifs", "osxfuse", "macfuse", "fusefs.sshfs"]
        .iter()
        .any(|n| name == *n || name.starts_with(n))
        .then_some(name)
}

/// The name of the network file system `dir` lives on, if it does.
#[cfg(not(unix))]
pub fn network_fs(_dir: &Path) -> Option<String> {
    None
}
