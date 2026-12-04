//! Task 8.1: the store's exclusive lock and SQLite's own POSIX locks do not
//! interfere. While the store holds its lock, connections commit and read
//! the database and SQLite still serialises its writers; a second process is
//! refused. On macOS an `flock` on the main file itself does interfere with
//! SQLite's locks, which is why the store locks a `(dev, inode)`-named lock
//! file there (see `backend::DbLock`); the last test records that finding.
use metastrudel_core::identity::blake3;
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_core::*;
use metastrudel_store_conformance::child::commit_ops;
use metastrudel_store_conformance::suite::{atom, PERSON};
use metastrudel_store_conformance::ScriptedClock;
use metastrudel_store_sqlite::SqliteStore;
use rusqlite::Connection;
use std::path::Path;
use std::time::Duration;

const CHILD: &str = "METASTRUDEL_LOCK_CHILD";

/// In a child process: try to open the database and say what happened.
fn child_open(path: &Path) -> ! {
    match SqliteStore::open(path, ScriptedClock::new(0), blake3) {
        Ok((s, _)) => {
            println!("child: opened");
            s.close().unwrap();
        }
        Err(OpenError::Locked { .. }) => println!("child: locked"),
        Err(e) => println!("child: error {e}"),
    }
    std::process::exit(0)
}

/// Run this test again in a child process that opens `path`.
fn second_process(test: &str, path: &Path) -> String {
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .args([test, "--exact", "--nocapture", "--test-threads=1"])
        .env(CHILD, path)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    stdout.split("child: ").nth(1).map(|s| s.lines().next().unwrap_or("").trim().to_string()).unwrap_or_else(|| format!("no answer: {stdout}"))
}

/// A plain connection that fails at once when SQLite's lock is taken.
fn plain(path: &Path) -> Connection {
    let c = Connection::open(path).unwrap();
    c.busy_timeout(Duration::ZERO).unwrap();
    c
}

// @tg: verifies:: [[openspec:persistence#One process per database#Second process is refused]] {level: integration}
#[test]
fn store_lock_and_sqlite_locks_do_not_interfere() {
    if let Ok(path) = std::env::var(CHILD) {
        child_open(Path::new(&path));
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("metastrudel.sqlite");
    let clock = ScriptedClock::new(0);
    let (s, _) = SqliteStore::open(&path, clock.clone(), blake3).unwrap();

    // the store's writer connection commits and its reader connections read
    commit_ops(&s, &clock, &[atom(PERSON, p::ROOT, p::TYPE)], 10).unwrap();
    let v = s.view(AsOf::Now).unwrap();
    commit_ops(&s, &clock, &[atom(Id(70_001), p::ROOT, PERSON)], 20).unwrap();
    let w = s.view(AsOf::Now).unwrap();
    assert!(v.get(PERSON).unwrap().is_some() && v.get(Id(70_001)).unwrap().is_none(), "the older view keeps its snapshot");
    assert!(w.get(Id(70_001)).unwrap().is_some());

    // two more connections commit and read beside them, and SQLite's own
    // write lock still shuts out the second writer while the first holds it
    let (a, b) = (plain(&path), plain(&path));
    a.execute_batch("BEGIN IMMEDIATE; INSERT INTO meta (k, v) VALUES ('probe', 'a');").unwrap();
    let busy = b.execute_batch("BEGIN IMMEDIATE");
    assert!(matches!(&busy, Err(rusqlite::Error::SqliteFailure(f, _)) if f.code == rusqlite::ErrorCode::DatabaseBusy), "{busy:?}");
    a.execute_batch("COMMIT").unwrap();
    let probe: String = b.query_row("SELECT v FROM meta WHERE k = 'probe'", [], |r| r.get(0)).unwrap();
    assert_eq!(probe, "a");
    b.execute_batch("BEGIN IMMEDIATE; DELETE FROM meta WHERE k = 'probe'; COMMIT;").unwrap();
    drop((a, b, v, w));
    commit_ops(&s, &clock, &[atom(Id(70_002), p::ROOT, PERSON)], 30).unwrap();
    assert!(s.view(AsOf::Now).unwrap().get(Id(70_002)).unwrap().is_some());

    // a second process is refused while the store is open, and opens it after close
    let test = "store_lock_and_sqlite_locks_do_not_interfere";
    assert_eq!(second_process(test, &path), "locked");
    s.close().unwrap();
    assert_eq!(second_process(test, &path), "opened");
}

/// The finding of task 8.1 on macOS: an exclusive `flock` on the main
/// database file makes SQLite's own locks on it fail, in the same process.
#[cfg(target_os = "macos")]
#[test]
fn flock_on_the_main_file_blocks_sqlite_on_macos() {
    use fs4::fs_std::FileExt;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("plain.sqlite");
    {
        let c = Connection::open(&path).unwrap();
        c.query_row("PRAGMA journal_mode = WAL", [], |_| Ok(())).unwrap();
        c.execute_batch("CREATE TABLE t (x); INSERT INTO t VALUES (1);").unwrap();
    }
    let f = std::fs::OpenOptions::new().read(true).write(true).open(&path).unwrap();
    assert!(f.try_lock_exclusive().unwrap());
    let r = plain(&path).query_row("SELECT count(*) FROM t", [], |r| r.get::<_, i64>(0));
    assert!(r.is_err(), "SQLite reads beside an flock on its file: {r:?}");
    FileExt::unlock(&f).unwrap();
    assert_eq!(plain(&path).query_row("SELECT count(*) FROM t", [], |r| r.get::<_, i64>(0)).unwrap(), 1);
}
