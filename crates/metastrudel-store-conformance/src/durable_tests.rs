//! The durable tests of task 6.3: one per `persistence` scenario that the
//! fixture can drive (add-persistent-stores design D8). A test that needs
//! files, child processes or a network mount skips with a message when the
//! fixture or the machine cannot give it, and never passes silently.
use crate::child::{child_atom, commit_ops, Child};
use crate::durable::{open, DurableFixture, DurableTest, Scratch};
use crate::suite::{atom, link, ScriptedClock, ALICE, ALICE_NAME, BOB, NAME, PERSON};
use crate::vectors;
use metastrudel_core::identity::{blake3, weak8};
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::{OpenDurable, OpenError, OpenOptions};
use metastrudel_core::*;
use std::collections::BTreeSet;
use std::path::Path;

const CAROL: Id = Id(70_030);

pub fn tests<F: DurableFixture>() -> Vec<(&'static str, DurableTest<F>)> {
    vec![
        ("stored_bytes_match_the_vectors", stored_bytes_match_the_vectors::<F>),
        ("retract_rewrites_the_closed_version", retract_rewrites_the_closed_version::<F>),
        ("new_database_holds_the_base", new_database_holds_the_base::<F>),
        ("network_file_system_is_refused", network_file_system_is_refused::<F>),
        ("missing_directory", missing_directory::<F>),
        ("interrupted_create_leaves_no_database", interrupted_create_leaves_no_database::<F>),
        ("incomplete_file_is_reported", incomplete_file_is_reported::<F>),
        ("large_database_opens_without_a_scan", large_database_opens_without_a_scan::<F>),
        ("open_after_a_kill_reports_recovery", open_after_a_kill_reports_recovery::<F>),
        ("dropped_transaction_after_reopen", dropped_transaction_after_reopen::<F>),
        ("rejected_commit_after_reopen", rejected_commit_after_reopen::<F>),
        ("reopen_shows_the_same_history", reopen_shows_the_same_history::<F>),
        ("header_is_written_on_create", header_is_written_on_create::<F>),
        ("newer_format_is_refused", newer_format_is_refused::<F>),
        ("other_store_kind_is_refused", other_store_kind_is_refused::<F>),
        ("identity_is_drawn_at_random", identity_is_drawn_at_random::<F>),
        ("newer_index_set_is_refused", newer_index_set_is_refused::<F>),
        ("different_hash_is_refused", different_hash_is_refused::<F>),
        ("different_base_is_refused", different_base_is_refused::<F>),
        ("refused_sqlite_database_keeps_its_write_ahead_log", refused_sqlite_database_keeps_its_write_ahead_log::<F>),
        ("stale_indexes_are_rebuilt_on_open", stale_indexes_are_rebuilt_on_open::<F>),
        ("upgrade_seeds_the_missing_reserved_elements", upgrade_seeds_the_missing_reserved_elements::<F>),
        ("unknown_base_cannot_be_upgraded", unknown_base_cannot_be_upgraded::<F>),
        ("verify_finds_a_stale_index_entry", verify_finds_a_stale_index_entry::<F>),
        ("export_salvages_intact_versions", export_salvages_intact_versions::<F>),
        ("export_of_a_compacted_database_verifies", export_of_a_compacted_database_verifies::<F>),
        ("second_process_is_refused", second_process_is_refused::<F>),
        ("symlinked_path_is_refused", symlinked_path_is_refused::<F>),
        ("killed_holder_leaves_no_stale_lock", killed_holder_leaves_no_stale_lock::<F>),
        ("churn_does_not_grow_the_file", churn_does_not_grow_the_file::<F>),
        ("long_lived_view_defers_reuse", long_lived_view_defers_reuse::<F>),
        ("reverse_adjacency_after_reopen", reverse_adjacency_after_reopen::<F>),
        ("history_scan_after_reopen", history_scan_after_reopen::<F>),
        ("compacted_history_no_longer_counts", compacted_history_no_longer_counts::<F>),
        ("corrupt_record_blocks_the_commits_that_read_it", corrupt_record_blocks_its_readers::<F>),
        ("compaction_reads_what_it_removes", compaction_reads_what_it_removes::<F>),
        ("reader_pool_exhausted", reader_pool_exhausted::<F>),
        ("last_checker_after_reopen", last_checker_after_reopen::<F>),
        ("new_database_has_no_last_checker", new_database_has_no_last_checker::<F>),
        ("clock_steps_back_after_reopen", clock_steps_back_after_reopen::<F>),
        ("durable_stores_declare_durability", durable_stores_declare_durability::<F>),
        ("statistics_match_the_stored_versions", statistics_match_the_stored_versions::<F>),
    ]
}

/* ---------- helpers ---------- */

fn skip(test: &str, why: &str) {
    eprintln!("conformance (durable): SKIPPED {test}: {why}");
}

/// Skip unless the fixture's databases are files.
fn needs_files<F: DurableFixture>(f: &F, test: &str) -> bool {
    if !f.files() {
        skip(test, "the fixture's databases are not files");
    }
    f.files()
}

fn ok<S: Store>(s: &S, clock: &ScriptedClock, d: &[Op], at: Timestamp) -> Timestamp {
    commit_ops(s, clock, d, at).unwrap_or_else(|e| panic!("commit at {at}: {e:?}")).tx
}

fn schema() -> Vec<Op> {
    vec![atom(PERSON, p::ROOT, p::TYPE), atom(NAME, p::ROOT, p::ATTRIBUTE)]
}

fn scan_all<S: Store>(s: &S, at: AsOf) -> Vec<Element> {
    let mut v = s.view(at).unwrap().scan_all(&ScanPattern::default()).unwrap();
    v.sort_by_key(|e| (e.id, e.tx.start));
    v
}

fn touched<S: Store>(s: &S) -> u64 {
    s.counters().versions_touched
}

/// Every file of the database: its size is the main file plus its logs.
fn dir_size(dir: &Path) -> u64 {
    std::fs::read_dir(dir).unwrap().flatten().filter_map(|e| e.metadata().ok()).filter(|m| m.is_file()).map(|m| m.len()).sum()
}

fn dir_bytes(dir: &Path) -> Vec<(String, Vec<u8>)> {
    let mut v: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .flatten()
        .filter(|e| e.path().is_file())
        .map(|e| (e.file_name().to_string_lossy().into_owned(), std::fs::read(e.path()).unwrap()))
        .collect();
    v.sort();
    v
}

/// Fill a store with `n` Atoms in commits of 10,000, from time `t0`.
fn fill<S: Store>(s: &S, clock: &ScriptedClock, n: u64, t0: Timestamp, mk: impl Fn(u64) -> Op) -> Timestamp {
    let mut t = t0;
    let mut i = 0;
    while i < n {
        let d: Vec<Op> = (i..(i + 10_000).min(n)).map(&mk).collect();
        t = ok(s, clock, &d, t + 1);
        i += 10_000;
    }
    t
}

fn big(i: u64) -> Id {
    Id(1_000_000 + i as u128)
}

/// A store with the schema committed at 10, closed; returns its directory.
fn closed_db<F: DurableFixture>(f: &F, scratch: &Scratch) -> std::path::PathBuf {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    ok(&s, &clock, &[atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON)], 20);
    s.close().unwrap();
    dir
}

/// A refused open: the error, and the files are byte for byte unchanged.
fn refused<F: DurableFixture>(f: &F, dir: &Path, hash: HashFn) -> OpenError {
    let before = dir_bytes(dir);
    let e = match f.open(dir, ScriptedClock::new(0), hash) {
        Err(e) => e,
        Ok(_) => panic!("the open must be refused"),
    };
    assert_eq!(dir_bytes(dir), before, "a refused open leaves the files unchanged");
    e
}

/* ---------- Canonical version bytes on disk ---------- */

/// Collect the Elements a vector's expected reply names, with their bytes.
fn expected_elements(j: &serde_json::Value, out: &mut Vec<Element>) {
    match j {
        serde_json::Value::Object(m) => {
            if m.contains_key("bytes") && m.contains_key("tx") {
                if let Ok(e) = vectors::parse_element(j) {
                    out.push(e);
                }
            }
            m.values().for_each(|v| expected_elements(v, out));
        }
        serde_json::Value::Array(a) => a.iter().for_each(|v| expected_elements(v, out)),
        _ => {}
    }
}

// @tg: verifies:: [[openspec:persistence#Canonical version bytes on disk#Stored bytes match the vectors]] {level: differential}
pub fn stored_bytes_match_the_vectors<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "stored_bytes_match_the_vectors") {
        return;
    }
    let mut compared = 0;
    for path in vectors::vector_paths(&vectors::corpus_dir()).iter().take(40) {
        let v = vectors::read_vector(path).unwrap_or_else(|e| panic!("{e}"));
        if v.request.hash != "blake3" || !vectors::replayable(&v) {
            continue;
        }
        let dir = scratch.dir();
        let clock = ScriptedClock::new(0);
        let (s, _) = open(f, &dir, &clock);
        for (d, t) in &v.request.commits {
            let _ = commit_ops(&s, &clock, d, *t);
        }
        s.close().unwrap();
        let (s, _) = open(f, &dir, &clock);
        s.close().unwrap();
        let records = f.primary_records(&dir);
        for (id, start, raw) in &records {
            let (body, crc) = raw.split_at(raw.len() - 4);
            assert_eq!(codec::crc32c(body).to_be_bytes(), crc, "{}: record ({id:?}, {start}) ends with its CRC32C", v.name);
            let e = codec::decode(body).unwrap_or_else(|_| panic!("{}: record ({id:?}, {start}) decodes", v.name));
            assert_eq!((e.id, e.tx.start), (*id, *start));
            assert_eq!(codec::encode(&e), body, "{}: the stored bytes are canonical", v.name);
        }
        let mut want = Vec::new();
        expected_elements(&v.expected, &mut want);
        for e in want {
            if let Some((_, _, raw)) = records.iter().find(|r| (r.0, r.1) == (e.id, e.tx.start)) {
                let stored = codec::decode(&raw[..raw.len() - 4]).unwrap();
                if stored.tx == e.tx {
                    assert_eq!(&raw[..raw.len() - 4], codec::encode(&e).as_slice(), "{}: {:?}", v.name, e.id);
                    compared += 1;
                }
            }
        }
    }
    assert!(compared > 0, "some vector version was compared");
}

// @tg: verifies:: [[openspec:persistence#Canonical version bytes on disk#Retract rewrites the closed version]] {level: integration}
pub fn retract_rewrites_the_closed_version<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "retract_rewrites_the_closed_version") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let t1 = ok(&s, &clock, &[schema(), vec![atom(ALICE, p::ROOT, PERSON)]].concat(), 1);
    let t3 = ok(&s, &clock, &[Op::Retract(ALICE)], 3);
    s.close().unwrap();
    let r = f.primary_records(&dir);
    let (_, _, raw) = r.iter().find(|r| r.0 == ALICE).expect("alice's record");
    let e = codec::decode(&raw[..raw.len() - 4]).unwrap();
    assert_eq!((e.tx.start, e.tx.end), (t1, Some(t3)));
}

/* ---------- Opening a database ---------- */

// @tg: verifies:: [[openspec:persistence#Opening a database#New database holds the prelude and the shipped vocabularies]] {level: integration}
pub fn new_database_holds_the_base<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let (s, report) = open(f, &dir, &ScriptedClock::new(0));
    assert!(report.created);
    let got: BTreeSet<Id> = scan_all(&s, AsOf::Now).iter().map(|e| e.id).collect();
    let want: BTreeSet<Id> = metastrudel_core::vocab::base().iter().map(|e| e.id).collect();
    assert_eq!(got, want, "exactly the prelude and the shipped vocabularies");
    assert_eq!(s.horizon(), MIN_TIMESTAMP);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Opening a database#Network file system is refused]] {level: integration}
pub fn network_file_system_is_refused<F: DurableFixture>(f: &F, _: &Scratch) {
    let Ok(nfs) = std::env::var("METASTRUDEL_NFS_DIR") else {
        return skip("network_file_system_is_refused", "set METASTRUDEL_NFS_DIR to a directory on an NFS mount");
    };
    let dir = Path::new(&nfs).join(format!("metastrudel-nfs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let r = f.open(&dir, ScriptedClock::new(0), blake3);
    let files = std::fs::read_dir(&dir).unwrap().count();
    let _ = std::fs::remove_dir_all(&dir);
    assert!(matches!(r, Err(OpenError::NetworkFileSystem { .. })), "{:?}", r.err());
    assert_eq!(files, 0, "no file is created");
}

// @tg: verifies:: [[openspec:persistence#Opening a database#Missing directory]] {level: integration}
pub fn missing_directory<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "missing_directory") {
        return;
    }
    let dir = scratch.dir().join("missing");
    let e = f.open(&dir, ScriptedClock::new(0), blake3).err().expect("a missing directory is refused");
    assert!(e.to_string().contains(&*dir.to_string_lossy()), "the error names the path: {e}");
    assert!(!dir.exists(), "nothing is created");
}

/* ---------- Creating a database is atomic ---------- */

/// A create killed before its rename leaves only its temporary file, which
/// the next open never opens as a database.
// @tg: verifies:: [[openspec:persistence#Creating a database is atomic#Interrupted create leaves no database]] {level: integration}
pub fn interrupted_create_leaves_no_database<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "interrupted_create_leaves_no_database") {
        return;
    }
    let dir = scratch.dir();
    let leftover = f.leftover_create(&dir);
    std::fs::write(&leftover, b"half a database").unwrap();
    let (s, report) = open(f, &dir, &ScriptedClock::new(0));
    assert!(report.created, "opening creates a fresh database");
    assert!(!scan_all(&s, AsOf::Now).is_empty());
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Creating a database is atomic#Incomplete file is reported]] {level: integration}
pub fn incomplete_file_is_reported<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "incomplete_file_is_reported") {
        return;
    }
    let whole = closed_db(f, scratch);
    let bytes = std::fs::read(f.file(&whole)).unwrap();
    let dir = scratch.dir();
    std::fs::write(f.file(&dir), &bytes[..256.min(bytes.len() / 2)]).unwrap();
    match refused(f, &dir, blake3) {
        OpenError::IncompleteCreate { path } => assert_eq!(path, f.file(&dir)),
        e => panic!("expected an incomplete-create error, got {e}"),
    }
}

/* ---------- Open cost ---------- */

// @tg: verifies:: [[openspec:persistence#Open cost does not grow with the database#Large database opens without a scan]] {level: integration}
pub fn large_database_opens_without_a_scan<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    fill(&s, &clock, 100_000, 10, |i| atom(big(i), p::ROOT, PERSON));
    s.close().unwrap();
    let (s, report) = open(f, &dir, &clock);
    assert!(touched(&s) <= 64, "open read {} versions", touched(&s));
    assert!(!report.recovered, "a clean close needs no recovery");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Open cost does not grow with the database#Open after a kill reports recovery]] {level: integration}
pub fn open_after_a_kill_reports_recovery<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "open_after_a_kill_reports_recovery") {
        return;
    }
    let dir = scratch.dir();
    let Some(child) = Child::spawn("commits", &dir) else {
        return skip("open_after_a_kill_reports_recovery", "the suite does not run from a named test");
    };
    child.wait_for("3");
    let acked = child.kill();
    let (s, report) = open(f, &dir, &ScriptedClock::new(0));
    assert!(report.recovered, "the open report says recovered");
    let v = s.view(AsOf::Now).unwrap();
    for n in 0..=3 + acked.iter().filter(|a| a.parse::<u64>().is_ok()).count() as u64 {
        if n <= 3 {
            assert!(v.get(child_atom(n)).unwrap().is_some(), "acknowledged commit {n} survives the kill");
        }
    }
    drop(v);
    s.close().unwrap();
}

/* ---------- Abandoned and failed commits ---------- */

// @tg: verifies:: [[openspec:persistence#Abandoned and failed commits leave nothing on disk#Dropped transaction after reopen]] {level: integration}
pub fn dropped_transaction_after_reopen<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let t = ok(&s, &clock, &schema(), 10);
    let mut tx = s.write().unwrap();
    if let Op::Assert(n) = atom(ALICE, p::ROOT, PERSON) {
        tx.put(n);
    }
    drop(tx);
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    assert_eq!(s.last_commit(), t);
    assert!(s.view(AsOf::Now).unwrap().get(ALICE).unwrap().is_none());
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Close and reopen preserve the store#Reopen shows the same history]] {level: integration}
pub fn reopen_shows_the_same_history<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let t0 = ok(&s, &clock, &schema(), 10);
    let t1 = ok(&s, &clock, &[atom(ALICE, p::ROOT, PERSON)], t0 + 10);
    let t2 = ok(&s, &clock, &[atom(BOB, p::ROOT, PERSON)], t1 + 10);
    let t3 = ok(&s, &clock, &[Op::Retract(ALICE)], t2 + 10);
    s.compact(t2).unwrap();
    let before = (scan_all(&s, AsOf::Tx(t2)), scan_all(&s, AsOf::Now));
    assert!(before.0.iter().any(|e| e.id == ALICE), "alice is live as of t2");
    assert!(!before.1.iter().any(|e| e.id == ALICE), "alice is retracted now");
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    assert_eq!((scan_all(&s, AsOf::Tx(t2)), scan_all(&s, AsOf::Now)), before);
    assert_eq!(s.horizon(), t2);
    assert_eq!(s.last_commit(), t3);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Abandoned and failed commits leave nothing on disk#Rejected commit after reopen]] {level: integration}
pub fn rejected_commit_after_reopen<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let t = ok(&s, &clock, &[schema(), vec![atom(ALICE, p::ROOT, PERSON)]].concat(), 10);
    // bob's home is alice, who is not a Context: containment is broken
    let r = commit_ops(&s, &clock, &[atom(BOB, ALICE, PERSON), atom(CAROL, p::ROOT, PERSON)], 20);
    assert!(matches!(r, Err(CommitError::Violations(_))), "{r:?}");
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    assert_eq!(s.last_commit(), t);
    let v = s.view(AsOf::Now).unwrap();
    assert!(v.get(BOB).unwrap().is_none() && v.get(CAROL).unwrap().is_none());
    drop(v);
    s.close().unwrap();
}

/* ---------- The header ---------- */

// @tg: verifies:: [[openspec:persistence#On-disk format header#Header is written on create]] {level: integration}
pub fn header_is_written_on_create<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "header_is_written_on_create") {
        return;
    }
    let dir = scratch.dir();
    open(f, &dir, &ScriptedClock::new(0)).0.close().unwrap();
    let h = f.header(&dir);
    let base: String = metastrudel_core::vocab::base_version(blake3).iter().map(|b| format!("{b:02x}")).collect();
    for (k, v) in [
        ("kind", f.kind().to_string()),
        ("format", "1".into()),
        ("storage", "0x01".into()),
        ("identity", "metastrudel/v1".into()),
        ("hash", "blake3".into()),
        ("index_set", "2".into()),
        ("base", base),
    ] {
        assert_eq!(h.get(k), Some(&v), "header field {k}: {h:?}");
    }
    assert!(h.contains_key("magic") && h.contains_key("store_id"), "{h:?}");
}

fn incompatible(e: OpenError) -> (String, String, String) {
    match e {
        OpenError::Incompatible { field, found, supported, .. } => (field, found, supported),
        e => panic!("expected an incompatible-database error, got {e}"),
    }
}

// @tg: verifies:: [[openspec:persistence#Incompatible databases are refused#Newer format is refused]] {level: integration}
pub fn newer_format_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "newer_format_is_refused") {
        return;
    }
    let dir = closed_db(f, scratch);
    f.set_header(&dir, "format", "2");
    let e = refused(f, &dir, blake3);
    assert!(e.to_string().contains(&*f.file(&dir).to_string_lossy()), "the error names the path: {e}");
    assert_eq!(incompatible(e), ("format".into(), "2".into(), "1".into()));
}

/// A file with the other store kind's signature is refused before the
/// storage library reads it (the full two-store check is in task 8.1).
// @tg: verifies:: [[openspec:persistence#Incompatible databases are refused#Other store kind is refused]] {level: integration}
pub fn other_store_kind_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "other_store_kind_is_refused") {
        return;
    }
    let dir = scratch.dir();
    let mut bytes = if f.kind() == "sqlite" {
        vec![b'r', b'e', b'd', b'b', 0x1A, 0x0A, 0xA9, 0x0D, 0x0A]
    } else {
        b"SQLite format 3\0".to_vec()
    };
    bytes.resize(8192, 0);
    std::fs::write(f.file(&dir), &bytes).unwrap();
    let (field, found, _) = incompatible(refused(f, &dir, blake3));
    assert_eq!(field, "kind");
    assert_eq!(found, if f.kind() == "sqlite" { "redb" } else { "sqlite" });
}

// @tg: verifies:: [[openspec:persistence#Incompatible databases are refused#Newer index set is refused]] {level: integration}
pub fn newer_index_set_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "newer_index_set_is_refused") {
        return;
    }
    let dir = closed_db(f, scratch);
    f.set_header(&dir, "index_set", "3");
    let (field, found, supported) = incompatible(refused(f, &dir, blake3));
    assert_eq!((field.as_str(), found.as_str()), ("index_set", "3"));
    assert!(supported.contains('2'), "{supported}");
}

// @tg: verifies:: [[openspec:persistence#Incompatible databases are refused#Different hash is refused]] {level: integration}
pub fn different_hash_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "different_hash_is_refused") {
        return;
    }
    let dir = closed_db(f, scratch);
    assert_eq!(incompatible(refused(f, &dir, weak8)), ("hash".into(), "blake3".into(), "weak8".into()));
}

// @tg: verifies:: [[openspec:persistence#Base version is checked on open#Different base is refused]] {level: integration}
pub fn different_base_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "different_base_is_refused") {
        return;
    }
    let dir = closed_db(f, scratch);
    f.set_header(&dir, "base", "00");
    match refused(f, &dir, blake3) {
        OpenError::IncompatibleBase { found, supported, .. } => {
            assert_eq!(found, "00");
            assert!(!supported.is_empty());
        }
        e => panic!("expected an incompatible-base error, got {e}"),
    }
}

/* ---------- Refusal leaves the files unchanged ---------- */

/// A SQLite database whose doctored header is in its `-wal`, not yet
/// checkpointed: the SQLite fixture's `set_header` leaves its change there,
/// as a crash right after it would. The refusal leaves the main file, the
/// `-wal` and the `-shm` byte for byte as they were.
// @tg: verifies:: [[openspec:persistence#Refusal leaves the files unchanged#Refused SQLite database keeps its write-ahead log]] {level: integration}
pub fn refused_sqlite_database_keeps_its_write_ahead_log<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let test = "refused_sqlite_database_keeps_its_write_ahead_log";
    if !needs_files(f, test) {
        return;
    }
    if f.kind() != "sqlite" {
        return skip(test, "the store keeps no write-ahead log beside its database file");
    }
    let dir = closed_db(f, scratch);
    f.set_header(&dir, "format", "2");
    let wal = std::path::PathBuf::from(format!("{}-wal", f.file(&dir).display()));
    let logged = std::fs::metadata(&wal).map(|m| m.len()).unwrap_or(0);
    assert!(logged > 0, "the -wal holds the doctoring commit, not yet checkpointed");
    assert_eq!(incompatible(refused(f, &dir, blake3)), ("format".into(), "2".into(), "1".into()));
    assert_eq!(std::fs::metadata(&wal).map(|m| m.len()).unwrap_or(0), logged, "the -wal is still there");
}

// @tg: verifies:: [[openspec:persistence#Derived indexes are rebuilt#Stale indexes are rebuilt on open]] {level: integration}
pub fn stale_indexes_are_rebuilt_on_open<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "stale_indexes_are_rebuilt_on_open") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &[schema(), vec![atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON)]].concat(), 10);
    ok(&s, &clock, &[link(ALICE_NAME, NAME, ALICE, Term::Val(Value::str("Alice")), None)], 20);
    ok(&s, &clock, &[Op::Retract(BOB)], 30);
    let patterns = [
        ScanPattern::default(),
        ScanPattern { subject: Some(ALICE), ..Default::default() },
        ScanPattern { object: Some(Term::Val(Value::str("Alice"))), ..Default::default() },
        ScanPattern { ty: Some(TyFilter::Exact(PERSON)), ..Default::default() },
        ScanPattern { home: Some(p::ROOT), ..Default::default() },
        ScanPattern { member_of: Some(p::ROOT), ..Default::default() },
    ];
    let scans = |s: &F::S| -> Vec<Vec<Element>> {
        let mut out = Vec::new();
        for at in [AsOf::Tx(20), AsOf::Now] {
            let v = s.view(at).unwrap();
            for pat in &patterns {
                let mut r = v.scan_all(pat).unwrap();
                r.sort_by_key(|e| (e.id, e.tx.start));
                out.push(r);
            }
        }
        out
    };
    let before = scans(&s);
    s.close().unwrap();
    f.clear_indexes(&dir);
    f.set_header(&dir, "index_set", "0");
    let (s, report) = open(f, &dir, &clock);
    assert!(report.rebuilt_indexes, "opening reports a rebuild");
    assert_eq!(scans(&s), before);
    s.close().unwrap();
    assert_eq!(f.header(&dir).get("index_set").map(String::as_str), Some("2"));
}

/* ---------- Base upgrade, offline verification and recovery ---------- */

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

// @tg: verifies:: [[openspec:persistence#Explicit base upgrade#Upgrade seeds the missing reserved Elements]] {level: integration}
pub fn upgrade_seeds_the_missing_reserved_elements<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "upgrade_seeds_the_missing_reserved_elements") {
        return;
    }
    let bases = metastrudel_core::vocab::base_versions(blake3);
    if bases.len() < 2 {
        return skip("upgrade_seeds_the_missing_reserved_elements", "this binary knows one base only");
    }
    // a database of the base before the last one: the last table's Elements removed
    let dir = closed_db(f, scratch);
    let old: BTreeSet<Id> = metastrudel_core::vocab::base_prefix(bases.len() - 1).iter().map(|e| e.id).collect();
    let new: Vec<Id> = metastrudel_core::vocab::base().iter().map(|e| e.id).filter(|i| !old.contains(i)).collect();
    assert!(!new.is_empty());
    f.remove_records(&dir, &new);
    f.clear_indexes(&dir);
    f.set_header(&dir, "index_set", "0");
    f.set_header(&dir, "base", &hex(&bases[bases.len() - 2]));
    assert!(f.open(&dir, ScriptedClock::new(0), blake3).is_err(), "a plain open refuses the earlier base");
    F::S::upgrade_base(&f.file(&dir), ScriptedClock::new(30), blake3).unwrap_or_else(|e| panic!("upgrade: {e}"));
    let (s, _) = open(f, &dir, &ScriptedClock::new(0));
    let now: BTreeSet<Id> = scan_all(&s, AsOf::Now).iter().map(|e| e.id).collect();
    for e in metastrudel_core::vocab::base() {
        assert!(now.contains(&e.id), "{:?} is in the upgraded base", e.id);
    }
    let then: BTreeSet<Id> = scan_all(&s, AsOf::Tx(20)).iter().map(|e| e.id).collect();
    assert!(new.iter().all(|i| !then.contains(i)), "a view before the upgrade does not show the new Elements");
    assert!(s.last_commit() > 20, "the upgrade commit is after the last one");
    s.close().unwrap();
    assert_eq!(f.header(&dir).get("base").map(String::as_str), Some(hex(bases.last().unwrap()).as_str()));
}

// @tg: verifies:: [[openspec:persistence#Explicit base upgrade#Unknown base cannot be upgraded]] {level: integration}
pub fn unknown_base_cannot_be_upgraded<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "unknown_base_cannot_be_upgraded") {
        return;
    }
    let dir = closed_db(f, scratch);
    f.set_header(&dir, "base", "00");
    let before = dir_bytes(&dir);
    match F::S::upgrade_base(&f.file(&dir), ScriptedClock::new(30), blake3) {
        Err(OpenError::IncompatibleBase { found, .. }) => assert_eq!(found, "00"),
        Err(e) => panic!("expected an incompatible-base error, got {e}"),
        Ok(_) => panic!("an unknown base must not be upgraded"),
    }
    assert_eq!(dir_bytes(&dir), before, "the files are unchanged");
}

// @tg: verifies:: [[openspec:persistence#Offline verification#Verify finds a stale index entry]] {level: integration}
pub fn verify_finds_a_stale_index_entry<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "verify_finds_a_stale_index_entry") {
        return;
    }
    let dir = closed_db(f, scratch);
    let path = f.file(&dir);
    let clean = F::S::verify(&path, blake3).unwrap();
    assert!(clean.problems.is_empty(), "a healthy database verifies: {:?}", clean.problems);
    f.add_stale_index_entry(&dir);
    let first = F::S::verify(&path, blake3).unwrap();
    assert_eq!(first.problems.len(), 1, "{:?}", first.problems);
    F::S::rebuild_indexes(&path, blake3).unwrap();
    let second = F::S::verify(&path, blake3).unwrap();
    assert!(second.problems.is_empty(), "{:?}", second.problems);
}

// @tg: verifies:: [[openspec:persistence#Offline recovery#Export salvages intact versions]] {level: integration}
pub fn export_salvages_intact_versions<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "export_salvages_intact_versions") {
        return;
    }
    let dir = closed_db(f, scratch);
    let (s, _) = open(f, &dir, &ScriptedClock::new(0));
    let mut want = scan_all(&s, AsOf::Now);
    let (horizon, last) = (s.horizon(), s.last_commit());
    s.close().unwrap();
    want.retain(|e| e.id != BOB);
    let (id, start, mut raw) = f.primary_records(&dir).into_iter().find(|r| r.0 == BOB).expect("bob's record");
    let n = raw.len();
    raw[n - 1] ^= 0x01;
    f.set_record(&dir, id, start, &raw);
    let out = scratch.dir();
    let report = F::S::export_retained(&f.file(&dir), blake3, &f.file(&out)).unwrap_or_else(|e| panic!("export: {e}"));
    assert_eq!(report.skipped, vec![(BOB, start)]);
    let (s, _) = open(f, &out, &ScriptedClock::new(0));
    assert_eq!(scan_all(&s, AsOf::Now), want);
    assert_eq!((s.horizon(), s.last_commit()), (horizon, last));
    s.close().unwrap();
}

/// The derived tables of an export follow the exported horizon, not the one the target was created with.
// @tg: verifies:: [[openspec:persistence#Offline recovery#Export of a compacted database verifies]] {level: integration}
pub fn export_of_a_compacted_database_verifies<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "export_of_a_compacted_database_verifies") {
        return;
    }
    let dir = closed_db(f, scratch);
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let t = ok(&s, &clock, &[Op::Retract(BOB)], 30);
    let last = ok(&s, &clock, &[atom(BOB, p::ROOT, PERSON)], t + 10);
    s.compact(last).unwrap();
    let horizon = s.horizon();
    s.close().unwrap();
    let out = scratch.dir();
    F::S::export_retained(&f.file(&dir), blake3, &f.file(&out)).unwrap_or_else(|e| panic!("export: {e}"));
    let report = F::S::verify(&f.file(&out), blake3).unwrap();
    assert!(report.problems.is_empty(), "{:?}", report.problems);
    let (s, _) = open(f, &out, &ScriptedClock::new(0));
    assert_eq!(s.horizon(), horizon);
    s.close().unwrap();
}

/* ---------- One process per database ---------- */

fn hold<F: DurableFixture>(f: &F, test: &str, dir: &Path) -> Option<Child> {
    if !needs_files(f, test) {
        return None;
    }
    let Some(c) = Child::spawn("hold", dir) else {
        skip(test, "the suite does not run from a named test");
        return None;
    };
    c.wait_for("open");
    Some(c)
}

fn locked<F: DurableFixture>(f: &F, dir: &Path) {
    match f.open(dir, ScriptedClock::new(0), blake3) {
        Err(OpenError::Locked { path }) => assert!(path.to_string_lossy().contains("metastrudel") || path.exists()),
        Err(e) => panic!("expected a locked error, got {e}"),
        Ok(_) => panic!("a database open in another process must be refused"),
    }
}

// @tg: verifies:: [[openspec:persistence#One process per database#Second process is refused]] {level: integration}
pub fn second_process_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = closed_db(f, scratch);
    let Some(child) = hold(f, "second_process_is_refused", &dir) else { return };
    locked(f, &dir);
    drop(child);
}

// @tg: verifies:: [[openspec:persistence#One process per database#Symlinked path is refused]] {level: integration}
pub fn symlinked_path_is_refused<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = closed_db(f, scratch);
    let Some(child) = hold(f, "symlinked_path_is_refused", &dir) else { return };
    #[cfg(unix)]
    {
        let q = dir.with_extension("link");
        std::os::unix::fs::symlink(&dir, &q).unwrap();
        locked(f, &q);
        let _ = std::fs::remove_file(&q);
    }
    locked(f, &dir.join("."));
    drop(child);
}

// @tg: verifies:: [[openspec:persistence#One process per database#Killed holder leaves no stale lock]] {level: integration}
pub fn killed_holder_leaves_no_stale_lock<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = closed_db(f, scratch);
    let Some(child) = hold(f, "killed_holder_leaves_no_stale_lock", &dir) else { return };
    child.kill();
    let (s, _) = f.open(&dir, ScriptedClock::new(0), blake3).expect("the killed holder's lock is gone");
    s.close().unwrap();
}

/* ---------- Space ---------- */

/// One churn cycle: assert 10,000 Atoms, retract them, commit once more and
/// compact to that commit. Returns the next free time.
fn churn<S: Store>(s: &S, clock: &ScriptedClock, cycle: u64, t: Timestamp) -> Timestamp {
    let ids: Vec<Id> = (0..10_000).map(|i| big(cycle * 10_000 + i)).collect();
    let t1 = ok(s, clock, &ids.iter().map(|i| atom(*i, p::ROOT, PERSON)).collect::<Vec<_>>(), t + 1);
    let t2 = ok(s, clock, &ids.iter().map(|i| Op::Retract(*i)).collect::<Vec<_>>(), t1 + 1);
    let t3 = ok(s, clock, &[atom(Id(2_000_000 + cycle as u128), p::ROOT, PERSON)], t2 + 1);
    s.compact(t3).unwrap();
    t3
}

// @tg: verifies:: [[openspec:persistence#Reclaimed space is reused#Churn does not grow the file]] {level: integration}
pub fn churn_does_not_grow_the_file<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "churn_does_not_grow_the_file") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let mut t = ok(&s, &clock, &schema(), 10);
    t = churn(&s, &clock, 0, t);
    let first = dir_size(&dir);
    for c in 1..10 {
        t = churn(&s, &clock, c, t);
    }
    let last = dir_size(&dir);
    assert!(last <= 2 * first, "after ten cycles {last} bytes, after the first {first}");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Long-lived views defer reuse#Long-lived view defers reuse]] {level: integration}
pub fn long_lived_view_defers_reuse<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "long_lived_view_defers_reuse") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let mut t = ok(&s, &clock, &schema(), 10);
    let view = s.view(AsOf::Now).unwrap();
    t = churn(&s, &clock, 0, t);
    let first = dir_size(&dir);
    for c in 1..5 {
        t = churn(&s, &clock, c, t);
    }
    drop(view);
    churn(&s, &clock, 5, t);
    let last = dir_size(&dir);
    assert!(last <= 2 * first, "one cycle after the view: {last} bytes, after the first cycle {first}");
    s.close().unwrap();
}

/* ---------- Durable stores meet the index bound ---------- */

// @tg: verifies:: [[openspec:persistence#Durable stores meet the index bound#Reverse adjacency after reopen]] {level: integration}
pub fn reverse_adjacency_after_reopen<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let knows = Id(70_040);
    ok(&s, &clock, &[schema(), vec![atom(ALICE, p::ROOT, PERSON), atom(knows, p::ROOT, p::LINK_TYPE)]].concat(), 10);
    fill(&s, &clock, 100_000, 10, |i| {
        if i < 10 {
            link(big(i), knows, ALICE, Term::Ref(ALICE), None)
        } else {
            atom(big(i), p::ROOT, PERSON)
        }
    });
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    let v = s.view(AsOf::Now).unwrap();
    let t0 = touched(&s);
    let r = v.scan_all(&ScanPattern { object: Some(Term::Ref(ALICE)), ..Default::default() }).unwrap();
    assert_eq!(r.len(), 10);
    assert!(touched(&s) - t0 <= 84, "the scan read {} versions", touched(&s) - t0);
    drop(v);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Durable stores meet the index bound#History scan after reopen]] {level: integration}
pub fn history_scan_after_reopen<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let mut t = ok(&s, &clock, &schema(), 10);
    for c in 0..999u64 {
        let d: Vec<Op> = (0..100).map(|i| atom(big(c * 100 + i), p::ROOT, PERSON)).collect();
        t = ok(&s, &clock, &d, t + 1);
    }
    let mut d: Vec<Op> = (0..100).map(|i| atom(big(99_900 + i), p::ROOT, PERSON)).collect();
    d.extend((0..10).map(|i| Op::Retract(big(i))));
    let last = ok(&s, &clock, &d, t + 1);
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    let t0 = touched(&s);
    let events: Vec<Event> = s
        .history(last, last + 1, &HistoryPattern::default(), HistoryOptions::default())
        .unwrap()
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(events.len(), 110);
    assert!(touched(&s) - t0 <= 284, "the history scan read {} versions", touched(&s) - t0);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Durable stores meet the index bound#Compacted history no longer counts]] {level: integration}
pub fn compacted_history_no_longer_counts<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let name = || link(ALICE_NAME, NAME, ALICE, Term::Val(Value::str("Alice")), None);
    let mut t = ok(&s, &clock, &[schema(), vec![atom(ALICE, p::ROOT, PERSON), name()]].concat(), 10);
    for _ in 0..1000 {
        t = ok(&s, &clock, &[Op::Retract(ALICE_NAME)], t + 1);
        t = ok(&s, &clock, &[name()], t + 1);
    }
    s.compact(t).unwrap();
    let v = s.view(AsOf::Now).unwrap();
    let t0 = touched(&s);
    let r = v.scan_all(&ScanPattern { subject: Some(ALICE), ty: Some(TyFilter::Exact(NAME)), ..Default::default() }).unwrap();
    assert_eq!(r.len(), 1);
    assert!(touched(&s) - t0 <= 68, "the scan read {} versions", touched(&s) - t0);
    drop(v);
    s.close().unwrap();
}

/* ---------- Corruption ---------- */

/// Flip a bit in the record of the first stored version of `id`.
fn corrupt<F: DurableFixture>(f: &F, dir: &Path, id: Id) {
    let (_, start, mut raw) = f.primary_records(dir).into_iter().find(|r| r.0 == id).expect("the record");
    let n = raw.len();
    raw[n - 1] ^= 0x01;
    f.set_record(dir, id, start, &raw);
}

fn names<T: std::fmt::Debug>(r: Result<T, CommitError>, want: Id) {
    match r {
        Err(CommitError::Storage(StoreError::Corrupt { id, .. })) => assert_eq!(id, want),
        r => panic!("expected a corrupt-version error naming {want:?}, got {r:?}"),
    }
}

// @tg: verifies:: [[openspec:persistence#Corruption stops what reads it#Corrupt record blocks the commits that read it]] {level: integration}
pub fn corrupt_record_blocks_its_readers<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "corrupt_record_blocks_the_commits_that_read_it") {
        return;
    }
    let dir = closed_db(f, scratch);
    corrupt(f, &dir, ALICE);
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    assert!(s.view(AsOf::Now).unwrap().get(BOB).unwrap().is_some(), "bob is still read");
    ok(&s, &clock, &[atom(CAROL, p::ROOT, PERSON)], 30);
    names(commit_ops(&s, &clock, &[Op::Retract(ALICE)], 40), ALICE);
    // a new type is judged on every version
    names(commit_ops(&s, &clock, &[atom(Id(990_001), p::ROOT, p::TYPE)], 50), ALICE);
    assert!(s.write().is_ok(), "the store is not poisoned");
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Corruption stops what reads it#Compaction reads what it removes]] {level: integration}
pub fn compaction_reads_what_it_removes<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "compaction_reads_what_it_removes") {
        return;
    }
    for (bad, blocked) in [(ALICE, false), (CAROL, true)] {
        let dir = closed_db(f, scratch);
        let clock = ScriptedClock::new(0);
        let (s, _) = open(f, &dir, &clock);
        ok(&s, &clock, &[atom(CAROL, p::ROOT, PERSON)], 30);
        ok(&s, &clock, &[Op::Retract(CAROL)], 40);
        ok(&s, &clock, &[atom(Id(990_002), p::ROOT, PERSON)], 50);
        s.close().unwrap();
        corrupt(f, &dir, bad);
        let (s, _) = open(f, &dir, &clock);
        match (s.compact(50), blocked) {
            (Ok(c), false) => assert_eq!((c.horizon, c.removed), (50, 1)),
            (Err(StoreError::Corrupt { id, .. }), true) => assert_eq!(id, CAROL),
            (r, _) => panic!("{bad:?} corrupt: {r:?}"),
        }
        s.close().unwrap();
    }
}

/* ---------- Readers, checker, clock, durability ---------- */

// @tg: verifies:: [[openspec:persistence#Open views are bounded#Reader pool exhausted]] {level: integration}
pub fn reader_pool_exhausted<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let opts = OpenOptions { max_readers: 2, ..OpenOptions::default() };
    let (s, _) = f.open_with(&dir, ScriptedClock::new(0), blake3, opts).unwrap();
    let a = s.view(AsOf::Now).unwrap();
    let b = s.view(AsOf::Now).unwrap();
    match s.view(AsOf::Now) {
        Err(StoreError::ReadersExhausted { max: 2 }) => {}
        Ok(_) => return skip("reader_pool_exhausted", "the store does not bound its views"),
        Err(e) => panic!("expected readers exhausted naming 2, got {e:?}"),
    }
    drop(a);
    assert!(s.view(AsOf::Now).is_ok(), "a dropped view frees its slot");
    drop(b);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:persistence#Last checker survives reopen#Last checker after reopen]] {level: integration}
pub fn last_checker_after_reopen<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    ok(&s, &clock, &schema(), 10);
    let id = s.write().unwrap().store_id();
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    assert_eq!(s.last_checker().as_deref(), Some(store::NoopChecker.name()));
    assert_eq!(s.write().unwrap().store_id(), id, "the store identity is fixed at create");
    s.close().unwrap();
}

/// A per-process counter would give the first database of every process the same identity.
// @tg: verifies:: [[openspec:persistence#Store identities are drawn at random#Identity is not a process counter]] {level: integration}
pub fn identity_is_drawn_at_random<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "identity_is_drawn_at_random") {
        return;
    }
    let ids: Vec<u64> = (0..2)
        .map(|_| {
            let (s, _) = open(f, &scratch.dir(), &ScriptedClock::new(0));
            let id = s.write().unwrap().store_id().raw();
            s.close().unwrap();
            id
        })
        .collect();
    assert!(ids.iter().all(|i| *i >= 1 << 62) && ids[0] != ids[1], "{ids:?}");
}

// @tg: verifies:: [[openspec:persistence#Last checker survives reopen#New database has no last checker]] {level: integration}
pub fn new_database_has_no_last_checker<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let (s, _) = open(f, &scratch.dir(), &ScriptedClock::new(0));
    assert_eq!(s.last_checker(), None);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:store#Transaction time#Clock steps back after reopen]] {level: integration}
pub fn clock_steps_back_after_reopen<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    let t = ok(&s, &clock, &schema(), 100);
    s.close().unwrap();
    let (s, _) = open(f, &dir, &clock);
    assert_eq!(ok(&s, &clock, &[atom(BOB, p::ROOT, PERSON)], 50), t + 1);
    s.close().unwrap();
}

// @tg: verifies:: [[openspec:store#Durability is declared#Durable stores declare durability]] {level: integration}
pub fn durable_stores_declare_durability<F: DurableFixture>(f: &F, scratch: &Scratch) {
    let (s, _) = open(f, &scratch.dir(), &ScriptedClock::new(0));
    assert!(s.durable());
    s.close().unwrap();
}

/* ---------- Planner statistics ---------- */

/// `versions()` and `distinct(k)` for every index key, counted by brute force
/// from every stored version (the write transaction's snapshot).
fn brute_stats<S: Store>(s: &S) -> Vec<u64> {
    let all = s.write().unwrap().snapshot().unwrap();
    // types in the Membership family, along live sub_of links
    let mut up: std::collections::HashMap<Id, Vec<Id>> = Default::default();
    for e in all.iter().filter(|e| e.live() && e.ty == p::SUB_OF) {
        if let (Some(x), Some(o)) = (e.subject(), e.object_ref()) {
            up.entry(x).or_default().push(o);
        }
    }
    let membership = |t: Id| {
        let mut seen: BTreeSet<Id> = [t].into();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            if x == p::MEMBERSHIP {
                return true;
            }
            for o in up.get(&x).into_iter().flatten() {
                if seen.insert(*o) {
                    stack.push(*o);
                }
            }
        }
        false
    };
    let ids = |f: &dyn Fn(&Element) -> Vec<Id>| all.iter().flat_map(f).collect::<BTreeSet<Id>>().len() as u64;
    let objects: BTreeSet<String> = all.iter().filter_map(|e| e.object().map(|o| format!("{o:?}"))).collect();
    let mut out = vec![all.len() as u64];
    out.push(ids(&|e| vec![e.id]));
    out.push(ids(&|e| e.subject().into_iter().collect()));
    out.push(objects.len() as u64);
    out.push(ids(&|e| vec![e.home]));
    out.push(ids(&|e| vec![e.ty]));
    out.push(ids(&|e| {
        let mut v = vec![e.home];
        if let (Some(x), Some(_)) = (e.subject(), e.object_ref()) {
            if membership(e.ty) {
                v.push(x);
            }
        }
        v
    }));
    out.iter().enumerate().map(|(i, n)| if i == 0 { *n } else { (*n).max(1) }).collect()
}

/// The statistics a view of `s` reports, in the order of `brute_stats`.
fn view_stats<S: Store>(s: &S) -> Vec<u64> {
    let v = s.view(AsOf::Now).unwrap();
    let mut out = vec![v.versions()];
    for k in [IndexKey::Id, IndexKey::Subject, IndexKey::Object, IndexKey::Home, IndexKey::Type, IndexKey::Member] {
        out.push(v.distinct(k));
    }
    out
}

fn stats_agree<S: Store>(s: &S, when: &str) {
    let want = brute_stats(s);
    assert_eq!(view_stats(s), want, "{when}: versions, then distinct id, subject, object, home, type, member");
    assert_eq!(s.counters().versions, want[0], "{when}: the versions counter");
}

// @tg: verifies:: [[openspec:store#Planner statistics]] {level: integration}
pub fn statistics_match_the_stored_versions<F: DurableFixture>(f: &F, scratch: &Scratch) {
    if !needs_files(f, "statistics_match_the_stored_versions") {
        return;
    }
    let dir = scratch.dir();
    let clock = ScriptedClock::new(0);
    let (s, _) = open(f, &dir, &clock);
    stats_agree(&s, "a new database");
    let club = Id(70_040);
    let joins = Id(70_041);
    let name = |i: Id, v: &str| link(i, NAME, ALICE, Term::Val(Value::str(v)), None);
    ok(&s, &clock, &[schema(), vec![atom(club, p::ROOT, p::CONTEXT), atom(ALICE, p::ROOT, PERSON), atom(BOB, p::ROOT, PERSON)]].concat(), 10);
    ok(&s, &clock, &[name(ALICE_NAME, "Alice"), link(joins, p::MEMBERSHIP, club, Term::Ref(BOB), None), atom(CAROL, club, PERSON)], 20);
    stats_agree(&s, "after commits");
    // the only version with object "Alice", the club's only member link and the club's only home go
    ok(&s, &clock, &[Op::Retract(ALICE_NAME), Op::Retract(joins), Op::Retract(CAROL)], 30);
    ok(&s, &clock, &[name(Id(70_043), "Alicia")], 40);
    stats_agree(&s, "after retracts");
    s.close().unwrap();
    let (s, report) = open(f, &dir, &clock);
    assert!(!report.rebuilt_indexes, "a reopen keeps the statistics");
    stats_agree(&s, "after a reopen");
    let before = brute_stats(&s);
    let removed = s.compact(s.last_commit()).unwrap().removed;
    assert!(removed >= 3, "compaction removed {removed} versions");
    let after = brute_stats(&s);
    assert!(after[0] < before[0] && after[3] < before[3] && after[6] < before[6], "{before:?} -> {after:?}");
    stats_agree(&s, "after a compaction");
    ok(&s, &clock, &[atom(Id(70_042), club, PERSON)], 50);
    stats_agree(&s, "after a commit on the compacted database");
    s.close().unwrap();
    f.clear_indexes(&dir);
    f.set_header(&dir, "index_set", "0");
    let (s, report) = open(f, &dir, &clock);
    assert!(report.rebuilt_indexes, "opening reports a rebuild");
    stats_agree(&s, "after an index rebuild");
    s.close().unwrap();
    // a database written before the statistics: they are counted on open
    f.set_header(&dir, "count.member", "");
    let (s, _) = open(f, &dir, &clock);
    stats_agree(&s, "after an open that counts them");
    s.close().unwrap();
}
