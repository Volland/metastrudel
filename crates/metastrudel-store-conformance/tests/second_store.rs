//! A second store type, defined here, run through the suite with no test code
//! specific to it: a naive list of versions with no indexes.
use metastrudel_core::identity::{blake3, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::*;
use std::sync::{Arc, Mutex, MutexGuard, RwLock};

struct ListStore {
    versions: RwLock<Vec<Element>>,
    last_checker: RwLock<Option<String>>,
    id: StoreId,
    writer: Mutex<()>,
    clock: Arc<dyn Clock>,
    hash: HashFn,
}

struct ListView<'a>(&'a ListStore, AsOf);
/// The store, the writer lock (held, never read) and the pending delta.
struct ListTx<'a>(&'a ListStore, #[allow(dead_code)] MutexGuard<'a, ()>, Delta);

impl Store for ListStore {
    type View<'a> = ListView<'a>;
    type Tx<'a> = ListTx<'a>;
    fn view(&self, at: AsOf) -> Result<ListView<'_>, StoreError> {
        let last = self.last_commit();
        let at = match at {
            AsOf::Now => AsOf::Bitemporal {
                tx: last,
                valid: self.clock.now().max(last),
            },
            a => a,
        };
        let t = match at {
            AsOf::Tx(t) | AsOf::Bitemporal { tx: t, .. } => t,
            AsOf::Now => last,
        };
        if t > last {
            return Err(StoreError::FutureView { asked: t, last });
        }
        Ok(ListView(self, at))
    }
    fn write(&self) -> Result<ListTx<'_>, StoreError> {
        Ok(ListTx(
            self,
            self.writer.try_lock().map_err(|_| StoreError::WriteBusy)?,
            Vec::new(),
        ))
    }
    fn durable(&self) -> bool {
        false
    }
    fn last_commit(&self) -> Timestamp {
        kernel::last_tx(&self.versions.read().unwrap())
    }
    fn counters(&self) -> Counters {
        let n = self.versions.read().unwrap().len() as u64;
        Counters {
            versions: n,
            versions_touched: 0,
        }
    }
    fn history(
        &self,
        lo: Timestamp,
        hi: Timestamp,
        p: &HistoryPattern,
        opts: HistoryOptions,
    ) -> Result<History<'_>, StoreError> {
        check_history_range(hi, self.last_commit())?;
        let evs = history_list(&self.versions.read().unwrap(), lo, hi, p, opts.after.as_ref());
        Ok(History::new(Box::new(evs.into_iter().map(Ok)), opts.limit, ViewPin::default()))
    }
}

impl Stats for ListView<'_> {
    fn versions(&self) -> u64 {
        self.0.versions.read().unwrap().len() as u64
    }
    /// Exact: the scan's own result count.
    fn estimate(&self, p: &ScanPattern) -> u64 {
        kernel::scan_list(&self.0.versions.read().unwrap(), self.1, p).len() as u64
    }
    fn distinct(&self, _key: IndexKey) -> u64 {
        self.versions().max(1)
    }
}

impl ReadView for ListView<'_> {
    fn as_of(&self) -> AsOf {
        self.1
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(kernel::view(&self.0.versions.read().unwrap(), self.1)
            .into_iter()
            .find(|e| e.id == id))
    }
    fn scan<'a>(&'a self, p: &ScanPattern) -> Scan<'a> {
        Box::new(kernel::scan_list(&self.0.versions.read().unwrap(), self.1, p).into_iter().map(Ok))
    }
}

impl WriteTx for ListTx<'_> {
    fn put(&mut self, e: NewElement) {
        self.2.push(Op::Assert(e))
    }
    fn retract(&mut self, id: Id) {
        self.2.push(Op::Retract(id))
    }
    fn delta(&self) -> &Delta {
        &self.2
    }
    fn get(&self, id: Id) -> Option<Element> {
        self.0
            .versions
            .read()
            .unwrap()
            .iter()
            .find(|e| e.id == id && e.live())
            .cloned()
    }
    fn snapshot(&self) -> Vec<Element> {
        self.0.versions.read().unwrap().clone()
    }
    fn clock_now(&self) -> Timestamp {
        self.0.clock.now()
    }
    fn hash(&self) -> HashFn {
        self.0.hash
    }
    fn store_id(&self) -> StoreId {
        self.0.id
    }
    fn last_checker(&self) -> Option<String> {
        self.0.last_checker.read().unwrap().clone()
    }
    fn apply(self, d: CheckedDelta) {
        *self.0.last_checker.write().unwrap() = Some(d.checker().to_string());
        let mut v = self.0.versions.write().unwrap();
        for e in v.iter_mut() {
            if e.live() && d.closes().contains(&e.id) {
                e.tx.end = Some(d.tx());
            }
        }
        v.extend(d.versions().iter().cloned());
    }
}

// @tg: verifies:: [[openspec:store#Store conformance suite#Suite is store-agnostic]] {level: integration}
#[test]
fn suite_runs_against_a_second_store_type() {
    // The index-bound tests read the versions-touched counter, which this
    // store does not keep (it reports 0), so they pass trivially here.
    metastrudel_store_conformance::run_all(|clock| ListStore {
        versions: RwLock::new(metastrudel_core::vocab::base()),
        last_checker: RwLock::new(None),
        id: StoreId::fresh(),
        writer: Mutex::new(()),
        clock,
        hash: blake3,
    });
}

// @tg: verifies:: [[openspec:store#Lean reference and test vectors#Format version mismatch]] {level: differential}
#[test]
fn unknown_format_fails_naming_file_and_version() {
    let dir = std::env::temp_dir().join(format!("ms-vec-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = metastrudel_store_conformance::vectors::corpus_dir()
        .join("kernel/home/first-user-context.json");
    let mut j: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(src).unwrap()).unwrap();
    j["format"] = serde_json::json!(99);
    let f = dir.join("doctored.json");
    std::fs::write(&f, j.to_string()).unwrap();
    let err = metastrudel_store_conformance::vectors::read_vector(&f)
        .err()
        .expect("must fail, not skip");
    assert!(err.contains("doctored.json") && err.contains("99"), "{err}");
}
