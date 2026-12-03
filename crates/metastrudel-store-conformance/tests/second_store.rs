//! A second store type, defined here, run through the suite with no test code
//! specific to it: a naive list of versions with no indexes.
use metastrudel_core::identity::{blake3, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::*;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, MutexGuard, RwLock};

/// Open views per transaction time, and the horizon. Compaction holds this
/// lock for its whole run, so a view opens wholly before or after it.
struct Reg {
    open: BTreeMap<Timestamp, usize>,
    horizon: Timestamp,
}

fn register(reg: &Arc<Mutex<Reg>>, t: Timestamp) -> Result<Pin, StoreError> {
    let mut g = reg.lock().unwrap();
    if t < g.horizon {
        return Err(StoreError::CompactedView { asked: t, horizon: g.horizon });
    }
    *g.open.entry(t).or_insert(0) += 1;
    Ok(Pin(reg.clone(), t))
}

/// A registration, released on drop.
struct Pin(Arc<Mutex<Reg>>, Timestamp);

impl Drop for Pin {
    fn drop(&mut self) {
        let mut g = self.0.lock().unwrap();
        let n = g.open.get_mut(&self.1).unwrap();
        *n -= 1;
        if *n == 0 {
            g.open.remove(&self.1);
        }
    }
}

struct ListStore {
    versions: RwLock<Vec<Element>>,
    reg: Arc<Mutex<Reg>>,
    last_checker: RwLock<Option<String>>,
    id: StoreId,
    writer: Mutex<()>,
    clock: Arc<dyn Clock>,
    hash: HashFn,
}

struct ListView<'a>(&'a ListStore, AsOf, #[allow(dead_code)] Pin);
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
        Ok(ListView(self, at, register(&self.reg, t)?))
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
        let pin = register(&self.reg, lo)?;
        let evs = history_list(&self.versions.read().unwrap(), lo, hi, p, opts.after.as_ref());
        Ok(History::new(Box::new(evs.into_iter().map(Ok)), opts.limit, ViewPin::new(Box::new(move || drop(pin)))))
    }
    fn compact(&self, h: Timestamp) -> Result<Compaction, StoreError> {
        let _w = self.writer.try_lock().map_err(|_| StoreError::WriteBusy)?;
        let last = self.last_commit();
        if h > last {
            return Err(StoreError::FutureHorizon { asked: h, last });
        }
        let mut g = self.reg.lock().unwrap();
        let m = g.open.keys().next().copied().unwrap_or(h);
        let h2 = g.horizon.max(h.min(m));
        let mut v = self.versions.write().unwrap();
        let before = v.len();
        v.retain(|e| kernel::retained(h2, e));
        g.horizon = h2;
        Ok(Compaction { horizon: h2, removed: (before - v.len()) as u64 })
    }
    fn horizon(&self) -> Timestamp {
        self.reg.lock().unwrap().horizon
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
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self
            .0
            .versions
            .read()
            .unwrap()
            .iter()
            .find(|e| e.id == id && e.live())
            .cloned())
    }
    fn snapshot(&self) -> Result<Vec<Element>, StoreError> {
        Ok(self.0.versions.read().unwrap().clone())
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
        reg: Arc::new(Mutex::new(Reg { open: BTreeMap::new(), horizon: MIN_TIMESTAMP })),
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
