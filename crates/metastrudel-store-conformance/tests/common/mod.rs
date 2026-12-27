//! A second store type for the suite's own tests: a naive list of versions
//! with no indexes. `second_store.rs` runs it as is; `durable_stub.rs` wraps
//! it as a durable store whose databases live in a per-path registry.
#![allow(dead_code)]
use metastrudel_core::identity::{blake3, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::*;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, MutexGuard, RwLock};

/// Open views per transaction time, and the horizon. Compaction holds this
/// lock for its whole run, so a view opens wholly before or after it.
pub struct Reg {
    pub open: BTreeMap<Timestamp, usize>,
    pub horizon: Timestamp,
}

pub fn register(reg: &Arc<Mutex<Reg>>, t: Timestamp) -> Result<Pin, StoreError> {
    let mut g = reg.lock().unwrap();
    if t < g.horizon {
        return Err(StoreError::CompactedView { asked: t, horizon: g.horizon });
    }
    *g.open.entry(t).or_insert(0) += 1;
    Ok(Pin(reg.clone(), t))
}

/// A registration, released on drop.
pub struct Pin(Arc<Mutex<Reg>>, Timestamp);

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

pub struct ListStore {
    pub versions: Arc<RwLock<Vec<Element>>>,
    pub reg: Arc<Mutex<Reg>>,
    pub last_checker: Arc<RwLock<Option<String>>>,
    pub id: StoreId,
    pub writer: Mutex<()>,
    pub clock: Arc<dyn Clock>,
    pub hash: HashFn,
    /// What `durable()` answers: the durable stub sets it.
    pub durable: bool,
}

impl ListStore {
    /// A fresh store over the base graph.
    pub fn fresh(clock: Arc<dyn Clock>) -> ListStore {
        ListStore {
            versions: Arc::new(RwLock::new(metastrudel_core::vocab::base())),
            reg: Arc::new(Mutex::new(Reg { open: BTreeMap::new(), horizon: MIN_TIMESTAMP })),
            last_checker: Arc::new(RwLock::new(None)),
            id: StoreId::fresh(),
            writer: Mutex::new(()),
            clock,
            hash: blake3,
            durable: false,
        }
    }
}

pub struct ListView<'a>(&'a ListStore, AsOf, #[allow(dead_code)] Pin);
/// The store, the writer lock (held, never read) and the pending delta.
pub struct ListTx<'a>(&'a ListStore, #[allow(dead_code)] MutexGuard<'a, ()>, Delta);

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
        self.durable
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
    fn apply(self, d: CheckedDelta) -> Result<(), StoreError> {
        *self.0.last_checker.write().unwrap() = Some(d.checker().to_string());
        let mut v = self.0.versions.write().unwrap();
        for e in v.iter_mut() {
            if e.live() && d.closes().contains(&e.id) {
                e.tx.end = Some(d.tx());
            }
        }
        v.extend(d.versions().iter().cloned());
        Ok(())
    }
    fn index(&self) -> Option<&dyn VersionIndex> {
        Some(self)
    }
}

impl VersionIndex for ListTx<'_> {
    fn versions_by(&self, key: VersionsBy, limit: usize) -> Result<Vec<Element>, StoreError> {
        let hit = |e: &&Element| match key {
            VersionsBy::Id(x) => e.id == x,
            VersionsBy::Subject(x) => e.subject() == Some(x),
            VersionsBy::Object(x) => e.object_ref() == Some(x),
            VersionsBy::Type(x) => e.ty == x,
            VersionsBy::Home(x) => e.home == x,
        };
        Ok(self.0.versions.read().unwrap().iter().filter(hit).take(limit).cloned().collect())
    }
    fn count(&self) -> u64 {
        self.0.versions.read().unwrap().len() as u64
    }
    fn last_tx(&self) -> Timestamp {
        kernel::last_tx(&self.0.versions.read().unwrap())
    }
}

