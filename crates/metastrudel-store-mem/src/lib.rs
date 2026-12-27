//! The in-memory store (design D8): versions keyed by `(id, tx.start)` in
//! insertion order, six logical indexes, as-of views bounded by the last
//! commit and by the compaction horizon, one writer at a time, and a view
//! registry that clamps compaction (add-persistent-stores D2). No persistence.

use metastrudel_core::identity::{blake3, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::prelude::{self as p};
use metastrudel_core::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

mod sync {
    #[cfg(loom)]
    pub use loom::sync::atomic::{AtomicU64, Ordering};
    #[cfg(loom)]
    pub use loom::sync::{Arc as RegArc, Condvar, Mutex, MutexGuard, RwLock};
    #[cfg(not(loom))]
    pub use std::sync::atomic::{AtomicU64, Ordering};
    #[cfg(not(loom))]
    pub use std::sync::{Arc as RegArc, Condvar, Mutex, MutexGuard, RwLock};
}
use sync::*;

type Key = (Id, Timestamp);

#[derive(Default)]
struct State {
    /// Every version, in insertion order.
    versions: Vec<Element>,
    by_id: BTreeMap<Key, usize>,
    /// subject, type, id, tx start
    spo: BTreeSet<(Id, Id, Id, Timestamp)>,
    /// object, type, subject, id, tx start
    ops: BTreeSet<(Term, Id, Id, Id, Timestamp)>,
    /// home, type, id, tx start
    by_home: BTreeSet<(Id, Id, Id, Timestamp)>,
    /// type, id, tx start
    by_type: BTreeSet<(Id, Id, Timestamp)>,
    /// context, member, row id, row tx start: home rows and Membership-link rows
    members: BTreeSet<(Id, Id, Id, Timestamp)>,
    /// time, kind, id, version tx start: an assert entry per version, a
    /// retract entry when its transaction end is set (design D9)
    by_tx: BTreeSet<(Timestamp, EventKind, Id, Timestamp)>,
    /// Entries per key of each index, and so the number of distinct keys (design D6).
    counts: Counts,
    last: Timestamp,
    /// The checker name of the last commit that changed a version.
    last_checker: Option<String>,
}

/// Index entries per key. A retract adds nothing, so between compactions every
/// count only grows, and an estimate taken later still bounds an earlier
/// view's scan; compaction recounts over the retained versions, which still
/// bound every view at or above the horizon.
#[derive(Default)]
struct Counts {
    id: HashMap<Id, u64>,
    subject: HashMap<Id, u64>,
    object: HashMap<Term, u64>,
    home: HashMap<Id, u64>,
    ty: HashMap<Id, u64>,
    member: HashMap<Id, u64>,
}

fn bump<K: std::hash::Hash + Eq>(m: &mut HashMap<K, u64>, k: K) {
    *m.entry(k).or_insert(0) += 1;
}

impl State {
    fn insert(&mut self, e: Element) {
        let k = (e.id, e.tx.start);
        let i = self.versions.len();
        self.by_id.insert(k, i);
        self.by_home.insert((e.home, e.ty, e.id, e.tx.start));
        self.by_type.insert((e.ty, e.id, e.tx.start));
        self.members.insert((e.home, e.id, e.id, e.tx.start));
        self.by_tx.insert((e.tx.start, EventKind::Assert, e.id, e.tx.start));
        bump(&mut self.counts.id, e.id);
        bump(&mut self.counts.home, e.home);
        bump(&mut self.counts.ty, e.ty);
        bump(&mut self.counts.member, e.home);
        if let Some((s, o)) = &e.link {
            self.spo.insert((*s, e.ty, e.id, e.tx.start));
            self.ops.insert((o.clone(), e.ty, *s, e.id, e.tx.start));
            bump(&mut self.counts.subject, *s);
            bump(&mut self.counts.object, o.clone());
            self.index_membership(&e);
        }
        self.versions.push(e);
    }

    /// The member-index row of a Link of a Membership type, made once.
    fn index_membership(&mut self, e: &Element) {
        if let Some((s, Term::Ref(x))) = &e.link {
            if self.is_membership_type_live(e.ty) && self.members.insert((*s, *x, e.id, e.tx.start)) {
                bump(&mut self.counts.member, *s);
            }
        }
    }

    /// Membership family of a link type among live `sub_of` links
    /// (`member-type` keeps it fixed while the type has live links).
    fn is_membership_type_live(&self, t: Id) -> bool {
        let mut seen: HashSet<Id> = [t].into();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            if x == p::MEMBERSHIP {
                return true;
            }
            for &(_, _, id, start) in self
                .spo
                .range((x, p::SUB_OF, Id(0), i64::MIN)..=(x, p::SUB_OF, Id(u128::MAX), i64::MAX))
            {
                let v = &self.versions[self.by_id[&(id, start)]];
                if v.live() {
                    if let Some(o) = v.object_ref() {
                        if seen.insert(o) {
                            stack.push(o);
                        }
                    }
                }
            }
        }
        false
    }

    /// Remove every version that `retained(h, _)` rejects, from the version
    /// list and every index, and recount; the number removed.
    fn compact(&mut self, h: Timestamp) -> u64 {
        let dead: HashSet<Key> = self
            .versions
            .iter()
            .filter(|e| !kernel::retained(h, e))
            .map(|e| (e.id, e.tx.start))
            .collect();
        if dead.is_empty() {
            return 0;
        }
        self.versions.retain(|e| kernel::retained(h, e));
        self.by_id = self.versions.iter().enumerate().map(|(i, e)| ((e.id, e.tx.start), i)).collect();
        self.spo.retain(|r| !dead.contains(&(r.2, r.3)));
        self.ops.retain(|r| !dead.contains(&(r.3, r.4)));
        self.by_home.retain(|r| !dead.contains(&(r.2, r.3)));
        self.by_type.retain(|r| !dead.contains(&(r.1, r.2)));
        self.members.retain(|r| !dead.contains(&(r.2, r.3)));
        self.by_tx.retain(|r| !dead.contains(&(r.2, r.3)));
        let mut c = Counts::default();
        for (id, _) in self.by_id.keys() {
            bump(&mut c.id, *id);
        }
        for r in &self.spo {
            bump(&mut c.subject, r.0);
        }
        for r in &self.ops {
            bump(&mut c.object, r.0.clone());
        }
        for r in &self.by_home {
            bump(&mut c.home, r.0);
        }
        for r in &self.by_type {
            bump(&mut c.ty, r.0);
        }
        for r in &self.members {
            bump(&mut c.member, r.0);
        }
        self.counts = c;
        dead.len() as u64
    }

    fn get(&self, k: &Key) -> &Element {
        &self.versions[self.by_id[k]]
    }

    fn live_version(&self, id: Id) -> Option<&Element> {
        self.by_id
            .range((id, i64::MIN)..=(id, i64::MAX))
            .map(|(_, &i)| &self.versions[i])
            .find(|e| e.live())
    }
}

/* ---------- the view registry (add-persistent-stores D2) ---------- */

/// The registry's state, under one mutex: the open views per transaction
/// time, the horizon, and the pending horizon of a compaction in progress.
struct Reg {
    open: BTreeMap<Timestamp, usize>,
    horizon: Timestamp,
    pending: Option<Timestamp>,
}

/// The view registry: views and history scans register their time before
/// they check the horizon, and compaction clamps its horizon by the least
/// registered time (register, then re-check).
// @tg: implements:: [[openspec:store#Compaction is clamped by open views]]
// @tg: implements:: [[openspec:store#Opening a view does not race with compaction]]
struct Registry {
    reg: Mutex<Reg>,
    done: Condvar,
}

impl Registry {
    fn new() -> Registry {
        Registry {
            reg: Mutex::new(Reg { open: BTreeMap::new(), horizon: MIN_TIMESTAMP, pending: None }),
            done: Condvar::new(),
        }
    }

    fn horizon(&self) -> Timestamp {
        self.reg.lock().unwrap().horizon
    }

    /// Register a view at `t`, then check: below the horizon it is refused;
    /// below the pending horizon of a running compaction it waits for that
    /// compaction to end and checks again.
    fn register(&self, t: Timestamp) -> Result<(), StoreError> {
        let mut g = self.reg.lock().unwrap();
        *g.open.entry(t).or_insert(0) += 1;
        loop {
            if t < g.horizon {
                let horizon = g.horizon;
                Self::remove(&mut g, t);
                return Err(StoreError::CompactedView { asked: t, horizon });
            }
            match g.pending {
                Some(p) if t < p => g = self.done.wait(g).unwrap(),
                _ => return Ok(()),
            }
        }
    }

    fn deregister(&self, t: Timestamp) {
        Self::remove(&mut self.reg.lock().unwrap(), t);
    }

    fn remove(g: &mut Reg, t: Timestamp) {
        if let Some(n) = g.open.get_mut(&t) {
            *n -= 1;
            if *n == 0 {
                g.open.remove(&t);
            }
        }
    }

    /// Compaction, step 1: publish the pending horizon `max(horizon, h)`.
    fn publish(&self, h: Timestamp) {
        let mut g = self.reg.lock().unwrap();
        g.pending = Some(g.horizon.max(h));
    }

    /// Compaction, step 2: read the least registered time `m` and fix the
    /// horizon reached, `max(horizon, min(h, m))`, as the pending horizon.
    fn clamp(&self, h: Timestamp) -> Timestamp {
        let mut g = self.reg.lock().unwrap();
        let m = g.open.keys().next().copied().unwrap_or(h);
        let h2 = g.horizon.max(h.min(m));
        g.pending = Some(h2);
        h2
    }

    /// Compaction, last step: publish the horizon reached (if it succeeded),
    /// clear the pending horizon and wake the views that wait.
    fn finish(&self, reached: Option<Timestamp>) {
        let mut g = self.reg.lock().unwrap();
        if let Some(h) = reached {
            g.horizon = g.horizon.max(h);
        }
        g.pending = None;
        self.done.notify_all();
    }
}

/// A view's registration; dropping it deregisters.
struct Registration {
    reg: RegArc<Registry>,
    t: Timestamp,
}

impl Drop for Registration {
    fn drop(&mut self) {
        self.reg.deregister(self.t);
    }
}

/// The in-memory store.
// @tg: implements:: [[openspec:store#In-memory store]]
pub struct MemStore {
    state: RwLock<State>,
    writer: Mutex<()>,
    registry: RegArc<Registry>,
    clock: Arc<dyn Clock>,
    hash: HashFn,
    touched: AtomicU64,
    id: StoreId,
}

impl OpenStore for MemStore {
    fn open(clock: Arc<dyn Clock>, hash: HashFn) -> MemStore {
        let mut st = State::default();
        for e in metastrudel_core::vocab::base() {
            st.insert(e);
        }
        MemStore {
            state: RwLock::new(st),
            writer: Mutex::new(()),
            registry: RegArc::new(Registry::new()),
            clock,
            hash,
            touched: AtomicU64::new(0),
            id: StoreId::fresh(),
        }
    }
}

impl MemStore {
    pub fn new(clock: Arc<dyn Clock>) -> MemStore {
        MemStore::open(clock, blake3)
    }
}

/// A view as of a fixed time. It pins its time when opened (registering it,
/// which holds compaction back) and takes the read lock for each call.
pub struct MemView<'a> {
    store: &'a MemStore,
    at: AsOf,
    _reg: Registration,
}

/// The one open write transaction.
pub struct MemTx<'a> {
    store: &'a MemStore,
    _guard: MutexGuard<'a, ()>,
    delta: Delta,
}

impl Store for MemStore {
    type View<'a> = MemView<'a>;
    type Tx<'a> = MemTx<'a>;

    // @tg: implements:: [[openspec:store#Views are bounded by the last commit]]
    // @tg: implements:: [[openspec:store#View as of now]]
    // @tg: implements:: [[openspec:store#Views are bounded by the compaction horizon]]
    // @tg: implements:: [[openspec:store#Opening a view does not race with compaction]]
    fn view(&self, asked: AsOf) -> Result<MemView<'_>, StoreError> {
        loop {
            let last = self.last_commit();
            let at = match asked {
                AsOf::Now => AsOf::Bitemporal {
                    tx: last,
                    valid: self.clock.now().max(last),
                },
                other => other,
            };
            let t = match at {
                AsOf::Tx(t) | AsOf::Bitemporal { tx: t, .. } => t,
                AsOf::Now => last,
            };
            if t > last {
                return Err(StoreError::FutureView { asked: t, last });
            }
            match self.registry.register(t) {
                Ok(()) => {
                    let _reg = Registration { reg: self.registry.clone(), t };
                    return Ok(MemView { store: self, at, _reg });
                }
                // a commit and a compaction past it ran since `last` was read
                Err(StoreError::CompactedView { .. }) if asked == AsOf::Now => continue,
                Err(e) => return Err(e),
            }
        }
    }

    // @tg: implements:: [[openspec:store#Isolation]]
    // @tg: implements:: [[openspec:store#Abandoned write transaction]]
    fn write(&self) -> Result<MemTx<'_>, StoreError> {
        let guard = self.writer.try_lock().map_err(|_| StoreError::WriteBusy)?;
        Ok(MemTx {
            store: self,
            _guard: guard,
            delta: Vec::new(),
        })
    }

    // @tg: implements:: [[openspec:store#Durability is declared]]
    fn durable(&self) -> bool {
        false
    }

    fn last_commit(&self) -> Timestamp {
        self.state.read().unwrap().last
    }

    fn counters(&self) -> Counters {
        Counters {
            versions: self.state.read().unwrap().versions.len() as u64,
            versions_touched: self.touched.load(Ordering::SeqCst),
        }
    }

    // @tg: implements:: [[openspec:store#History scans]]
    // @tg: implements:: [[openspec:store#History scans are streamed]]
    // @tg: implements:: [[openspec:store#History scan limits]]
    // @tg: implements:: [[openspec:store#History scans below the horizon]]
    // @tg: implements:: [[openspec:store#Transaction-time index]]
    fn history(
        &self,
        lo: Timestamp,
        hi: Timestamp,
        p: &HistoryPattern,
        opts: HistoryOptions,
    ) -> Result<History<'_>, StoreError> {
        check_history_range(hi, self.last_commit())?;
        // The scan registers the start of its range for as long as it runs.
        self.registry.register(lo)?;
        let reg = self.registry.clone();
        let pin = ViewPin::new(Box::new(move || reg.deregister(lo)));
        let after = opts.after.as_ref().map(|c| c.key());
        let iter = HistoryIter { store: self, lo, hi, after, pattern: p.clone(), buf: Vec::new(), done: false };
        Ok(History::new(Box::new(iter), opts.limit, pin))
    }

    // @tg: implements:: [[openspec:store#Compaction horizon]]
    // @tg: implements:: [[openspec:store#Compaction removes closed history]]
    // @tg: implements:: [[openspec:store#Compaction is clamped by open views]]
    // @tg: implements:: [[openspec:store#Opening a view does not race with compaction]]
    // @tg: implements:: [[openspec:store#Compaction is atomic]]
    fn compact(&self, h: Timestamp) -> Result<Compaction, StoreError> {
        let _writer = self.writer.try_lock().map_err(|_| StoreError::WriteBusy)?;
        let last = self.last_commit();
        if h > last {
            return Err(StoreError::FutureHorizon { asked: h, last });
        }
        self.registry.publish(h);
        let reached = self.registry.clamp(h);
        let removed = self.state.write().unwrap().compact(reached);
        self.registry.finish(Some(reached));
        Ok(Compaction { horizon: reached, removed })
    }

    fn horizon(&self) -> Timestamp {
        self.registry.horizon()
    }
}

/// Index entries read under one read lock (design D8).
const BATCH: usize = 64;

/// A history scan over `by_tx`, read in batches.
struct HistoryIter<'a> {
    store: &'a MemStore,
    lo: Timestamp,
    hi: Timestamp,
    /// The key of the last event read (exclusive).
    after: Option<(Timestamp, EventKind, Id, Timestamp)>,
    pattern: HistoryPattern,
    buf: Vec<Event>,
    done: bool,
}

impl Iterator for HistoryIter<'_> {
    type Item = Result<Event, StoreError>;
    fn next(&mut self) -> Option<Self::Item> {
        use std::ops::Bound::{Excluded, Included, Unbounded};
        while self.buf.is_empty() && !self.done {
            let st = self.store.state.read().unwrap();
            let start = match self.after {
                Some(k) => Excluded(k),
                None => Included((self.lo, EventKind::Retract, Id(0), i64::MIN)),
            };
            let entries: Vec<_> = st
                .by_tx
                .range((start, Unbounded))
                .take_while(|k| k.0 < self.hi)
                .take(BATCH)
                .copied()
                .collect();
            self.store.touched.fetch_add(entries.len() as u64, Ordering::SeqCst);
            if entries.len() < BATCH {
                self.done = true;
            }
            if let Some(k) = entries.last() {
                self.after = Some(*k);
            }
            for (at, kind, id, start) in entries {
                if at < self.lo {
                    continue;
                }
                let e = st.get(&(id, start));
                if self.pattern.matches(e) {
                    self.buf.push(Event { at, kind, element: e.clone() });
                }
            }
            self.buf.reverse();
        }
        self.buf.pop().map(Ok)
    }
}

impl WriteTx for MemTx<'_> {
    fn put(&mut self, e: NewElement) {
        self.delta.push(Op::Assert(e));
    }
    fn retract(&mut self, id: Id) {
        self.delta.push(Op::Retract(id));
    }
    fn delta(&self) -> &Delta {
        &self.delta
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self.store.state.read().unwrap().live_version(id).cloned())
    }
    /// Compaction removes what it does not retain, so every stored version is retained.
    fn snapshot(&self) -> Result<Vec<Element>, StoreError> {
        Ok(self.store.state.read().unwrap().versions.clone())
    }
    fn clock_now(&self) -> Timestamp {
        self.store.clock.now()
    }
    fn hash(&self) -> HashFn {
        self.store.hash
    }
    fn store_id(&self) -> StoreId {
        self.store.id
    }
    fn last_checker(&self) -> Option<String> {
        self.store.state.read().unwrap().last_checker.clone()
    }
    // @tg: implements:: [[openspec:store#Retraction never deletes]]
    // @tg: implements:: [[openspec:store#Commits record their checker]]
    fn apply(self, d: CheckedDelta) -> Result<(), StoreError> {
        let mut st = self.store.state.write().unwrap();
        let t = d.tx();
        for id in d.closes() {
            let k = st
                .by_id
                .range((*id, i64::MIN)..=(*id, i64::MAX))
                .map(|(_, &i)| i)
                .find(|&i| st.versions[i].live());
            if let Some(i) = k {
                st.versions[i].tx.end = Some(t);
                let start = st.versions[i].tx.start;
                st.by_tx.insert((t, EventKind::Retract, *id, start));
            }
        }
        for e in d.versions() {
            st.insert(e.clone());
        }
        if d.versions().iter().any(|e| e.ty == p::SUB_OF) {
            // a Link of a type that only this commit made a Membership subtype
            for e in d.versions() {
                st.index_membership(e);
            }
        }
        st.last = t;
        st.last_checker = Some(d.checker().to_string());
        Ok(())
    }
    fn index(&self) -> Option<&dyn VersionIndex> {
        Some(self)
    }
}

// @tg: implements:: [[decisions#A commit reads what its delta reaches]]
impl VersionIndex for MemTx<'_> {
    fn versions_by(&self, key: VersionsBy, limit: usize) -> Result<Vec<Element>, StoreError> {
        const LO: Id = Id(0);
        const HI: Id = Id(u128::MAX);
        const T0: Timestamp = i64::MIN;
        const T1: Timestamp = i64::MAX;
        let st = self.store.state.read().unwrap();
        let of = |k: Key| st.get(&k).clone();
        Ok(match key {
            VersionsBy::Id(x) => st.by_id.range((x, T0)..=(x, T1)).take(limit).map(|(_, &i)| st.versions[i].clone()).collect(),
            VersionsBy::Subject(x) => st.spo.range((x, LO, LO, T0)..=(x, HI, HI, T1)).take(limit).map(|r| of((r.2, r.3))).collect(),
            VersionsBy::Object(x) => {
                let o = Term::Ref(x);
                st.ops.range((o.clone(), LO, LO, LO, T0)..=(o, HI, HI, HI, T1)).take(limit).map(|r| of((r.3, r.4))).collect()
            }
            VersionsBy::Type(x) => st.by_type.range((x, LO, T0)..=(x, HI, T1)).take(limit).map(|r| of((r.1, r.2))).collect(),
            VersionsBy::Home(x) => st.by_home.range((x, LO, LO, T0)..=(x, HI, HI, T1)).take(limit).map(|r| of((r.2, r.3))).collect(),
        })
    }
    fn count(&self) -> u64 {
        self.store.state.read().unwrap().versions.len() as u64
    }
    fn last_tx(&self) -> Timestamp {
        self.store.state.read().unwrap().last
    }
}

impl MemView<'_> {
    fn touch(&self, n: usize) {
        self.store.touched.fetch_add(n as u64, Ordering::SeqCst);
    }

    /// Types that are `t` or descend from it, among visible `sub_of` links.
    fn subtypes(&self, st: &State, t: Id) -> HashSet<Id> {
        let mut seen: HashSet<Id> = [t].into();
        let mut stack = vec![t];
        while let Some(x) = stack.pop() {
            let r = st.ops.range(
                (Term::Ref(x), p::SUB_OF, Id(0), Id(0), i64::MIN)
                    ..=(
                        Term::Ref(x),
                        p::SUB_OF,
                        Id(u128::MAX),
                        Id(u128::MAX),
                        i64::MAX,
                    ),
            );
            let mut n = 0;
            for (_, _, s, id, start) in r {
                n += 1;
                if self.at.visible(st.get(&(*id, *start))) && seen.insert(*s) {
                    stack.push(*s);
                }
            }
            self.touch(n);
        }
        seen
    }

    /// Visible versions of `id`.
    fn versions_of(&self, st: &State, id: Id) -> Vec<Key> {
        let ks: Vec<Key> = st
            .by_id
            .range((id, i64::MIN)..=(id, i64::MAX))
            .map(|(k, _)| *k)
            .collect();
        self.touch(ks.len());
        ks
    }

    // @tg: implements:: [[openspec:store#Member filters read the candidate's membership]]
    fn member_ok(&self, st: &State, m: Id, e: &Element, memb: &HashSet<Id>) -> bool {
        if e.home == m {
            return true;
        }
        let r = st
            .members
            .range((m, e.id, Id(0), i64::MIN)..=(m, e.id, Id(u128::MAX), i64::MAX));
        let mut n = 0;
        let mut ok = false;
        for (_, _, id, start) in r {
            n += 1;
            let l = st.get(&(*id, *start));
            if memb.contains(&l.ty)
                && self.at.visible(l)
                && l.subject() == Some(m)
                && l.object_ref() == Some(e.id)
            {
                ok = true;
                break;
            }
        }
        self.touch(n);
        ok
    }

    /// The index a scan reads, chosen by the least entry count among the
    /// pattern's indexed constraints, with that count.
    fn source(&self, st: &State, pat: &ScanPattern, subs: &Option<Vec<Id>>) -> (Source, u64) {
        let exact = match pat.ty {
            Some(TyFilter::Exact(t)) => Some(t),
            _ => None,
        };
        let (lo, hi) = exact.map(|t| (t, t)).unwrap_or((Id(0), Id(u128::MAX)));
        let c = &st.counts;
        let mut best = (Source::All, st.versions.len() as u64);
        let mut offer = |src: Source, n: u64| {
            if n < best.1 {
                best = (src, n);
            }
        };
        if let Some(s) = pat.subject {
            offer(Source::Spo { s, lo, hi }, c.subject.get(&s).copied().unwrap_or(0));
        }
        if let Some(o) = &pat.object {
            offer(Source::Ops { o: o.clone(), lo, hi }, c.object.get(o).copied().unwrap_or(0));
        }
        if let Some(m) = pat.member_of {
            offer(Source::Members { m }, c.member.get(&m).copied().unwrap_or(0));
        }
        if let Some(h) = pat.home {
            offer(Source::Home { h, lo, hi }, c.home.get(&h).copied().unwrap_or(0));
        }
        if let Some(t) = exact {
            offer(Source::Types { ts: vec![t] }, c.ty.get(&t).copied().unwrap_or(0));
        }
        if let Some(ts) = subs {
            let n = ts.iter().map(|t| c.ty.get(t).copied().unwrap_or(0)).sum();
            offer(Source::Types { ts: ts.clone() }, n);
        }
        best
    }

    /// The full check of a candidate version against `pat`.
    fn accepts(&self, st: &State, pat: &ScanPattern, e: &Element, subs: &Option<Vec<Id>>, memb: &Option<HashSet<Id>>) -> bool {
        self.at.visible(e)
            && pat.shape.is_none_or(|s| (s == Shape::Atom) == e.is_atom())
            && pat.home.is_none_or(|h| e.home == h)
            && match pat.ty {
                None => true,
                Some(TyFilter::Exact(t)) => e.ty == t,
                Some(TyFilter::WithSubtypes(_)) => subs.as_ref().unwrap().contains(&e.ty),
            }
            && pat.subject.is_none_or(|s| e.subject() == Some(s))
            && pat.object.as_ref().is_none_or(|o| e.object() == Some(o))
            && pat.member_of.is_none_or(|m| self.member_ok(st, m, e, memb.as_ref().unwrap()))
    }
}

/// The index a streaming scan reads.
#[derive(Clone)]
enum Source {
    Spo { s: Id, lo: Id, hi: Id },
    Ops { o: Term, lo: Id, hi: Id },
    Home { h: Id, lo: Id, hi: Id },
    /// The `by_type` ranges of these types, one after the other.
    Types { ts: Vec<Id> },
    Members { m: Id },
    All,
}

/// Where a streaming scan resumes: the last index entry it read.
#[derive(Clone)]
enum Pos {
    Spo((Id, Id, Id, Timestamp)),
    Ops((Term, Id, Id, Id, Timestamp)),
    Home((Id, Id, Id, Timestamp)),
    /// The type's position in the list, and the last `by_type` entry read.
    Type(usize, Option<(Id, Id, Timestamp)>),
    Member((Id, Id, Id, Timestamp)),
    All(Key),
}

/// A streaming scan (design D8): it takes the read lock per batch of 64 index
/// entries and resumes from the last key. Index entries that later commits add
/// hold versions that start after the view's time, which the visibility check
/// skips.
struct ScanIter<'a> {
    view: &'a MemView<'a>,
    pat: ScanPattern,
    source: Source,
    pos: Option<Pos>,
    subs: Option<Vec<Id>>,
    memb: Option<HashSet<Id>>,
    /// Members already expanded (a member index scan).
    seen: HashSet<Id>,
    buf: Vec<Element>,
    done: bool,
}

fn after<T: Ord + Clone>(pos: Option<&T>, lo: T) -> (std::ops::Bound<T>, std::ops::Bound<T>) {
    use std::ops::Bound::{Excluded, Included, Unbounded};
    (pos.map_or(Included(lo), |p| Excluded(p.clone())), Unbounded)
}

impl ScanIter<'_> {
    /// Read one batch of index entries; returns the candidate version keys.
    fn batch(&mut self, st: &State) -> Vec<Key> {
        let mut keys = Vec::new();
        let n = match &self.source {
            Source::Spo { s, lo, hi } => {
                let p = match &self.pos { Some(Pos::Spo(k)) => Some(k), _ => None };
                let rows: Vec<_> = st.spo.range(after(p, (*s, *lo, Id(0), i64::MIN)))
                    .take_while(|r| r.0 == *s && r.1 <= *hi).take(BATCH).copied().collect();
                keys.extend(rows.iter().map(|r| (r.2, r.3)));
                if let Some(r) = rows.last() { self.pos = Some(Pos::Spo(*r)); }
                rows.len()
            }
            Source::Ops { o, lo, hi } => {
                let p = match &self.pos { Some(Pos::Ops(k)) => Some(k), _ => None };
                let rows: Vec<_> = st.ops.range(after(p, (o.clone(), *lo, Id(0), Id(0), i64::MIN)))
                    .take_while(|r| r.0 == *o && r.1 <= *hi).take(BATCH).cloned().collect();
                keys.extend(rows.iter().map(|r| (r.3, r.4)));
                if let Some(r) = rows.last() { self.pos = Some(Pos::Ops(r.clone())); }
                rows.len()
            }
            Source::Home { h, lo, hi } => {
                let p = match &self.pos { Some(Pos::Home(k)) => Some(k), _ => None };
                let rows: Vec<_> = st.by_home.range(after(p, (*h, *lo, Id(0), i64::MIN)))
                    .take_while(|r| r.0 == *h && r.1 <= *hi).take(BATCH).copied().collect();
                keys.extend(rows.iter().map(|r| (r.2, r.3)));
                if let Some(r) = rows.last() { self.pos = Some(Pos::Home(*r)); }
                rows.len()
            }
            Source::Types { ts } => {
                let (mut i, mut last) = match &self.pos { Some(Pos::Type(i, l)) => (*i, *l), _ => (0, None) };
                let mut read = 0;
                while i < ts.len() && read < BATCH {
                    let t = ts[i];
                    let want = BATCH - read;
                    let rows: Vec<_> = st.by_type.range(after(last.as_ref(), (t, Id(0), i64::MIN)))
                        .take_while(|r| r.0 == t).take(want).copied().collect();
                    read += rows.len();
                    keys.extend(rows.iter().map(|r| (r.1, r.2)));
                    if rows.len() < want {
                        // this type is exhausted
                        i += 1;
                        last = None;
                    } else {
                        last = rows.last().copied();
                    }
                }
                self.pos = Some(Pos::Type(i, last));
                if i >= ts.len() {
                    self.done = true;
                }
                read
            }
            Source::Members { m } => {
                let p = match &self.pos { Some(Pos::Member(k)) => Some(k), _ => None };
                let rows: Vec<_> = st.members.range(after(p, (*m, Id(0), Id(0), i64::MIN)))
                    .take_while(|r| r.0 == *m).take(BATCH).copied().collect();
                if let Some(r) = rows.last() { self.pos = Some(Pos::Member(*r)); }
                let memb = self.memb.as_ref().unwrap();
                for (_, member, row, start) in &rows {
                    let r = st.get(&(*row, *start));
                    let counts = *row == *member || (self.view.at.visible(r) && memb.contains(&r.ty));
                    if counts && self.seen.insert(*member) {
                        keys.extend(self.view.versions_of(st, *member));
                    }
                }
                rows.len()
            }
            Source::All => {
                let p = match &self.pos { Some(Pos::All(k)) => Some(k), _ => None };
                let rows: Vec<Key> = st.by_id.range(after(p, (Id(0), i64::MIN)))
                    .take(BATCH).map(|(k, _)| *k).collect();
                keys.extend(rows.iter().copied());
                if let Some(r) = rows.last() { self.pos = Some(Pos::All(*r)); }
                rows.len()
            }
        };
        if !matches!(self.source, Source::Types { .. }) && n < BATCH {
            self.done = true;
        }
        self.view.touch(keys.len());
        keys
    }
}

impl Iterator for ScanIter<'_> {
    type Item = Result<Element, StoreError>;
    fn next(&mut self) -> Option<Self::Item> {
        while self.buf.is_empty() && !self.done {
            let store = self.view.store;
            let st = store.state.read().unwrap();
            let keys = self.batch(&st);
            for k in keys {
                let e = st.get(&k);
                if self.view.accepts(&st, &self.pat, e, &self.subs, &self.memb) {
                    self.buf.push(e.clone());
                }
            }
            self.buf.reverse();
        }
        self.buf.pop().map(Ok)
    }
}

// @tg: implements:: [[openspec:store#Planner statistics]]
// @tg: implements:: [[openspec:store#Closure estimates are bounded]]
// @tg: implements:: [[openspec:store#Estimates bound scans]]
impl Stats for MemView<'_> {
    fn versions(&self) -> u64 {
        self.store.state.read().unwrap().versions.len() as u64
    }

    /// The least entry count among the pattern's indexed constraints; for a
    /// closure, the sum over the closure's types, whose walk reads only the
    /// `sub_of` versions whose object is in the closure.
    fn estimate(&self, p: &ScanPattern) -> u64 {
        let st = self.store.state.read().unwrap();
        let subs = match p.ty {
            Some(TyFilter::WithSubtypes(t)) => Some(self.subtypes(&st, t).into_iter().collect()),
            _ => None,
        };
        self.source(&st, p, &subs).1
    }

    fn distinct(&self, key: IndexKey) -> u64 {
        let st = self.store.state.read().unwrap();
        let c = &st.counts;
        let n = match key {
            IndexKey::Id => c.id.len(),
            IndexKey::Subject => c.subject.len(),
            IndexKey::Object => c.object.len(),
            IndexKey::Home => c.home.len(),
            IndexKey::Type => c.ty.len(),
            IndexKey::Member => c.member.len(),
        };
        (n as u64).max(1)
    }
}

impl ReadView for MemView<'_> {
    fn as_of(&self) -> AsOf {
        self.at
    }

    // @tg: implements:: [[openspec:store#Point lookup]]
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        let st = self.store.state.read().unwrap();
        Ok(self
            .versions_of(&st, id)
            .into_iter()
            .map(|k| st.get(&k))
            .find(|e| self.at.visible(e))
            .cloned())
    }

    // @tg: implements:: [[openspec:store#Pattern scans]]
    // @tg: implements:: [[openspec:store#Logical indexes]]
    // @tg: implements:: [[openspec:store#Streaming scans]]
    // @tg: implements:: [[openspec:store#Drained scans are bounded]]
    fn scan<'a>(&'a self, pat: &ScanPattern) -> Scan<'a> {
        let st = self.store.state.read().unwrap();
        let memb = pat.member_of.map(|_| self.subtypes(&st, p::MEMBERSHIP));
        let subs: Option<Vec<Id>> = match pat.ty {
            Some(TyFilter::WithSubtypes(t)) => {
                let mut v: Vec<Id> = self.subtypes(&st, t).into_iter().collect();
                v.sort();
                Some(v)
            }
            _ => None,
        };
        let (source, _) = self.source(&st, pat, &subs);
        drop(st);
        Box::new(ScanIter {
            view: self,
            pat: pat.clone(),
            source,
            pos: None,
            subs,
            memb,
            seen: HashSet::new(),
            buf: Vec::new(),
            done: false,
        })
    }
}

/// Commit the pending delta of `tx` through the kernel (re-exported for convenience).
pub fn commit(tx: MemTx<'_>, checker: &dyn Checker) -> Result<CommitResult, CommitError> {
    kernel::commit(tx, checker)
}
