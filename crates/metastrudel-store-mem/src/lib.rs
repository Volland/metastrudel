//! The in-memory store (design D8): versions keyed by `(id, tx.start)` in
//! insertion order, six logical indexes, as-of views bounded by the last
//! commit, one writer at a time. No persistence.

use metastrudel_core::identity::{blake3, HashFn};
use metastrudel_core::kernel::{self, CheckedDelta, Delta};
use metastrudel_core::prelude::{self as p};
use metastrudel_core::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

mod sync {
    #[cfg(loom)]
    pub use loom::sync::atomic::{AtomicU64, Ordering};
    #[cfg(loom)]
    pub use loom::sync::{Mutex, MutexGuard, RwLock};
    #[cfg(not(loom))]
    pub use std::sync::atomic::{AtomicU64, Ordering};
    #[cfg(not(loom))]
    pub use std::sync::{Mutex, MutexGuard, RwLock};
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
    last: Timestamp,
    /// The checker name of the last commit that changed a version.
    last_checker: Option<String>,
}

impl State {
    fn insert(&mut self, e: Element) {
        let k = (e.id, e.tx.start);
        let i = self.versions.len();
        self.by_id.insert(k, i);
        self.by_home.insert((e.home, e.ty, e.id, e.tx.start));
        self.by_type.insert((e.ty, e.id, e.tx.start));
        self.members.insert((e.home, e.id, e.id, e.tx.start));
        if let Some((s, o)) = &e.link {
            self.spo.insert((*s, e.ty, e.id, e.tx.start));
            self.ops.insert((o.clone(), e.ty, *s, e.id, e.tx.start));
            if let Term::Ref(x) = o {
                if self.is_membership_type_live(e.ty) {
                    self.members.insert((*s, *x, e.id, e.tx.start));
                }
            }
        }
        self.versions.push(e);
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

/// The in-memory store.
// @tg: implements:: [[openspec:store#In-memory store]]
pub struct MemStore {
    state: RwLock<State>,
    writer: Mutex<()>,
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

/// A view as of a fixed time. It pins its time when opened and takes the read
/// lock for each call.
pub struct MemView<'a> {
    store: &'a MemStore,
    at: AsOf,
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
    fn view(&self, at: AsOf) -> Result<MemView<'_>, StoreError> {
        let last = self.last_commit();
        let at = match at {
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
        Ok(MemView { store: self, at })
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

    fn stats(&self) -> Stats {
        Stats {
            versions: self.state.read().unwrap().versions.len() as u64,
            versions_touched: self.touched.load(Ordering::SeqCst),
        }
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
    fn get(&self, id: Id) -> Option<Element> {
        self.store.state.read().unwrap().live_version(id).cloned()
    }
    fn snapshot(&self) -> Vec<Element> {
        self.store.state.read().unwrap().versions.clone()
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
    fn apply(self, d: CheckedDelta) {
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
            }
        }
        for e in d.versions() {
            st.insert(e.clone());
        }
        st.last = t;
        st.last_checker = Some(d.checker().to_string());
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

    fn member_ok(&self, st: &State, m: Id, e: &Element, memb: &HashSet<Id>) -> bool {
        if e.home == m {
            return true;
        }
        let r = st
            .spo
            .range((m, Id(0), Id(0), i64::MIN)..=(m, Id(u128::MAX), Id(u128::MAX), i64::MAX));
        let mut n = 0;
        let mut ok = false;
        for (_, ty, id, start) in r {
            n += 1;
            if memb.contains(ty) {
                let l = st.get(&(*id, *start));
                if self.at.visible(l) && l.object_ref() == Some(e.id) {
                    ok = true;
                    break;
                }
            }
        }
        self.touch(n);
        ok
    }

    /// Candidate version keys from the most selective index.
    fn candidates(&self, st: &State, pat: &ScanPattern, memb: &Option<HashSet<Id>>) -> Vec<Key> {
        let exact = match pat.ty {
            Some(TyFilter::Exact(t)) => Some(t),
            _ => None,
        };
        let out: Vec<Key> = if let Some(s) = pat.subject {
            let (lo, hi) = exact.map(|t| (t, t)).unwrap_or((Id(0), Id(u128::MAX)));
            st.spo
                .range((s, lo, Id(0), i64::MIN)..=(s, hi, Id(u128::MAX), i64::MAX))
                .map(|r| (r.2, r.3))
                .collect()
        } else if let Some(o) = &pat.object {
            let (lo, hi) = exact.map(|t| (t, t)).unwrap_or((Id(0), Id(u128::MAX)));
            st.ops
                .range(
                    (o.clone(), lo, Id(0), Id(0), i64::MIN)
                        ..=(o.clone(), hi, Id(u128::MAX), Id(u128::MAX), i64::MAX),
                )
                .map(|r| (r.3, r.4))
                .collect()
        } else if let Some(m) = pat.member_of {
            let memb = memb.as_ref().unwrap();
            let mut ks = Vec::new();
            let rows: Vec<_> = st
                .members
                .range((m, Id(0), Id(0), i64::MIN)..=(m, Id(u128::MAX), Id(u128::MAX), i64::MAX))
                .collect();
            self.touch(rows.len());
            let mut seen = HashSet::new();
            for (_, member, row, start) in rows {
                let r = st.get(&(*row, *start));
                let row_counts = *row == *member || (self.at.visible(r) && memb.contains(&r.ty));
                if row_counts && seen.insert(*member) {
                    ks.extend(self.versions_of(st, *member));
                }
            }
            return ks;
        } else if let Some(h) = pat.home {
            let (lo, hi) = exact.map(|t| (t, t)).unwrap_or((Id(0), Id(u128::MAX)));
            st.by_home
                .range((h, lo, Id(0), i64::MIN)..=(h, hi, Id(u128::MAX), i64::MAX))
                .map(|r| (r.2, r.3))
                .collect()
        } else if let Some(t) = exact {
            st.by_type
                .range((t, Id(0), i64::MIN)..=(t, Id(u128::MAX), i64::MAX))
                .map(|r| (r.1, r.2))
                .collect()
        } else if let Some(TyFilter::WithSubtypes(t)) = pat.ty {
            let mut ks = Vec::new();
            for s in self.subtypes(st, t) {
                ks.extend(
                    st.by_type
                        .range((s, Id(0), i64::MIN)..=(s, Id(u128::MAX), i64::MAX))
                        .map(|r| (r.1, r.2)),
                );
            }
            ks
        } else {
            st.by_id.keys().copied().collect()
        };
        self.touch(out.len());
        out
    }
}

impl ReadView for MemView<'_> {
    fn as_of(&self) -> AsOf {
        self.at
    }

    // @tg: implements:: [[openspec:store#Point lookup]]
    fn get(&self, id: Id) -> Option<Element> {
        let st = self.store.state.read().unwrap();
        self.versions_of(&st, id)
            .into_iter()
            .map(|k| st.get(&k))
            .find(|e| self.at.visible(e))
            .cloned()
    }

    // @tg: implements:: [[openspec:store#Pattern scans]]
    // @tg: implements:: [[openspec:store#Logical indexes]]
    fn scan(&self, pat: &ScanPattern) -> Vec<Element> {
        let st = self.store.state.read().unwrap();
        let memb = pat.member_of.map(|_| self.subtypes(&st, p::MEMBERSHIP));
        let subs = match pat.ty {
            Some(TyFilter::WithSubtypes(t)) => Some(self.subtypes(&st, t)),
            _ => None,
        };
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        for k in self.candidates(&st, pat, &memb) {
            if !seen.insert(k) {
                continue;
            }
            let e = st.get(&k);
            if !self.at.visible(e) {
                continue;
            }
            let ok = pat.shape.is_none_or(|s| (s == Shape::Atom) == e.is_atom())
                && pat.home.is_none_or(|h| e.home == h)
                && match pat.ty {
                    None => true,
                    Some(TyFilter::Exact(t)) => e.ty == t,
                    Some(TyFilter::WithSubtypes(_)) => subs.as_ref().unwrap().contains(&e.ty),
                }
                && pat.subject.is_none_or(|s| e.subject() == Some(s))
                && pat.object.as_ref().is_none_or(|o| e.object() == Some(o))
                && pat
                    .member_of
                    .is_none_or(|m| self.member_ok(&st, m, e, memb.as_ref().unwrap()));
            if ok {
                out.push(e.clone());
            }
        }
        out
    }
}

/// Commit the pending delta of `tx` through the kernel (re-exported for convenience).
pub fn commit(tx: MemTx<'_>, checker: &dyn Checker) -> Result<CommitResult, CommitError> {
    kernel::commit(tx, checker)
}
