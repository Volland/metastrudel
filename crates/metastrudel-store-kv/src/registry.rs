//! The view registry (design D2), as in the in-memory store.

use metastrudel_core::{StoreError, Timestamp};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Condvar, Mutex};

struct Reg {
    open: BTreeMap<Timestamp, usize>,
    horizon: Timestamp,
    pending: Option<Timestamp>,
}

/// Views and history scans register their time before they check the
/// horizon; compaction clamps its horizon by the least registered time.
// @tg: implements:: [[openspec:store#Compaction is clamped by open views]]
// @tg: implements:: [[openspec:store#Opening a view does not race with compaction]]
pub struct Registry {
    reg: Mutex<Reg>,
    done: Condvar,
}

impl Registry {
    pub fn new(horizon: Timestamp) -> Registry {
        Registry { reg: Mutex::new(Reg { open: BTreeMap::new(), horizon, pending: None }), done: Condvar::new() }
    }
    pub fn horizon(&self) -> Timestamp {
        self.reg.lock().unwrap().horizon
    }
    /// No view or history scan is open.
    pub fn idle(&self) -> bool {
        self.reg.lock().unwrap().open.is_empty()
    }
    pub fn register(&self, t: Timestamp) -> Result<(), StoreError> {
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
    pub fn deregister(&self, t: Timestamp) {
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
    pub fn publish(&self, h: Timestamp) {
        let mut g = self.reg.lock().unwrap();
        g.pending = Some(g.horizon.max(h));
    }
    pub fn clamp(&self, h: Timestamp) -> Timestamp {
        let mut g = self.reg.lock().unwrap();
        let m = g.open.keys().next().copied().unwrap_or(h);
        let reached = g.horizon.max(h.min(m));
        g.pending = Some(reached);
        reached
    }
    pub fn finish(&self, reached: Option<Timestamp>) {
        let mut g = self.reg.lock().unwrap();
        if let Some(h) = reached {
            g.horizon = h;
        }
        g.pending = None;
        self.done.notify_all();
    }
}

/// A view's registration and reader slot, released on drop.
pub struct Registration {
    pub reg: Arc<Registry>,
    pub readers: Arc<AtomicU32>,
    pub t: Timestamp,
}

impl Drop for Registration {
    fn drop(&mut self) {
        self.reg.deregister(self.t);
        self.readers.fetch_sub(1, Ordering::SeqCst);
    }
}
