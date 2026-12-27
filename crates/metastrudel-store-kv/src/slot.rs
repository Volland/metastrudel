//! The writer slot (ADR 0026, design D11).

use metastrudel_core::StoreError;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Condvar, Mutex};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
enum SlotState {
    #[default]
    Free,
    /// A write transaction or an explicit compaction.
    Held,
    /// A policy run's batch.
    Policy,
}

/// The one writer slot: free, held by a write transaction or explicit
/// compaction, or held by a policy run. A request meets `WriteBusy` only
/// while a user holds it; while a policy batch holds it, it waits.
#[derive(Default)]
pub struct Slot {
    state: Mutex<SlotState>,
    freed: Condvar,
    waiting: AtomicU32,
}

/// The slot, held until dropped.
pub struct SlotGuard<'a>(&'a Slot);

impl Drop for SlotGuard<'_> {
    fn drop(&mut self) {
        *self.0.state.lock().unwrap() = SlotState::Free;
        self.0.freed.notify_all();
    }
}

impl Slot {
    /// For a write transaction or an explicit compaction.
    // @tg: implements:: [[openspec:persistence#Policy compaction yields to the writer]]
    pub fn acquire(&self) -> Result<SlotGuard<'_>, StoreError> {
        let mut g = self.state.lock().unwrap();
        if *g == SlotState::Policy {
            self.waiting.fetch_add(1, Ordering::SeqCst);
            while *g == SlotState::Policy {
                g = self.freed.wait(g).unwrap();
            }
            self.waiting.fetch_sub(1, Ordering::SeqCst);
        }
        if *g != SlotState::Free {
            return Err(StoreError::WriteBusy);
        }
        *g = SlotState::Held;
        Ok(SlotGuard(self))
    }
    /// For a policy run: only if free, so a run never makes a writer wait at its start.
    pub fn try_policy(&self) -> Option<SlotGuard<'_>> {
        let mut g = self.state.lock().unwrap();
        if *g != SlotState::Free {
            return None;
        }
        *g = SlotState::Policy;
        Some(SlotGuard(self))
    }
    /// Between batches: hand the slot to waiting writers, then take it back
    /// once they are done.
    pub fn hand_over<'a>(&'a self, held: SlotGuard<'a>) -> SlotGuard<'a> {
        if self.waiting.load(Ordering::SeqCst) == 0 {
            return held;
        }
        drop(held);
        let mut g = self.state.lock().unwrap();
        while *g != SlotState::Free || self.waiting.load(Ordering::SeqCst) > 0 {
            g = self.freed.wait_timeout(g, std::time::Duration::from_millis(5)).unwrap().0;
        }
        *g = SlotState::Policy;
        SlotGuard(self)
    }
}
