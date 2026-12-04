//! The view bound of `Reasoner::solve` (add-reasoning design D5): lean-elpi's
//! host predicates read the view from a Lean worker thread, so the views a
//! solve is given are `ReadView + Sync`. This file compiles only if the
//! in-memory store's view and the kernel's post-delta view meet the bound.

use metastrudel_core::reason::{BudgetMeter, CancelToken};
use metastrudel_core::{PostDeltaView, ReadView};
use metastrudel_store_mem::MemView;

fn read_view_sync<T: ReadView + Sync + ?Sized>() {}

#[test]
fn mem_view_and_post_delta_view_are_sync_read_views() {
    read_view_sync::<MemView<'static>>();
    read_view_sync::<PostDeltaView<'static>>();
    // the meter and the token are shared with nested solves across threads
    fn send_sync<T: Send + Sync>() {}
    send_sync::<BudgetMeter>();
    send_sync::<CancelToken>();
}
