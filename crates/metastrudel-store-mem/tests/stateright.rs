//! A `stateright` model of the view registry protocol (add-persistent-stores
//! D2, task 5.3), for any interleaving of several views and compactions.
//! Each step is one critical section of `Registry` in `metastrudel-store-mem`:
//! a view registers and checks the horizon in one step, waits while it is
//! below the pending horizon of a running compaction, and is then open until
//! it closes; a compaction (one at a time, under the writer) publishes its
//! pending horizon, clamps it by the least registered time, removes every
//! version that horizon no longer retains, and finishes.
//!
//! The model checks that no open view ever reads past a removal: every view
//! that is open has a time at or above every horizon already removed. It
//! also checks that a view at or above the pending horizon never waits. The
//! broken protocol of task 5.2 (check the horizon, then register in a later
//! step) must yield a counterexample.
use stateright::{Checker, Model, Property};

type T = u8;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum View {
    Idle,
    /// Broken protocol only: checked the horizon, not yet registered.
    Checked,
    Waiting,
    Open,
    Refused,
    Closed,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Comp {
    Idle,
    Published,
    Clamped(T),
    Removed(T),
    Done,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct State {
    views: Vec<View>,
    comps: Vec<Comp>,
    /// Registered view times (a multiset, kept sorted).
    open: Vec<T>,
    horizon: T,
    pending: Option<T>,
    /// The greatest horizon whose versions were removed.
    removed: T,
    /// Some view waited while at or above the pending horizon.
    waited_above: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Action {
    ViewStep(usize),
    CompStep(usize),
}

struct Registry {
    /// The time of each view.
    views: Vec<T>,
    /// The target of each compaction.
    comps: Vec<T>,
    /// Check the horizon before registering (the broken protocol of 5.2).
    broken: bool,
}

fn unregister(open: &mut Vec<T>, t: T) {
    if let Some(i) = open.iter().position(|x| *x == t) {
        open.remove(i);
    }
}

fn register(open: &mut Vec<T>, t: T) {
    open.push(t);
    open.sort();
}

/// After registering: refused below the horizon, waiting below the pending
/// horizon, open otherwise.
fn check(s: &mut State, i: usize, t: T) {
    if t < s.horizon {
        unregister(&mut s.open, t);
        s.views[i] = View::Refused;
    } else if s.pending.is_some_and(|p| t < p) {
        s.views[i] = View::Waiting;
    } else {
        s.views[i] = View::Open;
    }
}

impl Model for Registry {
    type State = State;
    type Action = Action;

    fn init_states(&self) -> Vec<State> {
        vec![State {
            views: vec![View::Idle; self.views.len()],
            comps: vec![Comp::Idle; self.comps.len()],
            open: Vec::new(),
            horizon: 0,
            pending: None,
            removed: 0,
            waited_above: false,
        }]
    }

    fn actions(&self, s: &State, out: &mut Vec<Action>) {
        for (i, v) in s.views.iter().enumerate() {
            let t = self.views[i];
            let ready = match v {
                View::Waiting => s.pending.is_none_or(|p| t >= p),
                View::Refused | View::Closed => false,
                _ => true,
            };
            if ready {
                out.push(Action::ViewStep(i));
            }
        }
        // one compaction at a time: the writer slot
        let running = s.comps.iter().position(|c| !matches!(c, Comp::Idle | Comp::Done));
        for (j, c) in s.comps.iter().enumerate() {
            match running {
                Some(r) if r == j => out.push(Action::CompStep(j)),
                None if *c == Comp::Idle => out.push(Action::CompStep(j)),
                _ => {}
            }
        }
    }

    fn next_state(&self, s: &State, a: Action) -> Option<State> {
        let mut s = s.clone();
        match a {
            Action::ViewStep(i) => {
                let t = self.views[i];
                match s.views[i] {
                    View::Idle if self.broken => {
                        if t < s.horizon {
                            s.views[i] = View::Refused;
                        } else if s.pending.is_some_and(|p| t < p) {
                            // wait, then check again from the start
                        } else {
                            s.views[i] = View::Checked;
                        }
                    }
                    View::Checked => {
                        register(&mut s.open, t);
                        s.views[i] = View::Open;
                    }
                    View::Idle => {
                        register(&mut s.open, t);
                        check(&mut s, i, t);
                        if s.views[i] == View::Waiting && s.pending.is_some_and(|p| t >= p) {
                            s.waited_above = true;
                        }
                    }
                    View::Waiting => check(&mut s, i, t),
                    View::Open => {
                        unregister(&mut s.open, t);
                        s.views[i] = View::Closed;
                    }
                    View::Refused | View::Closed => return None,
                }
            }
            Action::CompStep(j) => {
                let h = self.comps[j];
                s.comps[j] = match s.comps[j] {
                    Comp::Idle => {
                        s.pending = Some(s.horizon.max(h));
                        Comp::Published
                    }
                    Comp::Published => {
                        let m = s.open.first().copied().unwrap_or(h);
                        let reached = s.horizon.max(h.min(m));
                        s.pending = Some(reached);
                        Comp::Clamped(reached)
                    }
                    Comp::Clamped(r) => {
                        s.removed = s.removed.max(r);
                        Comp::Removed(r)
                    }
                    Comp::Removed(r) => {
                        s.horizon = s.horizon.max(r);
                        s.pending = None;
                        Comp::Done
                    }
                    Comp::Done => return None,
                };
            }
        }
        Some(s)
    }

    fn properties(&self) -> Vec<Property<Self>> {
        vec![
            Property::always("no open view loses a version", |m: &Registry, s: &State| {
                s.views.iter().enumerate().all(|(i, v)| *v != View::Open || m.views[i] >= s.removed)
            }),
            Property::always("a view above the pending horizon does not wait", |_: &Registry, s: &State| !s.waited_above),
        ]
    }
}

/// Every placement of three views and two compactions over times 1 to 4.
fn instances() -> Vec<(Vec<T>, Vec<T>)> {
    let mut v = Vec::new();
    for a in 1..=4 {
        for b in a..=4 {
            for c in b..=4 {
                for h1 in 1..=4 {
                    for h2 in h1..=4 {
                        v.push((vec![a, b, c], vec![h1, h2]));
                    }
                }
            }
        }
    }
    v
}

// @tg: verifies:: [[openspec:store#Opening a view does not race with compaction#View above the pending horizon does not wait]] {level: integration}
#[test]
fn registry_protocol_keeps_open_views_whole() {
    for (views, comps) in instances() {
        let m = Registry { views: views.clone(), comps: comps.clone(), broken: false };
        let c = m.checker().spawn_bfs().join();
        c.assert_properties();
        assert!(c.unique_state_count() > 1, "{views:?} {comps:?}");
    }
}

#[test]
fn broken_protocol_yields_a_counterexample() {
    let found = instances().into_iter().any(|(views, comps)| {
        let m = Registry { views, comps, broken: true };
        m.checker().spawn_bfs().join().discovery("no open view loses a version").is_some()
    });
    assert!(found, "checking the horizon before registering must lose a version");
}
