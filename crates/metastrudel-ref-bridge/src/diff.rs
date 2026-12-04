//! The differential with compaction, reopen and retain steps
//! (add-persistent-stores 9.1, 9.2, 9.5; design D9). The M0 commit generator
//! of [`crate::gen`] builds commits; between them a case compacts at a commit
//! time seen so far (sometimes past the last commit, which must be refused),
//! reopens the store, and, with `retain`, runs one retention policy run at a
//! clock reading drawn from the commit times plus an offset. Each case is a
//! format 3 request: `metastrudel-ref serve` answers it and the store under
//! test replays it, all 64 scan-pattern combinations at every commit time
//! included, and the two replies must be equal. The generator's own model
//! runs every kernel check on the retained versions after each compaction.
use crate::gen::*;
use metastrudel_core::kernel::{self, live_set};
use metastrudel_core::prelude as p;
use metastrudel_core::*;
use metastrudel_store_conformance::vectors::{self, AsOfSpec, Request, RetainSpec, ScanSpec, Step, Target};

/// What a case exercises, for the run's tally.
#[derive(Default, Debug, Clone)]
pub struct Tally {
    pub cases: usize,
    pub commits: usize,
    pub compactions: usize,
    /// Compactions (and policy runs) that removed versions, per the reference.
    pub removing: usize,
    pub refused: usize,
    pub reopens: usize,
    pub retains: usize,
}

/// One generated case: its format 3 request.
pub struct Case {
    pub request: Request,
}

/// Which maintenance steps a case may hold.
#[derive(Clone, Copy)]
pub struct Steps {
    pub retain: bool,
}

fn compact_model(w: &mut World, horizon: &mut Timestamp, h: Timestamp) -> Result<(), String> {
    if h > kernel::last_tx(&w.g) {
        return Ok(()); // refused: future horizon
    }
    *horizon = (*horizon).max(h);
    let hz = *horizon;
    w.g.retain(|e| kernel::retained(hz, e));
    // every kernel check on the retained versions
    kernel::wf_check(w.hash, &w.g).map_err(|e| format!("retained versions not well-formed after compaction to {h}: {e}"))
}

/// Generate a case from the choices `ch`.
// @tg: implements:: [[openspec:persistence#Differential testing with reopen and compaction]]
pub fn generate(ch: &[u32], steps: Steps) -> Result<Case, String> {
    let mut c = Choices { ch, i: 0 };
    let hash_name = if c.chance(20) { "weak8" } else { "blake3" };
    let mut w = World { g: metastrudel_core::vocab::base(), hash: vectors::hash_named(hash_name).unwrap(), next: 1_000_000, clock: 0 };
    let mut horizon = MIN_TIMESTAMP;
    let mut times: Vec<Timestamp> = Vec::new();
    let mut commits = Vec::new();
    let mut seq = Vec::new();
    let n_commits = 2 + c.next(5);
    for _ in 0..n_commits {
        w.clock = if c.chance(10) { w.clock - 5 } else { w.clock + 100 };
        let mut d = Vec::new();
        let fault = c.chance(20);
        for k in 0..1 + c.next(3) {
            d.extend(action(&mut w, &mut c, fault && k == 0));
        }
        // closed versions are what compaction removes: often retract a data element too
        if c.chance(40) {
            let s = w.live();
            let data: Vec<Id> = w
                .client()
                .iter()
                .filter(|e| e.ty != p::TYPE && e.ty != p::ATTRIBUTE && !s.is_context(e.id) && !e.id.is_hashed())
                .map(|e| e.id)
                .collect();
            if let Some(x) = c.pick(&data) {
                d.push(Op::Retract(x));
            }
        }
        d.truncate(20);
        if live_set(&w.g).len() > 200 {
            d.clear();
        }
        if let Ok((g, r)) = kernel::commit_graph(w.hash, &w.g, &d, w.clock) {
            w.g = g;
            times.push(r.tx);
        }
        seq.push(Step::Commit(commits.len()));
        commits.push((d, w.clock));
        if c.chance(45) && !times.is_empty() {
            let last = kernel::last_tx(&w.g);
            let h = if c.chance(10) {
                last + 1 + c.next(50) as Timestamp
            } else if c.chance(50) {
                last
            } else {
                c.pick(&times).unwrap()
            };
            compact_model(&mut w, &mut horizon, h)?;
            seq.push(Step::Compact(h));
        }
        if c.chance(30) {
            seq.push(Step::Reopen);
        }
        if steps.retain && c.chance(35) && !times.is_empty() {
            let offsets: [Timestamp; 6] = [-50, 0, 30, 250, 5_000, 4_000_000_000];
            let p = RetainSpec {
                now: c.pick(&times).unwrap() + c.pick(&offsets).unwrap(),
                keep_for: c.chance(60).then(|| 1 + c.next(400) as i64),
                keep_commits: c.chance(60).then(|| 1 + c.next(5) as u32),
                max_skew: if c.chance(30) { 1_000 } else { vectors::DEFAULT_MAX_SKEW },
            };
            let mut pg = vectors::PureGraph { g: std::mem::take(&mut w.g), hash: w.hash, horizon };
            pg.retain(&p).expect("the pure kernel runs a policy").map_err(|e| format!("model retain: {e}"))?;
            w.g = pg.g;
            horizon = pg.horizon;
            kernel::wf_check(w.hash, &w.g).map_err(|e| format!("retained versions not well-formed after a policy run: {e}"))?;
            seq.push(Step::Retain(p));
        }
    }
    // all 64 combinations of the six scan constraints as of the last commit,
    // which every step reads, so each commit time is scanned whole while it is
    // the last; and eight of them at every commit time, which later
    // compactions and reopens must leave as they were (or refuse below the horizon)
    let s = w.live();
    let client = w.client();
    let ty = client.iter().find(|e| e.ty == p::TYPE).map(|e| e.id).unwrap_or(p::TYPE);
    let x = client.iter().find(|e| e.is_atom() && e.ty != p::TYPE).map(|e| e.id).unwrap_or(p::ROOT);
    let m = client.iter().find(|e| s.is_context(e.id)).map(|e| e.id).unwrap_or(p::ROOT);
    let mut at: Vec<Option<Timestamp>> = vec![None];
    times.sort_unstable();
    times.dedup();
    at.extend(times.iter().map(|t| Some(*t)));
    let mut scans = Vec::new();
    for tx in at {
        let masks: Vec<u32> = if tx.is_none() { (0..64).collect() } else { vec![0, 1, 4, 8, 16, 32, 12, 63] };
        for mask in masks {
            scans.push(ScanSpec {
                name: format!("p{mask}@{}", tx.map(|t| t.to_string()).unwrap_or("last".into())),
                as_of: AsOfSpec { tx, valid: None },
                pattern: ScanPattern {
                    shape: (mask & 1 != 0).then_some(Shape::Atom),
                    home: (mask & 2 != 0).then_some(p::ROOT),
                    ty: (mask & 4 != 0).then_some(TyFilter::WithSubtypes(ty)),
                    subject: (mask & 8 != 0).then_some(x),
                    object: (mask & 16 != 0).then_some(Term::Ref(x)),
                    member_of: (mask & 32 != 0).then_some(m),
                },
            });
        }
    }
    Ok(Case { request: Request { format: 3, hash: hash_name.into(), commits, steps: seq, scans, ..Request::default() } })
}

/// The failure message of a divergence: the case as a format 3 vector under
/// `regressions/`, ready for `cargo xtask save-vector` (task 9.2).
pub fn divergence(req: &serde_json::Value, lean: &serde_json::Value, got: &serde_json::Value) -> String {
    let vector = serde_json::json!({ "format": 3, "capability": "regressions", "requirement": "generated",
        "scenario": "divergence with reopen and compaction", "request": req, "expected": lean });
    let at = first_difference(lean, got, String::new()).unwrap_or_default();
    format!(
        "the store and metastrudel-ref diverge at {}: the reference has {} and the store {}.\nVECTOR: {vector}",
        at.0, at.1, at.2
    )
}

/// The first path where two replies differ, with the two values there.
pub fn first_difference(a: &serde_json::Value, b: &serde_json::Value, path: String) -> Option<(String, String, String)> {
    use serde_json::Value as J;
    match (a, b) {
        (J::Object(x), J::Object(y)) => {
            let mut keys: Vec<&String> = x.keys().chain(y.keys()).collect();
            keys.sort();
            keys.dedup();
            keys.into_iter().find_map(|k| {
                let p = format!("{path}/{k}");
                match (x.get(k), y.get(k)) {
                    (Some(u), Some(v)) => first_difference(u, v, p),
                    (u, v) => Some((p, format!("{u:?}"), format!("{v:?}"))),
                }
            })
        }
        (J::Array(x), J::Array(y)) if x.len() == y.len() => {
            x.iter().zip(y).enumerate().find_map(|(i, (u, v))| first_difference(u, v, format!("{path}/{i}")))
        }
        _ if a == b => None,
        _ => Some((path, a.to_string().chars().take(300).collect(), b.to_string().chars().take(300).collect())),
    }
}

/// Run one case on the reference and on `target`; tally what it exercised.
pub fn check<T: Target>(case: &Case, target: &mut T, tally: &mut Tally) -> Result<(), String> {
    let req = vectors::request_j(&case.request);
    let t0 = std::time::Instant::now();
    let lean = vectors::normalise(crate::ask(&req));
    let t1 = std::time::Instant::now();
    let got = vectors::normalise(vectors::run_request(target, &case.request));
    if std::env::var_os("DIFF_TIMING").is_some() {
        eprintln!("timing: lean {:?} store {:?} scans {}", t1 - t0, t1.elapsed(), case.request.scans.len());
    }
    if lean != got {
        return Err(divergence(&req, &lean, &got));
    }
    tally.cases += 1;
    for (st, r) in case.request.steps().iter().zip(lean["commits"].as_array().into_iter().flatten()) {
        match st {
            Step::Commit(_) => tally.commits += 1,
            Step::Compact(_) => {
                tally.compactions += 1;
                if r.pointer("/compact/ok/removed").and_then(|n| n.as_u64()).unwrap_or(0) > 0 {
                    tally.removing += 1;
                }
                if r.pointer("/compact/err").is_some() {
                    tally.refused += 1;
                }
            }
            Step::Reopen => tally.reopens += 1,
            Step::Retain(_) => {
                tally.retains += 1;
                if r.pointer("/retain/ok/removed").and_then(|n| n.as_u64()).unwrap_or(0) > 0 {
                    tally.removing += 1;
                }
            }
        }
    }
    Ok(())
}
