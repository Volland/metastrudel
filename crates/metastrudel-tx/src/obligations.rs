//! The commit-mode obligations of a delta (`commitObligations` in `lean/Metastrudel/Check/Tx.lean`,
//! ADR 0083): those the FastChecker defers for its affected Contexts, and every live commit-mode
//! obligation whose judging view the delta changes.

use metastrudel_core::check::{FrameView, Obligation};
use metastrudel_core::kernel::{Cand, Present};
use metastrudel_core::query::Codec;
use metastrudel_core::store::CheckError;
use metastrudel_core::{AsOf, Id};
use metastrudel_types::fast::deferred;
use metastrudel_types::rules::{closed_b, closed_contexts, context_obligations};
use metastrudel_types::{Cv, Ps};
use std::collections::{HashMap, HashSet};

/// `liveObligations`: the obligations of the live closed Contexts of `live`, without duplicates.
pub fn live_obligations(live: &Present) -> Vec<Obligation> {
    let s = Ps::new(live);
    let mut seen = HashSet::new();
    closed_contexts(&s)
        .into_iter()
        .filter(|m| closed_b(&s, *m))
        .flat_map(|m| context_obligations(&s, m))
        .filter(|o| seen.insert(o.clone()))
        .collect()
}

/// The live commit-mode obligations after the delta whose Frame the delta changes (the second part
/// of `commitObligations`). A Frame depends on its Context and checking predicate alone, so it is
/// compared once for each such pair.
// @tg: implements:: [[openspec:certified-checking#Commit-mode guarantee is a store invariant]]
pub fn changed_frames(
    c: &Cand,
    codec: &dyn Codec,
    as_of: AsOf,
) -> Result<Vec<Obligation>, CheckError> {
    let mut changed: HashMap<(Id, Id), bool> = HashMap::new();
    let mut out = Vec::new();
    for o in live_obligations(&c.pp)
        .into_iter()
        .filter(Obligation::is_commit)
    {
        let key = (o.ctx, o.pred);
        let differs = match changed.get(&key) {
            Some(d) => *d,
            None => {
                let before = FrameView::build(&c.gg, codec, &o, as_of)?.encoding();
                let after = FrameView::build(&c.pp, codec, &o, as_of)?.encoding();
                changed.insert(key, before != after);
                before != after
            }
        };
        if differs {
            out.push(o);
        }
    }
    Ok(out)
}

/// `commitObligations`: the obligations the FastChecker defers for the candidate, then the live
/// commit-mode obligations whose Frame the delta changes, without duplicates.
// @tg: implements:: [[openspec:certified-checking#Commit-mode guarantee is a store invariant]]
pub fn commit_obligations(
    c: &Cand,
    codec: &dyn Codec,
    as_of: AsOf,
) -> Result<Vec<Obligation>, CheckError> {
    let mut obs = deferred(&Cv::of(c));
    obs.extend(changed_frames(c, codec, as_of)?);
    let mut seen = HashSet::new();
    obs.retain(|o| seen.insert(o.clone()));
    Ok(obs)
}
