//! The FastChecker (`lean/Metastrudel/FastCheck.lean`, add-typing design D5,
//! D7, D8): `judged`, `fast_check`, `full_check`, `fast_check_after`
//! ([[tg.md/adr/0080-checker-lifetime-per-store]]), `deferred`, and
//! [`FastChecker`], the core `Checker` named `fast`.

use crate::affected::{
    affected, affected_in, affected_in_14, order_touched, ref_touched, touched, Cv,
};
use crate::cache::{Pending, RuleCache};
use crate::rules::{
    closed_b, closed_contexts, context_obligations, context_violations, is_signature_b,
    refinement_violations, sig_violations, signatures,
};
use crate::sig::{Policy, Ps};
use crate::typed::{holds_all, ExtMode, Obligation};
use metastrudel_core::kernel::{sort_ids, sort_violations, Cand, Delta, Present, Violation};
use metastrudel_core::store::{Checker, CommitNotice, PostDeltaView, Reads};
use metastrudel_core::{Id, Term, Value};
use std::cell::RefCell;
use std::sync::Mutex;

/// The name of the FastChecker, as commits record it.
pub const FAST: &str = "fast";

/// `judged`: the violations of `m` in `s`: its Context violations if it is
/// closed, and its Signature violations if it is a Signature.
pub fn judged(s: &Ps, m: Id) -> Vec<Violation> {
    let mut v = if closed_b(s, m) {
        context_violations(&holds_all, s, m)
    } else {
        Vec::new()
    };
    if is_signature_b(s, m) {
        v.extend(sig_violations(s, m));
    }
    v
}

fn fast_check_on(c: &Cv, aff: &[Id]) -> Vec<Violation> {
    let mut v: Vec<Violation> = aff.iter().flat_map(|m| judged(&c.p, *m)).collect();
    if ref_touched(c) {
        v.extend(refinement_violations(&c.p));
    }
    sort_violations(v)
}

// @tg: implements:: [[openspec:typing#FastChecker verdict]]
// @tg: implements:: [[openspec:typing#Typing violations]]
// @tg: implements:: [[openspec:typing#Closing and opening a context]]
/// `fastCheck`: the affected Contexts and Signatures, and the refinements
/// when the candidate touches them.
pub fn fast_check(c: &Cv) -> Vec<Violation> {
    fast_check_on(c, &affected(c))
}

/// `fullCheckS`: every closed Context, Signature and refinement of a present set.
pub fn full_check_s(s: &Ps) -> Vec<Violation> {
    let mut v: Vec<Violation> = closed_contexts(s)
        .into_iter()
        .chain(signatures(s))
        .flat_map(|m| judged(s, m))
        .collect();
    v.extend(refinement_violations(s));
    sort_violations(v)
}

// @tg: implements:: [[openspec:typing#Reachable graphs are typed-well-formed]]
/// `fullCheck`: a full `TypedWF` check of the live set after the delta.
pub fn full_check(c: &Cv) -> Vec<Violation> {
    full_check_s(&c.p)
}

// @tg: implements:: [[openspec:typing#Full check after another checker's commit]]
/// `fastCheckAfter`: the affected set is enough only after a commit made by
/// the FastChecker (ADR 0080).
pub fn fast_check_after(last: Option<&str>, c: &Cv) -> Vec<Violation> {
    fast_check_after_own(&[FAST], last, c)
}

/// `fastCheckAfter` for a FastChecker composed into a checker that records itself under another name
/// (`own` lists the names whose commits ran this FastChecker).
pub fn fast_check_after_own(own: &[&str], last: Option<&str>, c: &Cv) -> Vec<Violation> {
    if last.is_some_and(|l| own.contains(&l)) {
        fast_check(c)
    } else {
        full_check(c)
    }
}

/// One integer of a sort key: Lean compares `List Int`, whose entries here are
/// either negative (an `i128` Value field) or naturals up to 2^128 (ids).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum KInt {
    Neg(i128),
    Nat(u128),
}

fn ki(x: i128) -> KInt {
    if x < 0 {
        KInt::Neg(x)
    } else {
        KInt::Nat(x as u128)
    }
}

/// `bytesK`.
fn bytes_k(b: &[u8]) -> Vec<KInt> {
    let mut v = vec![KInt::Nat(b.len() as u128)];
    v.extend(b.iter().map(|x| KInt::Nat(*x as u128)));
    v
}

/// `termK`: the sort key of a Term.
pub fn term_k(t: &Term) -> Vec<KInt> {
    match t {
        Term::Ref(i) => vec![KInt::Nat(0), KInt::Nat(i.0)],
        Term::Val(v) => {
            let mut k = vec![KInt::Nat(1)];
            k.extend(match v {
                Value::Bool(b) => vec![KInt::Nat(0), KInt::Nat(*b as u128)],
                Value::Int(i) => vec![KInt::Nat(1), ki(*i as i128)],
                Value::Dec(d) => vec![KInt::Nat(2), ki(d.mantissa), KInt::Nat(d.scale as u128)],
                Value::Str(s) => [vec![KInt::Nat(3)], bytes_k(s.as_bytes())].concat(),
                Value::Bytes(b) => [vec![KInt::Nat(4)], bytes_k(b)].concat(),
                Value::Time(t) => vec![KInt::Nat(5), ki(*t as i128)],
                Value::Duration(d) => vec![KInt::Nat(6), ki(*d as i128)],
                Value::Iri(s) => [vec![KInt::Nat(7)], bytes_k(s.as_bytes())].concat(),
            });
            k
        }
    }
}

/// `Obligation.key`: its fields in order.
pub fn obligation_key(o: &Obligation) -> Vec<KInt> {
    let (tag, budget) = match o.mode {
        ExtMode::Commit(b) => (0, b),
        ExtMode::Offline(b) => (1, b),
    };
    let mut k = vec![
        KInt::Nat(o.pred.0),
        KInt::Nat(tag),
        KInt::Nat(budget),
        KInt::Nat(o.ctx.0),
        KInt::Nat(o.carrier.0),
        KInt::Nat(o.refined.0),
    ];
    k.extend(term_k(&o.subject));
    k
}

// @tg: implements:: [[openspec:typing#External refinements without an ElpiChecker]]
/// `deferred`: the External Obligations the typing of the affected closed
/// Contexts met while `fast_check` judged them, sorted and without duplicates.
pub fn deferred(c: &Cv) -> Vec<Obligation> {
    let mut v: Vec<Obligation> = affected(c)
        .into_iter()
        .filter(|m| closed_b(&c.p, *m))
        .flat_map(|m| context_obligations(&c.p, m))
        .collect();
    v.sort_by_cached_key(obligation_key);
    v.dedup();
    v
}

/* ---------- the Checker ---------- */

// @tg: implements:: [[openspec:typing#FastChecker in Rust]]
// @tg: implements:: [[decisions#FastChecker crate]]
/// The FastChecker: the core `Checker` named `fast` (design D7). It judges the
/// affected set after a commit of its own and the whole graph otherwise
/// (ADR 0080), and keeps a rule-table cache (design D9) unless built with
/// [`FastChecker::without_cache`].
pub struct FastChecker {
    cache: Option<Mutex<RuleCache>>,
    /// The checker names whose commits ran this FastChecker: its own, and the composed checker's.
    own: Vec<&'static str>,
}

impl Default for FastChecker {
    fn default() -> Self {
        FastChecker::new()
    }
}

impl FastChecker {
    /// A FastChecker with an empty rule-table cache.
    pub fn new() -> FastChecker {
        FastChecker {
            cache: Some(Mutex::new(RuleCache::default())),
            own: vec![FAST],
        }
    }

    /// A FastChecker composed into the checker `name` (`metastrudel-tx`'s `tx`): a commit that checker
    /// recorded ran this FastChecker, so the affected set is enough after it (ADR 0080).
    pub fn within(name: &'static str) -> FastChecker {
        let mut f = FastChecker::new();
        f.own.push(name);
        f
    }

    /// A FastChecker that keeps no cache (its verdicts equal the cached one's).
    pub fn without_cache() -> FastChecker {
        FastChecker {
            cache: None,
            own: vec![FAST],
        }
    }

    /// What the cache holds now, for tests; `None` without a cache.
    pub fn cache_info(&self) -> Option<crate::cache::CacheInfo> {
        self.cache
            .as_ref()
            .map(|c| c.lock().unwrap_or_else(|e| e.into_inner()).info())
    }

    /// `fastCheckAfter` on a candidate, through the cache.
    fn check_cached(&self, cache: &mut RuleCache, view: &PostDeltaView<'_>) -> Vec<Violation> {
        let cand: &Cand = view.candidate();
        let store = view.store_id();
        let base = view.last_commit();
        cache.begin(store, base);
        if !view.last_checker().is_some_and(|l| self.own.contains(&l)) {
            cache.clear();
            cache.pending = Some(Pending {
                store,
                base,
                affected: None,
                order_touched: true,
            });
            return full_check(&Cv::of(cand));
        }
        let cell = RefCell::new(std::mem::take(cache));
        let out = {
            let c = Cv {
                n: &cand.n,
                c: &cand.c,
                g: Ps::with_cache(&cand.gg, &cell, Policy::Exact),
                p: Ps::with_cache(&cand.pp, &cell, Policy::Off),
            };
            let aff = affected_cached(&c);
            let ord = order_touched(&c);
            c.p.set_policy(Policy::Except {
                skip: aff.iter().copied().collect(),
                order: !ord,
            });
            let vs = fast_check_on(&c, &aff);
            (vs, aff, ord)
        };
        *cache = cell.into_inner();
        let (vs, aff, ord) = out;
        cache.pending = Some(Pending {
            store,
            base,
            affected: Some(aff),
            order_touched: ord,
        });
        vs
    }
}

/// `affected`, with clause 5 read after clauses 1–4 (the same set).
fn affected_cached(c: &Cv) -> Vec<Id> {
    let t = touched(c);
    let mut v = affected_in(&t, &c.g);
    v.extend(affected_in_14(&t, &c.p));
    v.extend(crate::affected::clause5(&t, &c.p));
    sort_ids(v)
}

impl Checker for FastChecker {
    fn name(&self) -> &str {
        FAST
    }

    fn check_delta(&self, view: &PostDeltaView<'_>, _delta: &Delta) -> Vec<Violation> {
        match &self.cache {
            None => fast_check_after_own(&self.own, view.last_checker(), &Cv::of(view.candidate())),
            Some(m) => {
                let mut cache = m.lock().unwrap_or_else(|e| e.into_inner());
                self.check_cached(&mut cache, view)
            }
        }
    }

    /// After a commit of its own it judges the affected closed Contexts and
    /// Signatures, and the refinements if the delta touches them. The Contexts
    /// need their Members; the other two are read as a whole.
    // @tg: implements:: [[decisions#A commit reads what its delta reaches]]
    fn reads(&self, view: &PostDeltaView<'_>) -> Reads {
        if !view.last_checker().is_some_and(|l| self.own.contains(&l)) {
            return Reads::Whole;
        }
        let c = Cv::of(view.candidate());
        if ref_touched(&c) {
            return Reads::Whole;
        }
        let aff = affected(&c);
        if aff.iter().any(|m| is_signature_b(&c.g, *m) || is_signature_b(&c.p, *m)) {
            return Reads::Whole;
        }
        let closed: Vec<Id> = aff.into_iter().filter(|m| closed_b(&c.p, *m)).collect();
        if closed.is_empty() {
            Reads::Nearby
        } else {
            Reads::Contexts(closed)
        }
    }

    // @tg: implements:: [[openspec:typing#Rule table cache]]
    fn committed(&self, notice: &CommitNotice) {
        if let Some(m) = &self.cache {
            m.lock()
                .unwrap_or_else(|e| e.into_inner())
                .committed(notice);
        }
    }
}

/// The typing violations of a present set (`allTypingViolations holdsAll`).
pub fn typing_violations(s: &Present) -> Vec<Violation> {
    full_check_s(&Ps::new(s))
}
