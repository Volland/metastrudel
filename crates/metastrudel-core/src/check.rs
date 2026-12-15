//! Checking of External predicates (add-certified-checking, design D1 to D3), mirroring
//! `lean/Metastrudel/Check/External.lean` and `Check/Frame.lean`: the [`Mode`] of an External
//! predicate, the [`Obligation`] a typing judgment defers, the [`Outcome`] of judging one, the
//! [`CheckReport`] and [`CheckError`] of a judgment run, and the [`FrameView`], the judging view
//! of an obligation, which is all a checking predicate reads (ADR 0062).
//!
//! The `chk:` id table (`CHK_*` in [`crate::vocab`]) is generated from
//! `testvectors/v1/chk-vocabulary.json` by `build.rs`.

use crate::codec;
use crate::identity::blake3;
use crate::kernel::{self, Layer, Present, Rule, Source, TxRuleId, Violation};
use crate::query::Codec;
use crate::reason::rulebase::{rule_base, CollectFailure};
use crate::reason::Goal;
use crate::store::{IndexKey, ReadView, Stats, StoreError};
use crate::types::{AsOf, Element, Id, Interval, ScanPattern, Term, Value};
use std::collections::HashSet;

/* ---------- modes (design D1) ---------- */

/// The mode of an External predicate, with its fuel budget N (ADR 0064): `commit N` is judged at
/// commit, `offline N` after it.
// @tg: implements:: [[openspec:certified-checking#External predicate mode]]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Mode {
    Commit(u128),
    Offline(u128),
}

/// The largest fuel budget of a commit-mode External predicate.
pub const MAX_COMMIT_FUEL: u128 = 10_000_000;
/// The largest fuel budget of an offline-mode External predicate.
pub const MAX_OFFLINE_FUEL: u128 = 1_000_000_000;
/// The aggregate cap on the budgets of one commit's commit-mode obligations (ADR 0088).
pub const MAX_COMMIT_STEPS: u128 = 50_000_000;

/// `N := [1-9][0-9]*`: decimal digits, no sign, no leading zero (so `N ≥ 1`); a number too large
/// for `u128` is above every maximum.
fn parse_fuel(b: &str) -> Option<u128> {
    if b.is_empty() || !b.bytes().all(|c| c.is_ascii_digit()) || b.starts_with('0') {
        None
    } else {
        b.parse().ok().or(Some(u128::MAX))
    }
}

/// `parseMode`: `commit N` with `1 ≤ N ≤ 10,000,000`, or `offline N` with `1 ≤ N ≤ 1,000,000,000`;
/// one ASCII space, a case-sensitive keyword, nothing else.
pub fn parse_mode(v: &Value) -> Option<Mode> {
    let Value::Str(b) = v else { return None };
    if let Some(n) = b.strip_prefix("commit ") {
        parse_fuel(n).filter(|n| *n <= MAX_COMMIT_FUEL).map(Mode::Commit)
    } else if let Some(n) = b.strip_prefix("offline ") {
        parse_fuel(n).filter(|n| *n <= MAX_OFFLINE_FUEL).map(Mode::Offline)
    } else {
        None
    }
}

/* ---------- obligations and outcomes (design D2) ---------- */

/// One need for a subject to meet an External predicate: identified by its checking predicate,
/// mode, Context, carrier (the Element whose typing raised it), subject and refined type.
// @tg: implements:: [[openspec:certified-checking#Obligation identity]]
// @tg: implements:: [[openspec:certified-checking#External obligations]]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Obligation {
    pub pred: Id,
    pub mode: Mode,
    pub ctx: Id,
    pub carrier: Id,
    pub subject: Term,
    pub refined: Id,
}

impl Obligation {
    /// Whether the obligation is judged at commit.
    pub fn is_commit(&self) -> bool {
        matches!(self.mode, Mode::Commit(_))
    }
    /// The fuel budget N of its mode.
    pub fn budget(&self) -> u128 {
        match self.mode {
            Mode::Commit(n) | Mode::Offline(n) => n,
        }
    }
}

/// What a judge answers for one obligation.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Outcome {
    Holds,
    Fails,
    Budget,
    Error,
}

/// An obligation judged at commit, with its outcome and the steps it used (design D2).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Judged {
    pub obligation: Obligation,
    pub outcome: Outcome,
    pub steps: u64,
}

/// What a run of the ElpiChecker returns: the violations (a normalised set) and, for every
/// commit-mode obligation judged, its outcome and steps used.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct CheckReport {
    pub violations: Vec<Violation>,
    pub judged: Vec<Judged>,
}

/// An infrastructure fault of a judgment run (ADR 0084) is the store's [`CheckError`]: a store fault
/// while the checking predicate read the view is `Store`; a reasoning error `host` or `runtime`, a
/// missing worker or compiled object, or a solve that ended in a way its configuration cannot
/// produce (`truncated`, `cancelled`) is `Internal`. It is not an outcome and never a violation: a
/// commit that meets one fails with it and writes nothing, and an offline judgment records no Verdict.
pub use crate::store::CheckError;

/// `obViolation`: the violation of one obligation, source `checker("elpi")`, naming the carrier,
/// then the refined type and the checking predicate sorted by id, with its Context.
// @tg: implements:: [[openspec:certified-checking#Checking violation granularity]]
pub fn ob_violation(rule: TxRuleId, o: &Obligation) -> Violation {
    let mut related = [o.refined, o.pred];
    related.sort();
    let mut elements = vec![o.carrier];
    elements.extend(related);
    Violation {
        source: Source::Checker("elpi".to_string()),
        rule: Rule::Tx(rule),
        elements,
        context: Some(o.ctx),
    }
}

/* ---------- the judging view (design D3) ---------- */

/// The live view of a graph as a [`ReadView`]: the whole of a [`Present`].
pub struct LiveView<'a> {
    live: &'a Present,
    as_of: AsOf,
}

impl<'a> LiveView<'a> {
    pub fn new(live: &'a Present, as_of: AsOf) -> LiveView<'a> {
        LiveView { live, as_of }
    }
}

impl Stats for LiveView<'_> {
    fn versions(&self) -> u64 {
        self.live.elems.len() as u64
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        self.live.elems.iter().filter(|e| kernel::matches(self.live, p, e)).count() as u64
    }
    fn distinct(&self, key: IndexKey) -> u64 {
        distinct_keys(&self.live.elems, key)
    }
}

impl ReadView for LiveView<'_> {
    fn as_of(&self) -> AsOf {
        self.as_of
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self.live.find(id).cloned())
    }
    fn scan<'a>(&'a self, pattern: &ScanPattern) -> crate::store::Scan<'a> {
        let pattern = pattern.clone();
        Box::new(self.live.elems.iter().filter(move |e| kernel::matches(self.live, &pattern, e)).cloned().map(Ok))
    }
}

fn distinct_keys(elems: &[Element], key: IndexKey) -> u64 {
    let mut ks: HashSet<Term> = HashSet::new();
    for e in elems {
        match key {
            IndexKey::Id => {
                ks.insert(Term::Ref(e.id));
            }
            IndexKey::Subject => {
                if let Some(x) = e.subject() {
                    ks.insert(Term::Ref(x));
                }
            }
            IndexKey::Object => {
                if let Some(o) = e.object() {
                    ks.insert(o.clone());
                }
            }
            IndexKey::Home | IndexKey::Member => {
                ks.insert(Term::Ref(e.home));
            }
            IndexKey::Type => {
                ks.insert(Term::Ref(e.ty));
            }
        }
    }
    (ks.len() as u64).max(1)
}

/// The transaction interval every Element of a Frame is encoded with (`frameTx` in Lean).
const FRAME_TX: Interval = Interval { start: 0, end: None };

/// The judging view of an obligation in Context M: the Meta and Schema Layers, the Members of M,
/// the Links whose subject is M or, transitively, such a Link, and the Members of the home of
/// every predicate the checking predicate's rule base reaches (ADR 0062). It is a [`ReadView`]
/// whose every scan, in every scope including All, answers from these Elements only.
// @tg: implements:: [[openspec:certified-checking#Judging view]]
// @tg: implements:: [[openspec:certified-checking#Checking predicates read only the judging view]]
pub struct FrameView {
    frame: Present,
    as_of: AsOf,
}

impl FrameView {
    /// The judging view of `o` among the live Elements `live`, read as of `as_of`. `codec`
    /// collects the rule base of the checking predicate; a rule base that does not decode
    /// contributes the predicate's own home only (the solve it belongs to then ends `error`).
    pub fn build(live: &Present, codec: &dyn Codec, o: &Obligation, as_of: AsOf) -> Result<FrameView, CheckError> {
        let homes = rule_homes(live, codec, o.pred, as_of)?;
        let mut elems: Vec<Element> = live
            .elems
            .iter()
            .filter(|e| {
                matches!(kernel::layer(live, e), Some(Layer::Meta | Layer::Schema))
                    || kernel::member(live, o.ctx, e.id)
                    || link_on(live, o.ctx, e)
                    || homes.iter().any(|h| kernel::member(live, *h, e.id))
            })
            .cloned()
            .collect();
        elems.sort_by_key(|e| e.id);
        Ok(FrameView { frame: Present::new(elems), as_of })
    }

    /// The Elements of the Frame, sorted by id.
    pub fn elements(&self) -> &[Element] {
        &self.frame.elems
    }

    /// The canonical encoding of the Frame: each Element's storage bytes with its transaction
    /// interval `[0, ∞)`, in id order (`encodeFrame` in Lean).
    pub fn encoding(&self) -> Vec<u8> {
        self.frame
            .elems
            .iter()
            .flat_map(|e| codec::encode(&Element { tx: FRAME_TX, ..e.clone() }))
            .collect()
    }

    /// The frame digest: the identity hash of the canonical encoding, so it does not read a
    /// transaction time (ADR 0070).
    // @tg: implements:: [[openspec:certified-checking#Frame digest]]
    pub fn digest(&self) -> Vec<u8> {
        blake3(&self.encoding())
    }
}

/// Whether `e` is a Link whose subject is `m` or, transitively, a Link on `m` (`linkOnB`).
fn link_on(live: &Present, m: Id, e: &Element) -> bool {
    let mut cur = e;
    for _ in 0..=live.len() {
        match &cur.link {
            None => return false,
            Some((s, _)) => {
                if *s == m {
                    return true;
                }
                match live.find(*s) {
                    Some(se) => cur = se,
                    None => return false,
                }
            }
        }
    }
    false
}

/// The homes of the predicates the rule base of `p` reaches: `p`'s own home and the home of every
/// collected clause (`ruleHomes`).
fn rule_homes(live: &Present, codec: &dyn Codec, p: Id, as_of: AsOf) -> Result<Vec<Id>, CheckError> {
    let mut homes: Vec<Id> = live.find(p).map(|e| e.home).into_iter().collect();
    let view = LiveView { live, as_of };
    let goal = Goal { pred: p, args: vec![] }.clause();
    match rule_base(&view, codec, goal) {
        Ok(rb) => homes.extend(rb.clauses.iter().map(|c| c.home)),
        Err(CollectFailure::Error(_)) => {}
        Err(CollectFailure::Failed(e)) => return Err(CheckError::Store(e)),
    }
    let mut seen = HashSet::new();
    homes.retain(|h| seen.insert(*h));
    Ok(homes)
}

impl Stats for FrameView {
    fn versions(&self) -> u64 {
        self.frame.elems.len() as u64
    }
    fn estimate(&self, p: &ScanPattern) -> u64 {
        self.frame.elems.iter().filter(|e| kernel::matches(&self.frame, p, e)).count() as u64
    }
    fn distinct(&self, key: IndexKey) -> u64 {
        distinct_keys(&self.frame.elems, key)
    }
}

impl ReadView for FrameView {
    fn as_of(&self) -> AsOf {
        self.as_of
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self.frame.find(id).cloned())
    }
    fn scan<'a>(&'a self, pattern: &ScanPattern) -> crate::store::Scan<'a> {
        let pattern = pattern.clone();
        Box::new(self.frame.elems.iter().filter(move |e| kernel::matches(&self.frame, &pattern, e)).cloned().map(Ok))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::identity::blake3 as h;
    use crate::kernel::{commit_graph, Op};
    use crate::prelude as p;
    use crate::query::{CodecFailure, Hints, Local, NameEntry, Program, QueryGraph};
    use crate::types::{Interval, NewElement, Shape, TyFilter};

    fn str_(s: &str) -> Value {
        Value::str(s)
    }

    // @tg: verifies:: [[openspec:certified-checking#External predicate mode#Budget above the maximum]] {level: unit}
    // @tg: verifies:: [[openspec:certified-checking#External predicate mode#Offline mode carries its limit]] {level: unit}
    // @tg: verifies:: [[openspec:certified-checking#External predicate mode#Malformed mode text]] {level: unit}
    #[test]
    fn parse_mode_reads_the_grammar_of_design_d1() {
        let m = |s: &str| parse_mode(&str_(s));
        assert_eq!(m("commit 1000"), Some(Mode::Commit(1000)));
        assert_eq!(m("offline 1000000"), Some(Mode::Offline(1_000_000)));
        assert_eq!(m("commit 10000000"), Some(Mode::Commit(MAX_COMMIT_FUEL)));
        assert_eq!(m("commit 10000001"), None, "above the commit maximum");
        assert_eq!(m("offline 1000000000"), Some(Mode::Offline(MAX_OFFLINE_FUEL)));
        assert_eq!(m("offline 1000000001"), None);
        assert_eq!(m("offline"), None, "bare, no limit");
        assert_eq!(m("commit"), None);
        assert_eq!(m("commit 01000"), None, "leading zero");
        assert_eq!(m("commit 0"), None);
        assert_eq!(m("Commit 1000"), None, "case-sensitive");
        assert_eq!(m("commit  1000"), None, "exactly one space");
        assert_eq!(m("commit 1000 "), None, "no trailing space");
        assert_eq!(m("commit +5"), None);
        assert_eq!(m("commit -5"), None);
        assert_eq!(m("commit 5x"), None);
        assert_eq!(m("commit 99999999999999999999999999999999999999999"), None, "beyond u128");
        assert_eq!(m("later 5"), None);
        assert_eq!(parse_mode(&Value::Int(5)), None);
    }

    #[test]
    fn ob_violation_names_carrier_then_sorted_refined_and_predicate() {
        let o = Obligation {
            pred: Id(2007),
            mode: Mode::Commit(100),
            ctx: Id(3000),
            carrier: Id(7),
            subject: Term::Ref(Id(7)),
            refined: Id(2001),
        };
        let v = ob_violation(TxRuleId::ExternalFails, &o);
        assert_eq!(v.rule.name(), "external-fails");
        assert_eq!(v.source, Source::Checker("elpi".into()));
        assert_eq!(v.elements, vec![Id(7), Id(2001), Id(2007)]);
        assert_eq!(v.context, Some(Id(3000)));
        assert_eq!(Rule::Tx(TxRuleId::LedgerScope).index(), 20 + 10 + 7);
    }

    /// A codec of a store with no stored clause.
    struct NoRules;
    impl Codec for NoRules {
        fn parse(&self, _: &str, _: &[NameEntry], _: Id) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
            unimplemented!()
        }
        fn print(&self, _: &Program, _: &[NameEntry], _: Id, _: &[Local], _: &[Option<String>]) -> Result<String, CodecFailure> {
            unimplemented!()
        }
        fn encode(&self, _: Id, _: &Program, _: &[Local]) -> Result<Vec<NewElement>, CodecFailure> {
            unimplemented!()
        }
        fn decode(&self, _: &QueryGraph) -> Result<(Program, Vec<Local>), CodecFailure> {
            unimplemented!()
        }
        fn clauses_of(&self, _: Id, _: Id, _: &[Element]) -> Result<Vec<crate::query::Clause>, CodecFailure> {
            Ok(vec![])
        }
        fn clause_heads(&self, _: Id, _: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure> {
            Ok(vec![])
        }
        fn retract_program(&self, _: Id, _: Id, _: &[Element]) -> Result<crate::kernel::Delta, CodecFailure> {
            unimplemented!()
        }
    }

    fn atom(id: u128, home: Id, ty: Id) -> Op {
        Op::Assert(NewElement { id: Id(id), home, ty, link: None, valid: None })
    }
    fn link(id: u128, home: Id, ty: Id, s: Id, o: Term) -> Op {
        Op::Assert(NewElement { id: Id(id), home, ty, link: Some((s, o)), valid: None })
    }

    const TEAM42: Id = Id(80_001);
    const TEAM7: Id = Id(80_002);
    const PERSON: Id = Id(80_004);
    const ALICE: Id = Id(80_010);
    const BOB: Id = Id(80_011);
    const PRED: Id = Id(80_020);
    const OUTSIDER_HOME: Id = Id(80_030);

    /// alice is a Member of team42, bob only of team7, the predicate is an Atom of another home.
    fn live() -> Present {
        let ops = vec![
            atom(PERSON.0, p::ROOT, p::TYPE),
            atom(TEAM42.0, p::ROOT, p::CONTEXT),
            atom(TEAM7.0, p::ROOT, p::CONTEXT),
            atom(OUTSIDER_HOME.0, p::ROOT, p::CONTEXT),
            atom(ALICE.0, TEAM42, PERSON),
            atom(BOB.0, TEAM7, PERSON),
            atom(PRED.0, OUTSIDER_HOME, p::TYPE),
            link(80_040, TEAM42, p::MEMBERSHIP, TEAM42, Term::Ref(ALICE)),
        ];
        let (g, _) = commit_graph(h, &crate::vocab::base(), &ops, 100).expect("fixture commits");
        Present::new(kernel::view(&g, AsOf::Now))
    }

    fn ob() -> Obligation {
        Obligation { pred: PRED, mode: Mode::Commit(100), ctx: TEAM42, carrier: ALICE, subject: Term::Ref(ALICE), refined: PERSON }
    }

    // @tg: verifies:: [[openspec:certified-checking#Checking predicates read only the judging view#Scope All is clipped]] {level: unit}
    #[test]
    fn scan_all_is_clipped_to_the_frame() {
        let live = live();
        let f = FrameView::build(&live, &NoRules, &ob(), AsOf::Tx(100)).unwrap();
        let persons = |scope: Option<Id>| -> Vec<Id> {
            let mut v: Vec<Id> = f
                .scan_all(&ScanPattern {
                    shape: Some(Shape::Atom),
                    ty: Some(TyFilter::Exact(PERSON)),
                    member_of: scope,
                    ..Default::default()
                })
                .unwrap()
                .iter()
                .map(|e| e.id)
                .collect();
            v.sort();
            v
        };
        // scope All: alice, not bob (bob is a Member of team7, which the Frame does not read)
        assert_eq!(persons(None), vec![ALICE]);
        // scope team42: alice
        assert_eq!(persons(Some(TEAM42)), vec![ALICE]);
        // scope team7: nobody, although bob is a Member of team7 in the store
        assert_eq!(persons(Some(TEAM7)), Vec::<Id>::new());
        assert!(f.get(BOB).unwrap().is_none());
        assert!(f.get(ALICE).unwrap().is_some());
    }

    // @tg: verifies:: [[openspec:certified-checking#Judging view#Bindings are visible]] {level: unit}
    #[test]
    fn the_frame_holds_the_prelude_the_schema_and_the_members_of_the_context() {
        let live = live();
        let f = FrameView::build(&live, &NoRules, &ob(), AsOf::Tx(100)).unwrap();
        let ids: Vec<u128> = f.elements().iter().map(|e| e.id.0).collect();
        assert!(ids.windows(2).all(|w| w[0] < w[1]), "sorted by id, no duplicate");
        assert!(ids.contains(&1) && ids.contains(&34), "the Meta layer is in every Frame");
        assert!(ids.contains(&PERSON.0), "a Schema Atom is in every Frame");
        assert!(ids.contains(&ALICE.0) && ids.contains(&80_040), "the Member and its Membership Link");
        assert!(!ids.contains(&BOB.0), "a Data Atom of another Context is not");
        assert!(ids.contains(&PRED.0), "the home of the checking predicate is read, here an Atom of the Schema");
    }

    // @tg: verifies:: [[openspec:certified-checking#Frame digest#Digest ignores transaction times]] {level: unit}
    #[test]
    fn the_digest_does_not_read_transaction_times() {
        let live = live();
        let f = FrameView::build(&live, &NoRules, &ob(), AsOf::Tx(100)).unwrap();
        let shifted = Present::new(
            live.elems.iter().map(|e| Element { tx: Interval { start: 777, end: None }, ..e.clone() }).collect(),
        );
        let g = FrameView::build(&shifted, &NoRules, &ob(), AsOf::Tx(900)).unwrap();
        assert_eq!(f.digest(), g.digest());
        assert_eq!(f.digest().len(), 32);
        // a different Frame has a different digest
        let mut more = live.elems.clone();
        more.push(Element {
            id: Id(80_050),
            home: TEAM42,
            ty: PERSON,
            link: None,
            valid: Interval::ALWAYS,
            tx: Interval { start: 100, end: None },
        });
        let h2 = FrameView::build(&Present::new(more), &NoRules, &ob(), AsOf::Tx(100)).unwrap();
        assert_ne!(f.digest(), h2.digest());
    }
}
