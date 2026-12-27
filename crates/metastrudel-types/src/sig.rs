//! The signature view (`lean/Metastrudel/Sig.lean`, add-typing design D2):
//! `decode_sig` reads a Signature's member types, Parameters, rules and member
//! cardinalities from a present set; `closure` is its extension closure;
//! `conformances`, `binding_of` and `table` build the rule table of a closed
//! Context; `allowed` is the set of types a conformance admits.
//!
//! Every function takes a [`Ps`], a present set (the live set before or after
//! a delta) with memo tables. A `Ps` may also read and fill the FastChecker's
//! rule-table cache ([`crate::cache`]) under a [`Policy`] that says which
//! entries are valid for its present set.

use crate::cache::RuleCache;
use metastrudel_core::kernel::{self, Present};
use metastrudel_core::prelude as p;
use metastrudel_core::{Element, Id, Term, Value};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/* ---------- present sets with memo tables ---------- */

/// Which entries of the shared rule-table cache a [`Ps`] may read and fill.
#[derive(Clone, Debug, Default)]
pub(crate) enum Policy {
    /// The cache is not used.
    #[default]
    Off,
    /// The cache reflects this present set exactly (the live set before the delta).
    Exact,
    /// The live set after the delta: the entries of Signatures and Contexts
    /// outside `skip` are valid, and so is the type order when `order` holds.
    Except { skip: HashSet<Id>, order: bool },
}

/// What a [`Ps`] has derived from its present set, valid for that set only.
#[derive(Default)]
pub(crate) struct Memo {
    sub_of_edges: Option<Arc<Vec<(Id, Id)>>>,
    refines_edges: Option<Arc<Vec<(Id, Id)>>>,
    extends_edges: Option<Arc<Vec<(Id, Id)>>>,
    by_object: Option<Arc<HashMap<Id, Vec<usize>>>>,
    closure: HashMap<Id, Arc<Vec<Id>>>,
    sigs: HashMap<Id, Arc<Sig>>,
    tables: HashMap<Id, Arc<Table>>,
    conformances: HashMap<Id, Arc<Vec<(Id, Id)>>>,
    order: HashMap<Id, Arc<HashSet<Id>>>,
    type_edges: HashMap<Id, Arc<Vec<(Id, Id)>>>,
    type_reach: HashMap<(Id, Id), Arc<HashSet<Id>>>,
    base_of: HashMap<Id, Option<Id>>,
    reach_refines: HashMap<Id, Arc<Vec<Id>>>,
    member_links: HashMap<Id, Arc<Vec<usize>>>,
    members: HashMap<Id, Arc<Vec<Id>>>,
}

/// A present set (`S : List Element` in Lean) with memo tables, and optionally
/// the FastChecker's rule-table cache.
pub struct Ps<'a> {
    pub s: &'a Present,
    memo: RefCell<Memo>,
    shared: Option<&'a RefCell<RuleCache>>,
    policy: RefCell<Policy>,
}

impl<'a> Ps<'a> {
    /// A present set that does not use a cache.
    pub fn new(s: &'a Present) -> Ps<'a> {
        Ps {
            s,
            memo: RefCell::default(),
            shared: None,
            policy: RefCell::default(),
        }
    }

    /// A present set with the memo tables an earlier `Ps` over the same set
    /// gave back ([`Ps::into_memo`]).
    pub(crate) fn resume(s: &'a Present, memo: Memo) -> Ps<'a> {
        Ps {
            memo: RefCell::new(memo),
            ..Ps::new(s)
        }
    }

    pub(crate) fn into_memo(self) -> Memo {
        self.memo.into_inner()
    }

    pub(crate) fn with_cache(
        s: &'a Present,
        cache: &'a RefCell<RuleCache>,
        policy: Policy,
    ) -> Ps<'a> {
        Ps {
            s,
            memo: RefCell::default(),
            shared: Some(cache),
            policy: RefCell::new(policy),
        }
    }

    pub(crate) fn set_policy(&self, policy: Policy) {
        *self.policy.borrow_mut() = policy;
    }

    /// The present Elements, in order.
    pub fn elems(&self) -> &'a [Element] {
        &self.s.elems
    }

    fn shared_for(&self, x: Option<Id>) -> Option<&'a RefCell<RuleCache>> {
        let ok = match &*self.policy.borrow() {
            Policy::Off => false,
            Policy::Exact => true,
            Policy::Except { skip, order } => match x {
                Some(x) => !skip.contains(&x),
                None => *order,
            },
        };
        if ok {
            self.shared
        } else {
            None
        }
    }

    /// Present Links whose object is the Element `x`, by position.
    fn links_to(&self, x: Id) -> Vec<&'a Element> {
        let idx = {
            let mut m = self.memo.borrow_mut();
            m.by_object
                .get_or_insert_with(|| {
                    let mut by: HashMap<Id, Vec<usize>> = HashMap::new();
                    for (i, e) in self.s.elems.iter().enumerate() {
                        if let Some((_, Term::Ref(o))) = &e.link {
                            by.entry(*o).or_default().push(i);
                        }
                    }
                    Arc::new(by)
                })
                .clone()
        };
        let elems = &self.s.elems;
        idx.get(&x)
            .map(|v| v.iter().map(|&i| &elems[i]).collect())
            .unwrap_or_default()
    }
}

/* ---------- present-set helpers (`PS` in Lean) ---------- */

/// `PS.find`.
pub fn find<'a>(s: &Ps<'a>, x: Id) -> Option<&'a Element> {
    s.s.find(x)
}

/// `PS.typeIs`.
pub fn type_is(s: &Ps, x: Id, t: Id) -> bool {
    s.s.type_of(x) == Some(t)
}

/// `PS.subOfEdges`: (subtype, supertype) of every present `sub_of` Link to an Element.
pub fn sub_of_edges(s: &Ps) -> Arc<Vec<(Id, Id)>> {
    if let Some(v) = &s.memo.borrow().sub_of_edges {
        return v.clone();
    }
    let v = Arc::new(edges_of(s, p::SUB_OF));
    s.memo.borrow_mut().sub_of_edges = Some(v.clone());
    v
}

fn edges_of(s: &Ps, ty: Id) -> Vec<(Id, Id)> {
    s.elems()
        .iter()
        .filter(|e| e.ty == ty)
        .filter_map(|e| match &e.link {
            Some((a, Term::Ref(b))) => Some((*a, *b)),
            _ => None,
        })
        .collect()
}

/// `PS.reachFrom` run to its fixpoint: every id reachable from `from` along
/// `es`, `from` included, in breadth-first order without duplicates.
pub fn reach_from(es: &[(Id, Id)], from: &[Id]) -> Vec<Id> {
    let mut adj: HashMap<Id, Vec<Id>> = HashMap::new();
    for (a, b) in es {
        adj.entry(*a).or_default().push(*b);
    }
    let mut seen: Vec<Id> = Vec::new();
    let mut set: HashSet<Id> = HashSet::new();
    for x in from {
        if set.insert(*x) {
            seen.push(*x);
        }
    }
    let mut i = 0;
    while i < seen.len() {
        if let Some(next) = adj.get(&seen[i]) {
            for y in next {
                if set.insert(*y) {
                    seen.push(*y);
                }
            }
        }
        i += 1;
    }
    seen
}

/// `PS.descends`: `x` is `y` or reaches it through present `sub_of` Links.
pub fn descends(s: &Ps, x: Id, y: Id) -> bool {
    s.s.descends(x, y)
}

/// `PS.isLinkType`.
pub fn is_link_type(s: &Ps, x: Id) -> bool {
    s.s.is_link_type(x)
}

/// `PS.isMembershipType`.
pub fn is_membership_type(s: &Ps, t: Id) -> bool {
    s.s.is_membership_type(t)
}

/// `memberFast` (= `memberB`): `x` is a Member of `m`.
pub fn member_fast(s: &Ps, m: Id, x: Id) -> bool {
    kernel::member(s.s, m, x)
}

/// `dedupIds`: keep the first occurrence of each id.
pub fn dedup_ids(l: impl IntoIterator<Item = Id>) -> Vec<Id> {
    let mut seen = HashSet::new();
    l.into_iter().filter(|x| seen.insert(*x)).collect()
}

/* ---------- the view of one Signature ---------- */

/// Declared types of the member types of a Signature.
pub const MEMBER_TYPE_KINDS: [Id; 5] = [p::TYPE, p::LINK_TYPE, p::ROLE, p::ATTRIBUTE, p::PARAMETER];

/// What a rule Link says: a `domain` or `range` type, or a `card` interval.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RuleBody {
    Domain(Id),
    Range(Id),
    Card(u128, Option<u128>),
}

/// A rule of a signature view: the rule Link, the link type it constrains, and what it says.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SigRule {
    pub link: Id,
    pub lt: Id,
    pub body: RuleBody,
}

/// A member cardinality: the `card` Link on a Membership Link, the Membership
/// Link's object, and the interval.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MemberCard {
    pub link: Id,
    pub ty: Id,
    pub lo: u128,
    pub hi: Option<u128>,
}

/// The signature view of a Signature (design D2).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Sig {
    pub id: Id,
    pub types: Vec<Id>,
    pub params: Vec<Id>,
    pub rules: Vec<SigRule>,
    pub member_cards: Vec<MemberCard>,
}

/// `parseCard`.
pub fn parse_card(v: &Value) -> Option<(u128, Option<u128>)> {
    kernel::parse_card(v)
}

/// `ruleOf`: the rule a present Link states for the Signature `s`.
pub fn rule_of(st: &Ps, s: Id, e: &Element) -> Option<SigRule> {
    if e.home != s {
        return None;
    }
    let (l, o) = e.link.as_ref()?;
    if !is_link_type(st, *l) {
        return None;
    }
    let body = if e.ty == p::DOMAIN {
        RuleBody::Domain(term_ref(o)?)
    } else if e.ty == p::RANGE {
        RuleBody::Range(term_ref(o)?)
    } else if e.ty == p::CARD {
        match o {
            Term::Val(v) => {
                let (lo, hi) = parse_card(v)?;
                RuleBody::Card(lo, hi)
            }
            Term::Ref(_) => return None,
        }
    } else {
        return None;
    };
    Some(SigRule {
        link: e.id,
        lt: *l,
        body,
    })
}

fn term_ref(t: &Term) -> Option<Id> {
    match t {
        Term::Ref(x) => Some(*x),
        Term::Val(_) => None,
    }
}

/// `memberCardOf`: a `card` Link homed in `s` on a present Membership Link from `s`.
pub fn member_card_of(st: &Ps, s: Id, e: &Element) -> Option<MemberCard> {
    if e.home != s || e.ty != p::CARD {
        return None;
    }
    let (m, Term::Val(v)) = e.link.as_ref()? else {
        return None;
    };
    let me = find(st, *m)?;
    if !is_membership_type(st, me.ty) {
        return None;
    }
    match (&me.link, parse_card(v)) {
        (Some((s2, Term::Ref(t))), Some((lo, hi))) if *s2 == s => Some(MemberCard {
            link: e.id,
            ty: *t,
            lo,
            hi,
        }),
        _ => None,
    }
}

// @tg: implements:: [[openspec:typing#Signature view]]
// @tg: implements:: [[decisions#Signature view and Parameters]]
/// `decodeSig`: the signature view of `s` in the present set.
pub fn decode_sig(st: &Ps, s: Id) -> Arc<Sig> {
    if let Some(v) = st.memo.borrow().sigs.get(&s) {
        return v.clone();
    }
    let shared = st.shared_for(Some(s));
    if let Some(c) = shared {
        if let Some(v) = c.borrow().sigs.get(&s) {
            let v = v.clone();
            st.memo.borrow_mut().sigs.insert(s, v.clone());
            return v;
        }
    }
    let es = st.elems();
    let v = Arc::new(Sig {
        id: s,
        types: es
            .iter()
            .filter(|e| MEMBER_TYPE_KINDS.contains(&e.ty) && member_fast(st, s, e.id))
            .map(|e| e.id)
            .collect(),
        params: es
            .iter()
            .filter(|e| e.ty == p::PARAMETER && member_fast(st, s, e.id))
            .map(|e| e.id)
            .collect(),
        rules: es.iter().filter_map(|e| rule_of(st, s, e)).collect(),
        member_cards: es.iter().filter_map(|e| member_card_of(st, s, e)).collect(),
    });
    if let Some(c) = shared {
        c.borrow_mut().sigs.insert(s, v.clone());
    }
    st.memo.borrow_mut().sigs.insert(s, v.clone());
    v
}

/* ---------- extension ---------- */

/// `extendsEdges`: present `extends` Links, as (extending, extended) pairs.
pub fn extends_edges(s: &Ps) -> Arc<Vec<(Id, Id)>> {
    if let Some(v) = &s.memo.borrow().extends_edges {
        return v.clone();
    }
    let v = Arc::new(edges_of(s, p::EXTENDS));
    s.memo.borrow_mut().extends_edges = Some(v.clone());
    v
}

// @tg: implements:: [[openspec:typing#Signature extension]]
/// `closure`: `s` and every element reachable from it by present `extends` Links.
pub fn closure(st: &Ps, s: Id) -> Arc<Vec<Id>> {
    if let Some(v) = st.memo.borrow().closure.get(&s) {
        return v.clone();
    }
    let v = Arc::new(reach_from(&extends_edges(st), &[s]));
    st.memo.borrow_mut().closure.insert(s, v.clone());
    v
}

/* ---------- conformances, Parameters and Bindings ---------- */

/// `conformances`: `(c, s)` for each present `conforms_to` Link `c` from `m` to `s`.
pub fn conformances(st: &Ps, m: Id) -> Arc<Vec<(Id, Id)>> {
    if let Some(v) = st.memo.borrow().conformances.get(&m) {
        return v.clone();
    }
    let v: Vec<(Id, Id)> =
        st.s.elems
            .iter()
            .filter(|e| e.ty == p::CONFORMS_TO)
            .filter_map(|e| match &e.link {
                Some((x, Term::Ref(s))) if *x == m => Some((e.id, *s)),
                _ => None,
            })
            .collect();
    let v = Arc::new(v);
    st.memo.borrow_mut().conformances.insert(m, v.clone());
    v
}

/// `isParam`: the declared type of `x` is Parameter.
pub fn is_param(st: &Ps, x: Id) -> bool {
    type_is(st, x, p::PARAMETER)
}

/// `params`: the Parameters of every Signature in `closure s`.
pub fn params(st: &Ps, s: Id) -> Vec<Id> {
    closure(st, s)
        .iter()
        .flat_map(|s2| decode_sig(st, *s2).params.clone())
        .collect()
}

/// `bindings`: present Links from `c` whose declared type is a Parameter.
pub fn bindings<'a>(st: &Ps<'a>, c: Id) -> Vec<&'a Element> {
    st.elems()
        .iter()
        .filter(|l| is_param(st, l.ty) && l.subject() == Some(c))
        .collect()
}

// @tg: implements:: [[openspec:typing#Parameters and bindings]]
/// `bindingOf`: `Some(a)` exactly when `c` carries one present Binding of type `p`, with object `a`.
pub fn binding_of(st: &Ps, c: Id, p: Id) -> Option<Id> {
    let mut it = st
        .elems()
        .iter()
        .filter(|l| l.ty == p && l.subject() == Some(c));
    let l = it.next()?;
    if it.next().is_some() {
        return None;
    }
    l.object_ref()
}

/// `resolve`: a type as the conformance `c` reads it.
pub fn resolve(st: &Ps, c: Id, x: Id) -> Option<Id> {
    if is_param(st, x) {
        binding_of(st, c, x)
    } else {
        Some(x)
    }
}

pub fn resolve_body(st: &Ps, c: Id, b: RuleBody) -> Option<RuleBody> {
    match b {
        RuleBody::Domain(t) => resolve(st, c, t).map(RuleBody::Domain),
        RuleBody::Range(t) => resolve(st, c, t).map(RuleBody::Range),
        RuleBody::Card(lo, hi) => Some(RuleBody::Card(lo, hi)),
    }
}

pub fn resolve_rule(st: &Ps, c: Id, r: &SigRule) -> Option<SigRule> {
    resolve_body(st, c, r.body).map(|body| SigRule { body, ..*r })
}

pub fn resolve_card(st: &Ps, c: Id, m: &MemberCard) -> Option<MemberCard> {
    resolve(st, c, m.ty).map(|ty| MemberCard { ty, ..*m })
}

/* ---------- rule tables ---------- */

/// A rule table: rules and member cardinalities with resolved types.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Table {
    pub rules: Vec<SigRule>,
    pub member_cards: Vec<MemberCard>,
}

/// `sigTable`: the rule table that the conformance `c` to `s` brings.
pub fn sig_table(st: &Ps, c: Id, s: Id) -> Table {
    let sigs: Vec<Arc<Sig>> = closure(st, s).iter().map(|x| decode_sig(st, *x)).collect();
    Table {
        rules: sigs
            .iter()
            .flat_map(|g| {
                g.rules
                    .iter()
                    .filter_map(|r| resolve_rule(st, c, r))
                    .collect::<Vec<_>>()
            })
            .collect(),
        member_cards: sigs
            .iter()
            .flat_map(|g| {
                g.member_cards
                    .iter()
                    .filter_map(|m| resolve_card(st, c, m))
                    .collect::<Vec<_>>()
            })
            .collect(),
    }
}

// @tg: implements:: [[openspec:typing#Rule applicability]]
/// `table`: the rule table of `m`, the union over its conformances.
pub fn table(st: &Ps, m: Id) -> Arc<Table> {
    if let Some(v) = st.memo.borrow().tables.get(&m) {
        return v.clone();
    }
    let shared = st.shared_for(Some(m));
    if let Some(c) = shared {
        if let Some(v) = c.borrow().tables.get(&m) {
            let v = v.clone();
            st.memo.borrow_mut().tables.insert(m, v.clone());
            return v;
        }
    }
    let mut t = Table::default();
    for (c, s) in conformances(st, m).iter() {
        let x = sig_table(st, *c, *s);
        t.rules.extend(x.rules);
        t.member_cards.extend(x.member_cards);
    }
    let v = Arc::new(t);
    if let Some(c) = shared {
        c.borrow_mut().tables.insert(m, v.clone());
    }
    st.memo.borrow_mut().tables.insert(m, v.clone());
    v
}

// @tg: implements:: [[openspec:typing#Allowed member types]]
/// `allowed`: the types the conformance `c` of `m` admits; empty if `c` is not one.
pub fn allowed(st: &Ps, m: Id, c: Id) -> Vec<Id> {
    match conformances(st, m).iter().find(|cs| cs.0 == c) {
        Some(&(_, s)) => {
            let mut v: Vec<Id> = closure(st, s)
                .iter()
                .flat_map(|s2| decode_sig(st, *s2).types.clone())
                .collect();
            v.extend(bindings(st, c).iter().filter_map(|l| l.object_ref()));
            v
        }
        None => Vec::new(),
    }
}

/* ---------- memo helpers for the other modules ---------- */

impl<'a> Ps<'a> {
    pub(crate) fn memo_refines_edges(
        &self,
        f: impl FnOnce() -> Vec<(Id, Id)>,
    ) -> Arc<Vec<(Id, Id)>> {
        if let Some(v) = &self.memo.borrow().refines_edges {
            return v.clone();
        }
        let v = Arc::new(f());
        self.memo.borrow_mut().refines_edges = Some(v.clone());
        v
    }

    /// The `≤` reach set of `a` (`leB`), from the cache when it is valid.
    pub(crate) fn memo_order(&self, a: Id, f: impl FnOnce() -> HashSet<Id>) -> Arc<HashSet<Id>> {
        if let Some(v) = self.memo.borrow().order.get(&a) {
            return v.clone();
        }
        let shared = self.shared_for(None);
        if let Some(c) = shared {
            if let Some(v) = c.borrow().order.get(&a) {
                let v = v.clone();
                self.memo.borrow_mut().order.insert(a, v.clone());
                return v;
            }
        }
        let v = Arc::new(f());
        if let Some(c) = shared {
            c.borrow_mut().order.insert(a, v.clone());
        }
        self.memo.borrow_mut().order.insert(a, v.clone());
        v
    }

    pub(crate) fn memo_type_edges(
        &self,
        m: Id,
        f: impl FnOnce() -> Vec<(Id, Id)>,
    ) -> Arc<Vec<(Id, Id)>> {
        if let Some(v) = self.memo.borrow().type_edges.get(&m) {
            return v.clone();
        }
        let v = Arc::new(f());
        self.memo.borrow_mut().type_edges.insert(m, v.clone());
        v
    }

    pub(crate) fn memo_type_reach(
        &self,
        m: Id,
        s: Id,
        f: impl FnOnce() -> HashSet<Id>,
    ) -> Arc<HashSet<Id>> {
        if let Some(v) = self.memo.borrow().type_reach.get(&(m, s)) {
            return v.clone();
        }
        let v = Arc::new(f());
        self.memo.borrow_mut().type_reach.insert((m, s), v.clone());
        v
    }

    pub(crate) fn memo_base_of(&self, r: Id, f: impl FnOnce() -> Option<Id>) -> Option<Id> {
        if let Some(v) = self.memo.borrow().base_of.get(&r) {
            return *v;
        }
        let v = f();
        self.memo.borrow_mut().base_of.insert(r, v);
        v
    }

    pub(crate) fn memo_reach_refines(&self, r: Id, f: impl FnOnce() -> Vec<Id>) -> Arc<Vec<Id>> {
        if let Some(v) = self.memo.borrow().reach_refines.get(&r) {
            return v.clone();
        }
        let v = Arc::new(f());
        self.memo.borrow_mut().reach_refines.insert(r, v.clone());
        v
    }

    pub(crate) fn memo_member_links(
        &self,
        m: Id,
        f: impl FnOnce() -> Vec<usize>,
    ) -> Arc<Vec<usize>> {
        if let Some(v) = self.memo.borrow().member_links.get(&m) {
            return v.clone();
        }
        let v = Arc::new(f());
        self.memo.borrow_mut().member_links.insert(m, v.clone());
        v
    }

    pub(crate) fn memo_members(&self, m: Id, f: impl FnOnce() -> Vec<Id>) -> Arc<Vec<Id>> {
        if let Some(v) = self.memo.borrow().members.get(&m) {
            return v.clone();
        }
        let v = Arc::new(f());
        self.memo.borrow_mut().members.insert(m, v.clone());
        v
    }

    /// Present Links to `x` (the `memberOf` witnesses).
    pub(crate) fn links_to_elem(&self, x: Id) -> Vec<&'a Element> {
        self.links_to(x)
    }
}
