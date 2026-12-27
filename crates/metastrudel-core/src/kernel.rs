//! The kernel: one Bool check per rule id, the cascade, and the single commit
//! driver (design D6). Every function mirrors its namesake in
//! `lean/Metastrudel/Graph.lean` (the Bool side, never the Prop); the
//! differential tests compare this module with `metastrudel-ref`.

use crate::nearby::Nearby;
use crate::identity::{self, canon_entries, enc_ke, HashFn, KeyEntry};
use crate::prelude::{self as p, is_meta_id, is_prelude_id};
use crate::types::*;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

/// All versions of a graph, in insertion order (the prelude first, then each
/// commit's new versions in the order of its normalised delta).
pub type Graph = Vec<Element>;

/// An operation of a delta.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    Assert(NewElement),
    Retract(Id),
}

/// A delta, read as a set (`kernel-invariants#^delta-set`).
pub type Delta = Vec<Op>;

/// Rule ids: exactly the violation rules of `tg.md/kernel-invariants.md`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RuleId {
    UnknownId,
    Malformed,
    DanglingRef,
    IdKind,
    Layer,
    Prelude,
    MetaShape,
    SubCycle,
    Home,
    HomeInUse,
    MemberType,
    ContextType,
    Containment,
    TypeInUse,
    KeyMark,
    KeyHash,
    KeyStable,
    IdCollision,
    DuplicateId,
    NoUpdate,
}

impl RuleId {
    pub const ALL: [RuleId; 20] = [
        RuleId::UnknownId,
        RuleId::Malformed,
        RuleId::DanglingRef,
        RuleId::IdKind,
        RuleId::Layer,
        RuleId::Prelude,
        RuleId::MetaShape,
        RuleId::SubCycle,
        RuleId::Home,
        RuleId::HomeInUse,
        RuleId::MemberType,
        RuleId::ContextType,
        RuleId::Containment,
        RuleId::TypeInUse,
        RuleId::KeyMark,
        RuleId::KeyHash,
        RuleId::KeyStable,
        RuleId::IdCollision,
        RuleId::DuplicateId,
        RuleId::NoUpdate,
    ];
    pub fn name(self) -> &'static str {
        match self {
            RuleId::UnknownId => "unknown-id",
            RuleId::Malformed => "malformed",
            RuleId::DanglingRef => "dangling-ref",
            RuleId::IdKind => "id-kind",
            RuleId::Layer => "layer",
            RuleId::Prelude => "prelude",
            RuleId::MetaShape => "meta-shape",
            RuleId::SubCycle => "sub-cycle",
            RuleId::Home => "home",
            RuleId::HomeInUse => "home-in-use",
            RuleId::MemberType => "member-type",
            RuleId::ContextType => "context-type",
            RuleId::Containment => "containment",
            RuleId::TypeInUse => "type-in-use",
            RuleId::KeyMark => "key-mark",
            RuleId::KeyHash => "key-hash",
            RuleId::KeyStable => "key-stable",
            RuleId::IdCollision => "id-collision",
            RuleId::DuplicateId => "duplicate-id",
            RuleId::NoUpdate => "no-update",
        }
    }
    pub fn from_name(s: &str) -> Option<RuleId> {
        RuleId::ALL.iter().copied().find(|r| r.name() == s)
    }
    pub fn index(self) -> u128 {
        self as u128
    }
}

/// Typing rule ids: the checker rule ids of category `fast` in
/// `tg.md/typing-rules.md` (ADR 0035, add-typing design D8).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TypingRuleId {
    AllowedType,
    Domain,
    Range,
    Card,
    MemberCard,
    Binding,
    RuleConflict,
    ForeignParameter,
    Refinement,
    RefinedInstance,
}

impl TypingRuleId {
    pub const ALL: [TypingRuleId; 10] = [
        TypingRuleId::AllowedType,
        TypingRuleId::Domain,
        TypingRuleId::Range,
        TypingRuleId::Card,
        TypingRuleId::MemberCard,
        TypingRuleId::Binding,
        TypingRuleId::RuleConflict,
        TypingRuleId::ForeignParameter,
        TypingRuleId::Refinement,
        TypingRuleId::RefinedInstance,
    ];
    pub fn name(self) -> &'static str {
        match self {
            TypingRuleId::AllowedType => "allowed-type",
            TypingRuleId::Domain => "domain",
            TypingRuleId::Range => "range",
            TypingRuleId::Card => "card",
            TypingRuleId::MemberCard => "member-card",
            TypingRuleId::Binding => "binding",
            TypingRuleId::RuleConflict => "rule-conflict",
            TypingRuleId::ForeignParameter => "foreign-parameter",
            TypingRuleId::Refinement => "refinement",
            TypingRuleId::RefinedInstance => "refined-instance",
        }
    }
    pub fn from_name(s: &str) -> Option<TypingRuleId> {
        TypingRuleId::ALL.iter().copied().find(|r| r.name() == s)
    }
    pub fn index(self) -> u128 {
        self as u128
    }
}

/// Checker rule ids of category `tx`: the tx guard and the ElpiChecker
/// (add-certified-checking design D8, `TxRuleId` in Lean), in Lean's order.
// @tg: implements:: [[openspec:certified-checking#Checking rule ids]]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TxRuleId {
    ExternalShape,
    ExternalPredicate,
    ExternalFails,
    ExternalBudget,
    ExternalError,
    ExternalUnavailable,
    LedgerWrite,
    LedgerScope,
}

impl TxRuleId {
    pub const ALL: [TxRuleId; 8] = [
        TxRuleId::ExternalShape,
        TxRuleId::ExternalPredicate,
        TxRuleId::ExternalFails,
        TxRuleId::ExternalBudget,
        TxRuleId::ExternalError,
        TxRuleId::ExternalUnavailable,
        TxRuleId::LedgerWrite,
        TxRuleId::LedgerScope,
    ];
    pub fn name(self) -> &'static str {
        match self {
            TxRuleId::ExternalShape => "external-shape",
            TxRuleId::ExternalPredicate => "external-predicate",
            TxRuleId::ExternalFails => "external-fails",
            TxRuleId::ExternalBudget => "external-budget",
            TxRuleId::ExternalError => "external-error",
            TxRuleId::ExternalUnavailable => "external-unavailable",
            TxRuleId::LedgerWrite => "ledger-write",
            TxRuleId::LedgerScope => "ledger-scope",
        }
    }
    pub fn from_name(s: &str) -> Option<TxRuleId> {
        TxRuleId::ALL.iter().copied().find(|r| r.name() == s)
    }
    pub fn index(self) -> u128 {
        self as u128
    }
}

/// The rule a violation names: a kernel rule, a typing rule or a `tx` rule
/// (`RuleRef` in Lean, add-typing design D8). The three name sets are
/// disjoint, so a rule name in JSON is unambiguous.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Rule {
    Kernel(RuleId),
    Typing(TypingRuleId),
    Tx(TxRuleId),
}

impl Rule {
    pub fn name(self) -> &'static str {
        match self {
            Rule::Kernel(r) => r.name(),
            Rule::Typing(r) => r.name(),
            Rule::Tx(r) => r.name(),
        }
    }
    pub fn from_name(s: &str) -> Option<Rule> {
        RuleId::from_name(s)
            .map(Rule::Kernel)
            .or_else(|| TypingRuleId::from_name(s).map(Rule::Typing))
            .or_else(|| TxRuleId::from_name(s).map(Rule::Tx))
    }
    /// Kernel rules first, in `RuleId::ALL` order, then typing rules, then `tx` rules.
    pub fn index(self) -> u128 {
        match self {
            Rule::Kernel(r) => r.index(),
            Rule::Typing(r) => RuleId::ALL.len() as u128 + r.index(),
            Rule::Tx(r) => (RuleId::ALL.len() + TypingRuleId::ALL.len()) as u128 + r.index(),
        }
    }
}

impl From<TxRuleId> for Rule {
    fn from(r: TxRuleId) -> Rule {
        Rule::Tx(r)
    }
}

impl From<RuleId> for Rule {
    fn from(r: RuleId) -> Rule {
        Rule::Kernel(r)
    }
}

impl From<TypingRuleId> for Rule {
    fn from(r: TypingRuleId) -> Rule {
        Rule::Typing(r)
    }
}

impl std::fmt::Display for Rule {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

impl PartialEq<str> for Rule {
    fn eq(&self, o: &str) -> bool {
        self.name() == o
    }
}

impl PartialEq<&str> for Rule {
    fn eq(&self, o: &&str) -> bool {
        self.name() == *o
    }
}

/// Who reported a violation (ADR 0033).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Source {
    Kernel,
    Checker(String),
}

/// `(source, rule, elements, context?)`: primary element first, related ones sorted by id.
// @tg: implements:: [[openspec:store#Invariant violations are reported precisely]]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Violation {
    pub source: Source,
    /// A kernel rule or a typing rule.
    pub rule: Rule,
    pub elements: Vec<Id>,
    pub context: Option<Id>,
}

impl Violation {
    fn key(&self) -> Vec<u128> {
        let mut k = match &self.source {
            Source::Kernel => vec![0],
            Source::Checker(n) => {
                let mut v = vec![1, n.len() as u128];
                v.extend(n.bytes().map(|b| b as u128));
                v
            }
        };
        k.push(self.rule.index());
        match self.context {
            None => k.push(0),
            Some(c) => k.extend([1, c.0]),
        }
        k.extend(self.elements.iter().map(|i| i.0));
        k
    }
}

/// A typing violation of the FastChecker (`tv` in Lean): source
/// `checker "fast"`, primary element first, related elements sorted by id.
pub fn tv(
    r: TypingRuleId,
    primary: Id,
    related: impl IntoIterator<Item = Id>,
    ctx: Option<Id>,
) -> Violation {
    let mut elements = vec![primary];
    elements.extend(sort_ids(related));
    Violation {
        source: Source::Checker("fast".to_string()),
        rule: Rule::Typing(r),
        elements,
        context: ctx,
    }
}

/// Sorted by id, without duplicates.
pub fn sort_ids(l: impl IntoIterator<Item = Id>) -> Vec<Id> {
    let mut v: Vec<Id> = l.into_iter().collect();
    v.sort();
    v.dedup();
    v
}

/// Keep the first occurrence of each id.
fn dedup_ids(l: impl IntoIterator<Item = Id>) -> Vec<Id> {
    let mut seen = HashSet::new();
    l.into_iter().filter(|x| seen.insert(*x)).collect()
}

fn kv(r: RuleId, primary: Id, related: impl IntoIterator<Item = Id>, ctx: Option<Id>) -> Violation {
    let mut elements = vec![primary];
    elements.extend(sort_ids(related.into_iter().filter(|x| *x != primary)));
    Violation {
        source: Source::Kernel,
        rule: Rule::Kernel(r),
        elements,
        context: ctx,
    }
}

// @tg: implements:: [[kernel-invariants#^violations]]
/// A violation set: sorted, without duplicates.
pub fn sort_violations(mut vs: Vec<Violation>) -> Vec<Violation> {
    vs.sort_by_cached_key(Violation::key);
    vs.dedup();
    vs
}

/* ---------- present sets ---------- */

/// The elements present in some state (the live elements of a graph, or
/// what a view shows), with lookups. Mirrors the `PS` namespace in Lean.
#[allow(clippy::len_without_is_empty)]
pub struct Present {
    pub elems: Vec<Element>,
    first: HashMap<Id, usize>,
    /// subtype → supertypes, from present `sub_of` links with an element object.
    up: HashMap<Id, Vec<Id>>,
    /// type → link types it is key-marked with, in list order.
    marks: HashMap<Id, Vec<Id>>,
    marked: HashSet<Id>,
    by_subject: HashMap<Id, Vec<usize>>,
}

impl Present {
    pub fn new(elems: Vec<Element>) -> Present {
        let mut first = HashMap::new();
        let mut up: HashMap<Id, Vec<Id>> = HashMap::new();
        let mut marks: HashMap<Id, Vec<Id>> = HashMap::new();
        let mut marked = HashSet::new();
        let mut by_subject: HashMap<Id, Vec<usize>> = HashMap::new();
        for (i, e) in elems.iter().enumerate() {
            first.entry(e.id).or_insert(i);
            if let Some((s, o)) = &e.link {
                by_subject.entry(*s).or_default().push(i);
                if let Term::Ref(o) = o {
                    if e.ty == p::SUB_OF {
                        up.entry(*s).or_default().push(*o);
                    }
                    if e.ty == p::KEY {
                        marks.entry(*s).or_default().push(*o);
                        marked.insert(*o);
                    }
                }
            }
        }
        Present {
            elems,
            first,
            up,
            marks,
            marked,
            by_subject,
        }
    }
    pub fn len(&self) -> usize {
        self.elems.len()
    }
    pub fn find(&self, x: Id) -> Option<&Element> {
        self.first.get(&x).map(|&i| &self.elems[i])
    }
    pub fn has(&self, x: Id) -> bool {
        self.first.contains_key(&x)
    }
    pub fn type_of(&self, x: Id) -> Option<Id> {
        self.find(x).map(|e| e.ty)
    }
    fn type_is(&self, x: Id, t: Id) -> bool {
        self.type_of(x) == Some(t)
    }
    /// `x` and every supertype of `x`.
    pub fn supers(&self, x: Id) -> Vec<Id> {
        let mut seen = vec![x];
        let mut set: HashSet<Id> = [x].into();
        let mut i = 0;
        while i < seen.len() {
            if let Some(ss) = self.up.get(&seen[i]) {
                for s in ss {
                    if set.insert(*s) {
                        seen.push(*s);
                    }
                }
            }
            i += 1;
        }
        seen
    }
    /// `x` is `y` or descends from `y` through `sub_of`.
    pub fn descends(&self, x: Id, y: Id) -> bool {
        x == y || self.supers(x).contains(&y)
    }
    pub fn is_atom_type(&self, x: Id) -> bool {
        self.type_is(x, p::TYPE)
    }
    pub fn is_link_type(&self, x: Id) -> bool {
        matches!(self.type_of(x), Some(t) if [p::LINK_TYPE, p::ROLE, p::ATTRIBUTE, p::PARAMETER].contains(&t))
    }
    pub fn is_type(&self, x: Id) -> bool {
        self.is_atom_type(x) || self.is_link_type(x)
    }
    pub fn is_context(&self, x: Id) -> bool {
        matches!(self.type_of(x), Some(t) if self.descends(t, p::CONTEXT))
    }
    pub fn is_membership_type(&self, t: Id) -> bool {
        self.descends(t, p::MEMBERSHIP)
    }
    fn is_atom_id(&self, x: Id) -> bool {
        matches!(self.find(x), Some(e) if e.is_atom())
    }
    pub fn marks(&self, t: Id) -> &[Id] {
        self.marks.get(&t).map(|v| v.as_slice()).unwrap_or(&[])
    }
    fn is_marked_link_type(&self, l: Id) -> bool {
        self.marked.contains(&l)
    }
    /// `e` is a key Link of its subject: its type is key-marked on the subject's type.
    pub fn is_key_link(&self, e: &Element) -> bool {
        match e.subject().and_then(|s| self.type_of(s)) {
            Some(st) => self.marks(st).contains(&e.ty),
            None => false,
        }
    }
    /// An Atom of a key-marked type, or a key Link.
    pub fn is_content_addressed(&self, e: &Element) -> bool {
        (e.is_atom() && !self.marks(e.ty).is_empty()) || self.is_key_link(e)
    }
    fn links(&self) -> Links<'_> {
        Links {
            elems: &self.elems,
            by_subject: &self.by_subject,
        }
    }
    fn links_on(&self, x: Id) -> impl Iterator<Item = &Element> {
        self.links().on(x)
    }
}

/* ---------- cardinality ---------- */

/// A `card` object: `min..max`, decimal naturals with `min ≤ max`, or `max = *`.
pub fn parse_card(v: &Value) -> Option<(u128, Option<u128>)> {
    let Value::Str(s) = v else { return None };
    let (l, r) = s.split_once("..")?;
    let nat = |x: &str| -> Option<u128> {
        if x.is_empty() || !x.bytes().all(|c| c.is_ascii_digit()) {
            None
        } else {
            x.parse().ok().or(Some(u128::MAX))
        }
    };
    let lo = nat(l)?;
    if r == "*" {
        return Some((lo, None));
    }
    let hi = nat(r)?;
    if lo <= hi {
        Some((lo, Some(hi)))
    } else {
        None
    }
}

fn mark_card(s: &Present, t: Id, l: Id) -> (u128, Option<u128>) {
    let k = s
        .links_on(t)
        .find(|e| e.ty == p::KEY && e.object_ref() == Some(l));
    let Some(k) = k else { return (1, Some(1)) };
    match s.links_on(k.id).find(|e| e.ty == p::CARD) {
        Some(c) => match c.object() {
            Some(Term::Val(v)) => parse_card(v).unwrap_or((1, Some(1))),
            _ => (1, Some(1)),
        },
        None => (1, Some(1)),
    }
}

/* ---------- key entries ---------- */

// @tg: implements:: [[decisions#The kernel looks Links up by subject]]
/// A list of versions with the positions of the Links on each subject, in
/// list order, so that reading the Links of one Element does not walk the list.
#[derive(Clone, Copy)]
struct Links<'a> {
    elems: &'a [Element],
    by_subject: &'a HashMap<Id, Vec<usize>>,
}

impl<'a> Links<'a> {
    fn on(self, x: Id) -> impl Iterator<Item = &'a Element> {
        self.by_subject
            .get(&x)
            .into_iter()
            .flatten()
            .map(move |&i| &self.elems[i])
    }
}

/// Key entries of `x` (of type `xt`) among the selected links of `s`, with marks `m`.
fn entries_f(
    s: Links<'_>,
    m: &dyn Fn(Id) -> Vec<Id>,
    sel: &dyn Fn(&Element) -> bool,
    fuel: usize,
    x: Id,
    xt: Id,
) -> Vec<KeyEntry> {
    if fuel == 0 {
        return vec![];
    }
    let ms = m(xt);
    s.on(x)
        .filter(|l| sel(l) && ms.contains(&l.ty))
        .map(|l| KeyEntry {
            ty: l.ty,
            object: l.object().cloned().unwrap_or(Term::Ref(Id(0))),
            subs: entries_f(s, m, sel, fuel - 1, l.id, l.ty),
        })
        .collect()
}

fn key_entry_of(
    s: Links<'_>,
    m: &dyn Fn(Id) -> Vec<Id>,
    sel: &dyn Fn(&Element) -> bool,
    l: &Element,
) -> KeyEntry {
    KeyEntry {
        ty: l.ty,
        object: l.object().cloned().unwrap_or(Term::Ref(Id(0))),
        subs: entries_f(s, m, sel, s.elems.len() + 1, l.id, l.ty),
    }
}

type KeyContent = (Id, Id, Option<(Id, Term)>, Vec<u8>);

fn key_content(
    s: Links<'_>,
    m: &dyn Fn(Id) -> Vec<Id>,
    sel: &dyn Fn(&Element) -> bool,
    e: &Element,
) -> KeyContent {
    let es = canon_entries(&entries_f(s, m, sel, s.elems.len() + 1, e.id, e.ty));
    let mut b = Vec::new();
    for k in &es {
        enc_ke(&mut b, k);
    }
    (e.home, e.ty, e.link.clone(), b)
}

/* ---------- layers, home, membership, shapes ---------- */

/// The three named layers (ADR 0006).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Layer {
    Data,
    Schema,
    Meta,
}

impl Layer {
    pub fn rank(self) -> u8 {
        self as u8
    }
}

const SCHEMA_TYPES: [Id; 6] = [
    p::TYPE,
    p::LINK_TYPE,
    p::ROLE,
    p::ATTRIBUTE,
    p::SIGNATURE,
    p::PARAMETER,
];
const DATA_TYPES: [Id; 3] = [p::NODE, p::EDGE, p::CONTEXT];

fn layer_f(s: &Present, fuel: usize, e: &Element) -> Option<Layer> {
    if fuel == 0 {
        return None;
    }
    if is_meta_id(e.id) {
        return Some(Layer::Meta);
    }
    match &e.link {
        Some((sub, _)) => s.find(*sub).and_then(|se| layer_f(s, fuel - 1, se)),
        None => {
            if SCHEMA_TYPES.contains(&e.ty) {
                Some(Layer::Schema)
            } else if DATA_TYPES.contains(&e.ty) {
                Some(Layer::Data)
            } else {
                match s.find(e.ty) {
                    Some(te) if layer_f(s, fuel - 1, te) == Some(Layer::Schema) => {
                        Some(Layer::Data)
                    }
                    _ => None,
                }
            }
        }
    }
}

// @tg: implements:: [[kernel-invariants#^layer-fn]]
/// The five ordered cases of `kernel-invariants#^layer-fn`.
// @tg: implements:: [[openspec:kernel#Layers]]
pub fn layer(s: &Present, e: &Element) -> Option<Layer> {
    layer_f(s, s.len() + 1, e)
}

/// `kernel-invariants#^layer`.
// @tg: implements:: [[openspec:kernel#Layer rule]]
pub fn layer_ok(s: &Present, e: &Element) -> bool {
    let Some(l) = layer(s, e) else { return false };
    let kind = if e.is_atom() {
        s.is_atom_type(e.ty)
    } else {
        s.is_link_type(e.ty)
    };
    kind && (l == Layer::Meta
        || match s.find(e.ty) {
            Some(te) => matches!(layer(s, te), Some(lt) if l.rank() < lt.rank()),
            None => false,
        })
}

fn home_reach(s: &Present, fuel: usize, x: Id) -> bool {
    let (mut x, mut fuel) = (x, fuel);
    loop {
        if fuel == 0 {
            return false;
        }
        if x == p::ROOT {
            return true;
        }
        match s.find(x) {
            Some(e) => {
                x = e.home;
                fuel -= 1;
            }
            None => return false,
        }
    }
}

/// `kernel-invariants#^home`.
// @tg: implements:: [[openspec:kernel#Home]]
pub fn home_ok(s: &Present, e: &Element) -> bool {
    s.is_context(e.home) && home_reach(s, s.len() + 1, e.home)
}

/// Membership: home, or the object of a present Membership link.
// @tg: implements:: [[openspec:kernel#Membership]]
pub fn member(s: &Present, m: Id, x: Id) -> bool {
    matches!(s.find(x), Some(e) if e.home == m)
        || (s.has(x)
            && s.links_on(m)
                .any(|l| l.link == Some((m, Term::Ref(x))) && s.is_membership_type(l.ty)))
}

const CLASSIFIERS: [Id; 6] = [
    p::TYPE,
    p::LINK_TYPE,
    p::ROLE,
    p::ATTRIBUTE,
    p::PARAMETER,
    p::SIGNATURE,
];
/// The refinement predicate link types, ids 29–33 (ADR 0037).
const PREDICATE_LINK_TYPES: [Id; 5] =
    [p::MIN_VALUE, p::MAX_VALUE, p::ONE_OF, p::LENGTH, p::PATTERN];
const PRELUDE_LINK_TYPES: [Id; 16] = [
    p::MEMBERSHIP,
    p::SUB_OF,
    p::REFINES,
    p::DOMAIN,
    p::RANGE,
    p::CARD,
    p::KEY,
    p::CONFORMS_TO,
    p::EXTENDS,
    p::SUCCEEDS,
    PREDICATE_LINK_TYPES[0],
    PREDICATE_LINK_TYPES[1],
    PREDICATE_LINK_TYPES[2],
    PREDICATE_LINK_TYPES[3],
    PREDICATE_LINK_TYPES[4],
    p::EXTERNAL,
];

/// A `pattern` object: a Str that parses as a pattern of add-typing design D6
/// (ADR 0038).
// @tg: implements:: [[openspec:typing#Pattern syntax]]
pub fn pattern_ok(v: &Value) -> bool {
    match v {
        Value::Str(s) => crate::pattern::parses(s),
        _ => false,
    }
}

fn same_kind(s: &Present, a: Id, b: Id) -> bool {
    (s.is_atom_type(a) && s.is_atom_type(b)) || (s.is_link_type(a) && s.is_link_type(b))
}

fn needs_shape(s: &Present, e: &Element) -> bool {
    e.is_link()
        && (PRELUDE_LINK_TYPES.contains(&e.ty)
            || s.is_membership_type(e.ty)
            || s.type_is(e.ty, p::PARAMETER))
}

/// `kernel-invariants#^meta-shape`.
// @tg: implements:: [[openspec:kernel#Meta link shapes]]
fn shape_ok(s: &Present, e: &Element) -> bool {
    let Some((sub, o)) = &e.link else { return true };
    let sub = *sub;
    let r = match o {
        Term::Ref(i) => Some(*i),
        Term::Val(_) => None,
    };
    let ref_is = |f: &dyn Fn(Id) -> bool| r.is_some_and(f);
    let t = e.ty;
    if t == p::SUB_OF {
        s.is_type(sub) && ref_is(&|x| same_kind(s, sub, x) && !CLASSIFIERS.contains(&x))
    } else if t == p::REFINES {
        s.is_type(sub) && ref_is(&|x| same_kind(s, sub, x))
    } else if t == p::KEY {
        s.is_type(sub) && ref_is(&|x| s.is_link_type(x))
    } else if t == p::CONFORMS_TO {
        s.is_context(sub) && ref_is(&|x| s.type_is(x, p::SIGNATURE))
    } else if t == p::EXTENDS {
        s.type_is(sub, p::SIGNATURE) && ref_is(&|x| s.type_is(x, p::SIGNATURE))
    } else if t == p::DOMAIN || t == p::RANGE {
        s.is_link_type(sub) && ref_is(&|x| s.is_type(x))
    } else if t == p::CARD {
        (s.is_link_type(sub)
            || matches!(s.type_of(sub), Some(st) if s.is_membership_type(st))
            || s.type_is(sub, p::KEY))
            && matches!(o, Term::Val(v) if parse_card(v).is_some())
    } else if t == p::SUCCEEDS {
        s.is_atom_id(sub) && ref_is(&|x| s.is_atom_id(x))
    } else if t == p::MIN_VALUE || t == p::MAX_VALUE || t == p::ONE_OF {
        s.is_atom_type(sub) && r.is_none()
    } else if t == p::LENGTH {
        s.is_atom_type(sub) && matches!(o, Term::Val(v) if parse_card(v).is_some())
    } else if t == p::PATTERN {
        s.is_atom_type(sub) && matches!(o, Term::Val(v) if pattern_ok(v))
    // @tg: implements:: [[openspec:certified-checking#External predicate]]
    } else if t == p::EXTERNAL {
        s.is_atom_type(sub) && r.is_some()
    } else if s.is_membership_type(t) {
        s.is_context(sub) && r.is_some()
    } else if s.type_is(t, p::PARAMETER) {
        s.type_is(sub, p::CONFORMS_TO) && ref_is(&|x| s.is_type(x))
    } else {
        true
    }
}

/* ---------- graph basics, normalisation, cascade ---------- */

pub fn live_set(g: &[Element]) -> Vec<Element> {
    g.iter().filter(|e| e.live()).cloned().collect()
}

pub fn last_tx(g: &[Element]) -> Timestamp {
    g.iter().fold(0, |m, e| {
        m.max(e.tx.start.max(e.tx.end.unwrap_or(e.tx.start)))
    })
}

/// Whether the version `e` survives compaction to horizon `h`: unless its
/// transaction interval ended strictly before `h` (`retained` in
/// `Compaction.lean`). The one predicate every store uses to decide what to
/// remove and what to hide (design D1, D3).
// @tg: implements:: [[openspec:store#Compaction removes closed history]]
// @tg: implements:: [[openspec:store#Compaction preserves views at or above the horizon]]
// @tg: implements:: [[openspec:store#Compaction is idempotent]]
// @tg: implements:: [[openspec:store#Compaction keeps the graph well-formed]]
pub fn retained(h: Timestamp, e: &Element) -> bool {
    match e.tx.end {
        None => true,
        Some(t) => h <= t,
    }
}

/// `max(clock, last + 1)` (`openspec:store#Transaction time`).
// @tg: implements:: [[openspec:store#Transaction time]]
pub fn tx_time(g: &[Element], clock: Timestamp) -> Timestamp {
    clock.max(last_tx(g) + 1)
}

/// A signed integer compared numerically, for the operation sort key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Num {
    Neg(u128),
    Pos(u128),
}

impl Ord for Num {
    fn cmp(&self, o: &Num) -> Ordering {
        match (self, o) {
            (Num::Neg(a), Num::Neg(b)) => b.cmp(a),
            (Num::Neg(_), Num::Pos(_)) => Ordering::Less,
            (Num::Pos(_), Num::Neg(_)) => Ordering::Greater,
            (Num::Pos(a), Num::Pos(b)) => a.cmp(b),
        }
    }
}
impl PartialOrd for Num {
    fn partial_cmp(&self, o: &Num) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

fn num(i: i128) -> Num {
    if i < 0 {
        Num::Neg(i.unsigned_abs())
    } else {
        Num::Pos(i as u128)
    }
}

fn bytes_k(k: &mut Vec<Num>, b: &[u8]) {
    k.push(Num::Pos(b.len() as u128));
    k.extend(b.iter().map(|x| Num::Pos(*x as u128)));
}

fn value_k(k: &mut Vec<Num>, v: &Value) {
    match v {
        Value::Bool(b) => k.extend([Num::Pos(0), Num::Pos(*b as u128)]),
        Value::Int(i) => k.extend([Num::Pos(1), num(*i as i128)]),
        Value::Dec(d) => k.extend([Num::Pos(2), num(d.mantissa), Num::Pos(d.scale as u128)]),
        Value::Str(s) => {
            k.push(Num::Pos(3));
            bytes_k(k, s.as_bytes())
        }
        Value::Bytes(b) => {
            k.push(Num::Pos(4));
            bytes_k(k, b)
        }
        Value::Time(t) => k.extend([Num::Pos(5), num(*t as i128)]),
        Value::Duration(d) => k.extend([Num::Pos(6), num(*d as i128)]),
        Value::Iri(s) => {
            k.push(Num::Pos(7));
            bytes_k(k, s.as_bytes())
        }
    }
}

fn interval_k(k: &mut Vec<Num>, i: &Interval) {
    k.push(num(i.start as i128));
    match i.end {
        None => k.push(Num::Pos(0)),
        Some(e) => k.extend([Num::Pos(1), num(e as i128)]),
    }
}

/// The structural sort key of an operation (`Op.key` in Lean, proved injective).
fn op_key(op: &Op) -> Vec<Num> {
    let mut k = Vec::new();
    match op {
        Op::Assert(n) => {
            k.extend([
                Num::Pos(0),
                Num::Pos(n.id.0),
                Num::Pos(n.home.0),
                Num::Pos(n.ty.0),
            ]);
            match &n.valid {
                None => k.push(Num::Pos(0)),
                Some(i) => {
                    k.push(Num::Pos(1));
                    interval_k(&mut k, i)
                }
            }
            match &n.link {
                None => k.push(Num::Pos(0)),
                Some((s, o)) => {
                    k.extend([Num::Pos(1), Num::Pos(s.0)]);
                    match o {
                        Term::Ref(i) => k.extend([Num::Pos(0), Num::Pos(i.0)]),
                        Term::Val(v) => {
                            k.push(Num::Pos(1));
                            value_k(&mut k, v)
                        }
                    }
                }
            }
        }
        Op::Retract(i) => k.extend([Num::Pos(1), Num::Pos(i.0)]),
    }
    k
}

// @tg: implements:: [[kernel-invariants#^delta-set]]
/// The normal form of a delta: sorted by the operation key, identical operations collapsed.
// @tg: implements:: [[openspec:kernel#Delta semantics]]
pub fn normalize(d: &[Op]) -> Delta {
    let mut v: Delta = d.to_vec();
    v.sort_by_cached_key(op_key);
    v.dedup();
    v
}

// @tg: implements:: [[kernel-invariants#^cascade]]
/// The cascade of retracting `r` in `g` (`kernel-invariants#^cascade`), with `r`, sorted.
// @tg: implements:: [[openspec:kernel#Cascading retract]]
pub fn cascade(g: &[Element], r: &[Id]) -> Vec<Id> {
    let live: Vec<&Element> = g.iter().filter(|e| e.live()).collect();
    let live_ids: HashSet<Id> = live.iter().map(|e| e.id).collect();
    let mut set: HashSet<Id> = HashSet::new();
    let mut out: Vec<Id> = Vec::new();
    for x in r.iter().filter(|x| live_ids.contains(x)) {
        if set.insert(*x) {
            out.push(*x);
        }
    }
    for _ in 0..live.len() + 1 {
        let new: Vec<Id> = dedup_ids(
            live.iter()
                .filter(|l| {
                    !set.contains(&l.id)
                        && match &l.link {
                            Some((s, o)) => {
                                set.contains(s)
                                    || matches!(o, Term::Ref(x) if set.contains(x) && !(l.ty == p::DOMAIN || l.ty == p::RANGE))
                            }
                            None => false,
                        }
                })
                .map(|l| l.id),
        );
        if new.is_empty() {
            break;
        }
        for x in new {
            set.insert(x);
            out.push(x);
        }
    }
    sort_ids(out)
}

/// A retract only closes the transaction interval of the live version.
// @tg: implements:: [[openspec:kernel#Immutability]]
fn close_at(c: &HashSet<Id>, t: Timestamp, e: &Element) -> Element {
    if e.live() && c.contains(&e.id) {
        Element {
            tx: Interval::new(e.tx.start, Some(t)),
            ..e.clone()
        }
    } else {
        e.clone()
    }
}

/* ---------- the candidate ---------- */

/// Everything a commit judges (`Cand` in Lean).
pub struct Cand {
    pub h: HashFn,
    pub g: Graph,
    pub t: Timestamp,
    pub d: Delta,
    pub r: Vec<Id>,
    /// The full retract set, cascade included (sorted).
    pub c: Vec<Id>,
    /// Resolved asserts that are not no-ops.
    pub n: Vec<Element>,
    pub noops: Vec<Id>,
    pub post: Graph,
    /// Live after the delta.
    pub pp: Present,
    /// Live before the delta.
    pub gg: Present,
    c_set: HashSet<Id>,
    /// Positions of every version of an id in `g` and in `post`.
    g_by_id: HashMap<Id, Vec<usize>>,
    post_by_id: HashMap<Id, Vec<usize>>,
    /// Positions of every Link version on a subject in `g` and in `post`.
    g_by_subject: HashMap<Id, Vec<usize>>,
    post_by_subject: HashMap<Id, Vec<usize>>,
    /// Types with an instance in some version of `g`.
    g_types: HashSet<Id>,
}

fn index_by_id(g: &[Element]) -> HashMap<Id, Vec<usize>> {
    let mut m: HashMap<Id, Vec<usize>> = HashMap::new();
    for (i, e) in g.iter().enumerate() {
        m.entry(e.id).or_default().push(i);
    }
    m
}

fn index_by_subject(g: &[Element]) -> HashMap<Id, Vec<usize>> {
    let mut m: HashMap<Id, Vec<usize>> = HashMap::new();
    for (i, e) in g.iter().enumerate() {
        if let Some(s) = e.subject() {
            m.entry(s).or_default().push(i);
        }
    }
    m
}

fn resolve_valid(content: bool, t: Timestamp, v: Option<Interval>) -> Interval {
    v.unwrap_or(if content {
        Interval::ALWAYS
    } else {
        Interval::from(t)
    })
}

/// Build the candidate of committing `d` on `g` at time `t`.
pub fn mk_cand(h: HashFn, g: &[Element], d: &[Op], t: Timestamp) -> Cand {
    let d = normalize(d);
    let asserts: Vec<&NewElement> = d
        .iter()
        .filter_map(|o| if let Op::Assert(n) = o { Some(n) } else { None })
        .collect();
    let r: Vec<Id> = d
        .iter()
        .filter_map(|o| {
            if let Op::Retract(i) = o {
                Some(*i)
            } else {
                None
            }
        })
        .collect();
    let c = cascade(g, &r);
    let c_set: HashSet<Id> = c.iter().copied().collect();
    let closed: Vec<Element> = g.iter().map(|e| close_at(&c_set, t, e)).collect();
    let skel = asserts.iter().map(|n| Element {
        id: n.id,
        home: n.home,
        ty: n.ty,
        link: n.link.clone(),
        valid: n.valid.unwrap_or(Interval::from(t)),
        tx: Interval::from(t),
    });
    let s0_list: Vec<Element> = closed
        .iter()
        .cloned()
        .chain(skel)
        .filter(|e| e.live())
        .collect();
    let s0 = Present::new(s0_list);
    let gg = Present::new(live_set(g));
    let m0 = |x: Id| s0.marks(x).to_vec();
    let resolved: Vec<Element> = asserts
        .iter()
        .map(|n| {
            let e0 = Element {
                id: n.id,
                home: n.home,
                ty: n.ty,
                link: n.link.clone(),
                valid: Interval::ALWAYS,
                tx: Interval::from(t),
            };
            let content = s0.is_content_addressed(&e0);
            Element {
                valid: resolve_valid(content, t, n.valid),
                ..e0
            }
        })
        .collect();
    let is_noop = |e: &Element| -> bool {
        s0.is_content_addressed(e)
            && !c_set.contains(&e.id)
            && match gg.find(e.id) {
                Some(old) => {
                    old.home == e.home
                        && old.ty == e.ty
                        && old.link == e.link
                        && old.valid == e.valid
                        && key_content(gg.links(), &m0, &|_| true, old)
                            == key_content(s0.links(), &m0, &|l: &Element| l.tx.start == t, e)
                }
                None => false,
            }
    };
    let noops = sort_ids(resolved.iter().filter(|e| is_noop(e)).map(|e| e.id));
    let mut n: Vec<Element> = Vec::new();
    let mut n_seen: HashSet<&Element> = HashSet::new();
    for e in resolved.iter().filter(|e| !is_noop(e)) {
        if n_seen.insert(e) {
            n.push(e.clone());
        }
    }
    let post: Graph = closed.into_iter().chain(n.iter().cloned()).collect();
    let pp = Present::new(live_set(&post));
    let g_by_id = index_by_id(g);
    let post_by_id = index_by_id(&post);
    let g_by_subject = index_by_subject(g);
    let post_by_subject = index_by_subject(&post);
    let g_types = g.iter().map(|e| e.ty).collect();
    Cand {
        h,
        g: g.to_vec(),
        t,
        d,
        r,
        c,
        n,
        noops,
        post,
        pp,
        gg,
        c_set,
        g_by_id,
        post_by_id,
        g_by_subject,
        post_by_subject,
        g_types,
    }
}

/* ---------- the rules ---------- */

fn malformed_el(s: &Present, e: &Element) -> bool {
    !(e.valid.nonempty()
        && match &e.link {
            None | Some((_, Term::Ref(_))) => true,
            Some((_, Term::Val(v))) => v.in_bounds() && !s.is_membership_type(e.ty),
        })
}

fn chain_atom(s: &Present, fuel: usize, x: Id) -> bool {
    let (mut x, mut fuel) = (x, fuel);
    loop {
        if fuel == 0 {
            return false;
        }
        match s.find(x) {
            None => return false,
            Some(e) => match e.subject() {
                None => return true,
                Some(sub) => {
                    x = sub;
                    fuel -= 1
                }
            },
        }
    }
}

fn dangling_of(s: &Present, e: &Element) -> Vec<Id> {
    let mut named = vec![e.ty, e.home];
    match &e.link {
        Some((sub, Term::Ref(o))) => named.extend([*sub, *o]),
        Some((sub, Term::Val(_))) => named.push(*sub),
        None => {}
    }
    let mut out: Vec<Id> = named.into_iter().filter(|x| !s.has(*x)).collect();
    if let Some(sub) = e.subject() {
        if s.has(sub) && !chain_atom(s, s.len() + 1, sub) {
            out.push(sub);
        }
    }
    out
}

fn link_ends(e: &Element) -> (Id, Id) {
    match &e.link {
        Some((s, Term::Ref(o))) => (*s, *o),
        _ => (Id(0), Id(0)),
    }
}

fn scc_rep(s: &Present, x: Id) -> Id {
    s.supers(x)
        .into_iter()
        .filter(|y| s.descends(x, *y) && s.descends(*y, x))
        .fold(x, |m, y| if y.0 < m.0 { y } else { m })
}

fn version_at<'a>(
    g: &'a [Element],
    by_id: &HashMap<Id, Vec<usize>>,
    x: Id,
    t: Timestamp,
) -> Option<&'a Element> {
    by_id
        .get(&x)
        .into_iter()
        .flatten()
        .map(|&i| &g[i])
        .find(|v| v.tx.contains(t))
}

fn exceeded(
    post: &[Element],
    by_id: &HashMap<Id, Vec<usize>>,
    s: &Present,
    e: &Element,
) -> Vec<Id> {
    let Some((sub, o)) = &e.link else {
        return vec![];
    };
    let within = |x: Id, valid_too: bool| match version_at(post, by_id, x, e.tx.start) {
        Some(v) => (!valid_too || e.valid.sub(&v.valid)) && e.tx.sub(&v.tx),
        None => false,
    };
    let key = s.is_key_link(e);
    let mut out = vec![];
    if !within(*sub, true) {
        out.push(*sub);
    }
    if let Term::Ref(x) = o {
        if !within(*x, !key) {
            out.push(*x);
        }
    }
    out
}

fn marked_type(s: &Present, e: &Element) -> Option<Id> {
    if e.ty == p::KEY {
        e.subject()
    } else if e.ty == p::CARD {
        let k = s.find(e.subject()?)?;
        if k.ty == p::KEY {
            k.subject()
        } else {
            None
        }
    } else {
        None
    }
}

/// `kernel-invariants#^key-hash` for one element.
fn key_hash_ok(h: HashFn, s: &Present, e: &Element) -> bool {
    let m = |x: Id| s.marks(x).to_vec();
    let marked_ok = match &e.link {
        Some(_) => !s.is_marked_link_type(e.ty) || s.is_key_link(e),
        None => true,
    };
    let counts_ok = s.marks(e.ty).iter().all(|l| {
        let n = s.links_on(e.id).filter(|x| x.ty == *l).count() as u128;
        let (lo, hi) = mark_card(s, e.ty, *l);
        lo <= n && hi.is_none_or(|h| n <= h)
    });
    let id_ok = if e.is_atom() && !s.marks(e.ty).is_empty() {
        e.valid == Interval::ALWAYS
            && e.id
                == identity::content_id(
                    h,
                    e.home,
                    e.ty,
                    &entries_f(s.links(), &m, &|_| true, s.len() + 1, e.id, e.ty),
                )
    } else if s.is_key_link(e) {
        e.valid == Interval::ALWAYS
            && match e.subject() {
                Some(sub) => {
                    matches!(s.find(sub), Some(se) if se.home == e.home)
                        && e.id
                            == identity::key_link_id(
                                h,
                                sub,
                                &key_entry_of(s.links(), &m, &|_| true, e),
                            )
                }
                None => false,
            }
    } else {
        true
    };
    marked_ok && counts_ok && id_ok
}

impl Cand {
    /// Asserted elements evaluated by the rules after `malformed` and `dangling-ref`.
    fn n_prime(&self) -> Vec<&Element> {
        self.n
            .iter()
            .filter(|e| !malformed_el(&self.pp, e) && dangling_of(&self.pp, e).is_empty())
            .collect()
    }

    fn survivors(&self, f: impl Fn(&Element) -> bool) -> Vec<Id> {
        self.gg
            .elems
            .iter()
            .filter(|y| !self.c_set.contains(&y.id) && f(y))
            .map(|y| y.id)
            .collect()
    }

    fn frozen_blockers(&self, root: Id, inst: &dyn Fn(Id) -> bool, s: &Element) -> Vec<Id> {
        let a = link_ends(s).0;
        dedup_ids(self.gg.elems.iter().map(|e| e.id))
            .into_iter()
            .filter(|t| {
                (self.gg.descends(*t, a) || self.pp.descends(*t, a))
                    && self.gg.descends(*t, root) != self.pp.descends(*t, root)
                    && inst(*t)
            })
            .collect()
    }

    /// Every kernel violation of the candidate, as a set.
    // @tg: implements:: [[openspec:store#Invariant violations are reported precisely]]
    pub fn violations(&self) -> Vec<Violation> {
        let (pp, gg) = (&self.pp, &self.gg);
        let n1 = self.n_prime();
        let mut v: Vec<Violation> = Vec::new();
        let g_versions = |x: Id| {
            self.g_by_id
                .get(&x)
                .into_iter()
                .flatten()
                .map(|&i| &self.g[i])
        };
        let g_live = |x: Id| g_versions(x).any(|e| e.live());

        // unknown-id
        // @tg: implements:: [[kernel-invariants#^unknown-id]]
        // @tg: implements:: [[openspec:kernel#Retract needs a live element]]
        for r in &self.r {
            if !g_live(*r) {
                v.push(kv(RuleId::UnknownId, *r, [], None));
            }
        }
        // malformed, dangling-ref
        // @tg: implements:: [[kernel-invariants#^malformed]]
        // @tg: implements:: [[kernel-invariants#^dangling-ref]]
        // @tg: implements:: [[openspec:kernel#Reference integrity]]
        for e in &self.n {
            if malformed_el(pp, e) {
                v.push(kv(RuleId::Malformed, e.id, [], None));
            } else {
                let d = dangling_of(pp, e);
                if !d.is_empty() {
                    v.push(kv(RuleId::DanglingRef, e.id, d, None));
                }
            }
        }
        // id-kind
        // @tg: implements:: [[kernel-invariants#^id-kind]]
        // @tg: implements:: [[openspec:kernel#Id kinds]]
        for e in &n1 {
            if pp.is_content_addressed(e) != e.id.is_hashed() {
                v.push(kv(RuleId::IdKind, e.id, [], None));
            }
        }
        // layer
        // @tg: implements:: [[kernel-invariants#^layer]]
        for e in &n1 {
            if !layer_ok(pp, e) {
                v.push(kv(RuleId::Layer, e.id, [e.ty], None));
            }
        }
        // prelude
        // @tg: implements:: [[kernel-invariants#^prelude]]
        // @tg: implements:: [[openspec:kernel#Closed Meta]]
        for x in &self.c {
            if x.is_reserved() {
                v.push(kv(RuleId::Prelude, *x, [], None));
            }
        }
        for e in &n1 {
            if e.id.is_reserved() || e.subject().is_some_and(|s| s.is_reserved()) {
                v.push(kv(RuleId::Prelude, e.id, [], None));
            }
        }
        // meta-shape
        // @tg: implements:: [[kernel-invariants#^meta-shape]]
        for e in &n1 {
            if needs_shape(pp, e) && !shape_ok(pp, e) {
                v.push(kv(RuleId::MetaShape, e.id, [], None));
            }
        }
        // sub-cycle
        // @tg: implements:: [[kernel-invariants#^sub-cycle]]
        // @tg: implements:: [[openspec:kernel#Subtype acyclicity]]
        {
            let on_cycle: Vec<&Element> = pp
                .elems
                .iter()
                .filter(|e| e.ty == p::SUB_OF && matches!(e.link, Some((_, Term::Ref(_)))))
                .filter(|l| {
                    let (s, o) = link_ends(l);
                    pp.descends(o, s)
                })
                .collect();
            let reps = dedup_ids(on_cycle.iter().map(|l| scc_rep(pp, link_ends(l).0)));
            for r in reps {
                let ids = sort_ids(
                    on_cycle
                        .iter()
                        .filter(|l| scc_rep(pp, link_ends(l).0) == r)
                        .map(|l| l.id),
                );
                if let Some((first, rest)) = ids.split_first() {
                    v.push(kv(RuleId::SubCycle, *first, rest.to_vec(), None));
                }
            }
        }
        // home
        // @tg: implements:: [[kernel-invariants#^home]]
        for e in &n1 {
            if !home_ok(pp, e) {
                v.push(kv(RuleId::Home, e.id, [e.home], None));
            }
        }
        // home-in-use
        // @tg: implements:: [[kernel-invariants#^home-in-use]]
        // @tg: implements:: [[openspec:kernel#Home in use]]
        for x in &self.c {
            if gg.is_context(*x) {
                let bs = self.survivors(|y| y.home == *x && y.id != *x);
                if !bs.is_empty() {
                    v.push(kv(RuleId::HomeInUse, *x, bs, Some(*x)));
                }
            }
        }
        // member-type, context-type
        // @tg: implements:: [[kernel-invariants#^member-type]]
        // @tg: implements:: [[kernel-invariants#^context-type]]
        let changed: Vec<&Element> = n1
            .iter()
            .copied()
            .filter(|e| e.ty == p::SUB_OF)
            .chain(
                gg.elems
                    .iter()
                    .filter(|e| e.ty == p::SUB_OF && self.c_set.contains(&e.id)),
            )
            .collect();
        // @tg: implements:: [[openspec:kernel#Membership types are frozen while in use]]
        for s in &changed {
            let bs = self.frozen_blockers(
                p::MEMBERSHIP,
                &|t| pp.elems.iter().any(|l| l.is_link() && l.ty == t),
                s,
            );
            if !bs.is_empty() {
                v.push(kv(RuleId::MemberType, s.id, bs, None));
            }
        }
        // @tg: implements:: [[openspec:kernel#Context types are frozen while in use]]
        for s in &changed {
            let bs = self.frozen_blockers(p::CONTEXT, &|t| pp.elems.iter().any(|l| l.ty == t), s);
            if !bs.is_empty() {
                v.push(kv(RuleId::ContextType, s.id, bs, None));
            }
        }
        // containment
        // @tg: implements:: [[kernel-invariants#^containment]]
        // @tg: implements:: [[openspec:kernel#Lifetime containment]]
        for e in &n1 {
            let x = exceeded(&self.post, &self.post_by_id, pp, e);
            if !x.is_empty() {
                v.push(kv(RuleId::Containment, e.id, x, None));
            }
        }
        // type-in-use
        // @tg: implements:: [[kernel-invariants#^type-in-use]]
        // @tg: implements:: [[openspec:kernel#Type in use]]
        for x in &self.c {
            if gg.is_type(*x) {
                let bs = self.survivors(|y| {
                    y.ty == *x
                        || ((y.ty == p::DOMAIN || y.ty == p::RANGE)
                            && y.object() == Some(&Term::Ref(*x)))
                });
                if !bs.is_empty() {
                    v.push(kv(RuleId::TypeInUse, *x, bs, None));
                }
            }
        }
        // key-mark
        // @tg: implements:: [[kernel-invariants#^key-mark]]
        // @tg: implements:: [[openspec:kernel#Key marks]]
        {
            let blocked = |e: &Element, asserted: bool, t: Id| -> bool {
                self.g_types.contains(&t)
                    || (asserted
                        && e.ty == p::KEY
                        && match e.object_ref() {
                            Some(l) => pp
                                .elems
                                .iter()
                                .any(|x| x.is_link() && x.ty == l && !pp.is_key_link(x)),
                            None => false,
                        })
            };
            let changed: Vec<(&Element, bool, Option<Id>)> = n1
                .iter()
                .map(|e| (*e, true, marked_type(pp, e)))
                .chain(
                    gg.elems
                        .iter()
                        .filter(|e| self.c_set.contains(&e.id))
                        .map(|e| (e, false, marked_type(gg, e))),
                )
                .collect();
            for (e, asserted, t) in changed {
                if let Some(t) = t {
                    if blocked(e, asserted, t) {
                        v.push(kv(RuleId::KeyMark, e.id, [t], None));
                    }
                }
            }
        }
        // key-hash
        // @tg: implements:: [[kernel-invariants#^key-hash]]
        // @tg: implements:: [[openspec:kernel#Content-addressed identity]]
        // @tg: implements:: [[openspec:kernel#Key-link counts]]
        for e in &n1 {
            if !key_hash_ok(self.h, pp, e) {
                v.push(kv(RuleId::KeyHash, e.id, [], None));
            }
        }
        // id-collision
        // @tg: implements:: [[kernel-invariants#^id-collision]]
        // @tg: implements:: [[openspec:kernel#Content id collisions are detected]]
        {
            let marks = |x: Id| pp.marks(x).to_vec();
            let g = Links {
                elems: &self.g,
                by_subject: &self.g_by_subject,
            };
            let post = Links {
                elems: &self.post,
                by_subject: &self.post_by_subject,
            };
            for e in &n1 {
                if pp.is_content_addressed(e) && self.g_by_id.contains_key(&e.id) {
                    let mine = key_content(post, &marks, &|l: &Element| l.tx.start == self.t, e);
                    let clash = g_versions(e.id).any(|old| {
                        key_content(g, &marks, &|l: &Element| l.tx.start == old.tx.start, old)
                            != mine
                    });
                    if clash {
                        v.push(kv(RuleId::IdCollision, e.id, [], None));
                    }
                }
            }
        }
        // key-stable
        // @tg: implements:: [[kernel-invariants#^key-stable]]
        // @tg: implements:: [[openspec:kernel#Key stability]]
        {
            let n_ids: HashSet<Id> = self.n.iter().map(|e| e.id).collect();
            for e in &n1 {
                if let Some(s) = e.subject() {
                    if pp.is_key_link(e) && !n_ids.contains(&s) {
                        v.push(kv(RuleId::KeyStable, e.id, [s], None));
                    }
                }
            }
            for e in gg.elems.iter().filter(|e| self.c_set.contains(&e.id)) {
                if let Some(s) = e.subject() {
                    if gg.is_key_link(e) && !self.c_set.contains(&s) {
                        v.push(kv(RuleId::KeyStable, e.id, [s], None));
                    }
                }
            }
        }
        // duplicate-id
        // @tg: implements:: [[kernel-invariants#^duplicate-id]]
        // @tg: implements:: [[openspec:kernel#Id uniqueness]]
        let mut asserted: HashMap<Id, usize> = HashMap::new();
        for e in &n1 {
            *asserted.entry(e.id).or_default() += 1;
        }
        for x in dedup_ids(n1.iter().map(|e| e.id)) {
            if (g_live(x) && !self.c_set.contains(&x)) || asserted[&x] > 1 {
                v.push(kv(RuleId::DuplicateId, x, [], None));
            }
        }
        // no-update
        // @tg: implements:: [[kernel-invariants#^no-update]]
        // @tg: implements:: [[openspec:kernel#Re-assertion creates a version]]
        for e in &n1 {
            if g_versions(e.id)
                .any(|old| !(old.home == e.home && old.ty == e.ty && old.link == e.link))
            {
                v.push(kv(RuleId::NoUpdate, e.id, [], None));
            }
        }
        sort_violations(v)
    }

    /// Ids asserted by `n`, sorted.
    pub fn asserted(&self) -> Vec<Id> {
        sort_ids(self.n.iter().map(|e| e.id))
    }

    /// The delta handed to a checker: the normalised delta plus the cascaded retracts.
    pub fn checker_delta(&self) -> Delta {
        let mut d = self.d.clone();
        let asked: HashSet<Id> = self.r.iter().copied().collect();
        for x in &self.c {
            if !asked.contains(x) {
                d.push(Op::Retract(*x));
            }
        }
        d
    }
}

/* ---------- well-formedness, for tests ---------- */

/// The executable well-formedness check (`WF.check` in Lean), for tests.
pub fn wf_check(h: HashFn, g: &[Element]) -> Result<(), String> {
    let s = Present::new(live_set(g));
    for pe in crate::vocab::base() {
        if !g.contains(&pe) {
            return Err(format!("base element {:?} missing", pe.id));
        }
    }
    let mut live_ids = HashSet::new();
    for e in &s.elems {
        if !live_ids.insert(e.id) {
            return Err(format!("{:?} has two live versions", e.id));
        }
    }
    let by_id = index_by_id(g);
    for e in &s.elems {
        let checks: [(&str, bool); 9] = [
            ("malformed", !malformed_el(&s, e)),
            ("dangling-ref", dangling_of(&s, e).is_empty()),
            ("layer", layer_ok(&s, e)),
            ("home", home_ok(&s, e)),
            ("containment", exceeded(g, &by_id, &s, e).is_empty()),
            (
                "prelude",
                is_prelude_id(e.id) || !e.id.is_reserved() || crate::vocab::is_shipped_element(e),
            ),
            (
                "meta-shape",
                is_prelude_id(e.id) || !needs_shape(&s, e) || shape_ok(&s, e),
            ),
            (
                "id-kind",
                is_prelude_id(e.id) || s.is_content_addressed(e) == e.id.is_hashed(),
            ),
            ("key-hash", is_prelude_id(e.id) || key_hash_ok(h, &s, e)),
        ];
        if let Some((rule, _)) = checks.iter().find(|(_, ok)| !ok) {
            return Err(format!("element {:?} breaks {rule}: {e:?}", e.id));
        }
    }
    for l in s.elems.iter().filter(|e| e.ty == p::SUB_OF) {
        let (a, b) = link_ends(l);
        if l.object_ref().is_some() && s.descends(b, a) {
            return Err(format!("sub_of cycle through {:?}", l.id));
        }
    }
    Ok(())
}

/* ---------- views ---------- */

/// The elements of `g` visible in the view `a` (`AsOf::Now` is the live set).
pub fn view(g: &[Element], a: AsOf) -> Vec<Element> {
    g.iter().filter(|e| a.visible(e)).cloned().collect()
}

// @tg: implements:: [[openspec:kernel#Global view]]
/// The scan semantics of `ScanPattern.matches` over the visible set `v`.
pub fn matches(v: &Present, pat: &ScanPattern, e: &Element) -> bool {
    pat.shape.is_none_or(|s| match s {
        Shape::Atom => e.is_atom(),
        Shape::Link => e.is_link(),
    }) && pat.home.is_none_or(|h| e.home == h)
        && pat.ty.is_none_or(|t| match t {
            TyFilter::Exact(t) => e.ty == t,
            TyFilter::WithSubtypes(t) => v.descends(e.ty, t),
        })
        && pat.subject.is_none_or(|s| e.subject() == Some(s))
        && pat.object.as_ref().is_none_or(|o| e.object() == Some(o))
        && pat.member_of.is_none_or(|m| member(v, m, e.id))
}

/// Reference scan over a list of versions (used by tests and the post-delta view).
pub fn scan_list(g: &[Element], a: AsOf, pat: &ScanPattern) -> Vec<Element> {
    let v = Present::new(view(g, a));
    v.elems
        .iter()
        .filter(|e| matches(&v, pat, e))
        .cloned()
        .collect()
}

/* ---------- commit ---------- */

/// A delta the kernel has checked. Only `commit` can construct one, so a store
/// cannot apply an unchecked delta.
// @tg: implements:: [[openspec:store#Commit order is fixed by the kernel]]
pub struct CheckedDelta {
    pub(crate) closes: Vec<Id>,
    pub(crate) versions: Vec<Element>,
    pub(crate) t: Timestamp,
    pub(crate) checker: String,
}

impl CheckedDelta {
    /// Ids whose live version closes at `t` (cascade included).
    pub fn closes(&self) -> &[Id] {
        &self.closes
    }
    /// New versions, each with transaction interval `[t, ∞)`, in order.
    pub fn versions(&self) -> &[Element] {
        &self.versions
    }
    pub fn tx(&self) -> Timestamp {
        self.t
    }
    /// The name of the Checker that judged the commit; the store records it
    /// as its last checker (`openspec:store#Commits record their checker`).
    pub fn checker(&self) -> &str {
        &self.checker
    }
}

/// The outcome of evaluating a delta, before the store applies it.
pub enum Evaluated {
    /// Nothing changes; the result carries the last commit's time and the no-ops.
    Unchanged(crate::store::CommitResult),
    Apply(CheckedDelta, crate::store::CommitResult),
}

// @tg: implements:: [[openspec:kernel#Well-formed graphs]]
/// The pure part of commit: normalise, cascade, check every kernel rule.
pub fn evaluate(
    h: HashFn,
    g: &[Element],
    d: &[Op],
    clock: Timestamp,
) -> Result<(Cand, bool), Vec<Violation>> {
    evaluate_after(h, g, last_tx(g), d, clock)
}

/// [`evaluate`] on a graph whose last commit was at `last`.
fn evaluate_after(h: HashFn, g: &[Element], last: Timestamp, d: &[Op], clock: Timestamp) -> Result<(Cand, bool), Vec<Violation>> {
    let c = mk_cand(h, g, d, clock.max(last + 1));
    let vs = c.violations();
    if !vs.is_empty() {
        return Err(vs);
    }
    let changes = !(c.n.is_empty() && c.c.is_empty());
    Ok((c, changes))
}

/// Pure commit over a list of versions (the Lean `commit`), for tests and replay.
pub fn commit_graph(
    h: HashFn,
    g: &[Element],
    d: &[Op],
    clock: Timestamp,
) -> Result<(Graph, crate::store::CommitResult), Vec<Violation>> {
    let (c, changes) = evaluate(h, g, d, clock)?;
    if !changes {
        let last = last_tx(g);
        return Ok((
            g.to_vec(),
            crate::store::CommitResult {
                tx: last,
                asserted: vec![],
                retracted: vec![],
                noops: c.noops,
                checker: crate::store::NONE_CHECKER.to_string(),
            },
        ));
    }
    let r = crate::store::CommitResult {
        tx: c.t,
        asserted: c.asserted(),
        retracted: c.c.clone(),
        noops: c.noops.clone(),
        checker: crate::store::NONE_CHECKER.to_string(),
    };
    Ok((c.post, r))
}

/// The transaction time of the last commit of `g`, `None` for a graph that
/// holds only the prelude (every commit's time is at least 1).
pub fn last_commit(g: &[Element]) -> Option<Timestamp> {
    after_prelude(last_tx(g))
}

fn after_prelude(t: Timestamp) -> Option<Timestamp> {
    (t > p::PRELUDE_TX.start).then_some(t)
}

/// The candidate of `tx` with every kernel rule checked, whether it changes a
/// version, and the time of the last commit. The candidate holds what the
/// kernel and `checker` need to read, and the whole graph if either needs it.
// @tg: implements:: [[decisions#A commit reads what its delta reaches]]
fn candidate<T: crate::store::WriteTx>(
    tx: &T,
    checker: &dyn crate::store::Checker,
) -> Result<(Cand, bool, Timestamp), crate::store::CommitError> {
    use crate::store::{CommitError, PostDeltaView, Reads};
    let (h, d, clock) = (tx.hash(), tx.delta(), tx.clock_now());
    if let Some(ix) = tx.index() {
        let last = ix.last_tx();
        if let Some(mut near) = Nearby::of(ix, d).map_err(CommitError::Storage)? {
            let (c, changes) = evaluate_after(h, &near.graph(), last, d, clock).map_err(CommitError::Violations)?;
            let reads = checker.reads(&PostDeltaView::new(&c, tx.store_id(), after_prelude(last), tx.last_checker()));
            match reads {
                Reads::Nearby => return Ok((c, changes, last)),
                Reads::Contexts(ms) => {
                    if near.add_contexts(&ms).map_err(CommitError::Storage)? {
                        let (c, changes) =
                            evaluate_after(h, &near.graph(), last, d, clock).map_err(CommitError::Violations)?;
                        return Ok((c, changes, last));
                    }
                }
                Reads::Whole => {}
            }
        }
    }
    let g = tx.snapshot().map_err(CommitError::Storage)?;
    let (c, changes) = evaluate(h, &g, d, clock).map_err(CommitError::Violations)?;
    let last = last_tx(&g);
    Ok((c, changes, last))
}

/// The outcome of a zero-commit dry run ([`dry_run`] or [`dry_run_view`]):
/// holds the validated candidate graph so callers can inspect the would-be
/// [`crate::store::CommitResult`] and run read queries over its hypothetical
/// [`crate::store::PostDeltaView`] without mutating the store.
pub struct DryRun {
    cand: Cand,
    store: crate::store::StoreId,
    last_commit: Option<Timestamp>,
    last_checker: Option<String>,
    changes: bool,
    result: crate::store::CommitResult,
}

impl std::fmt::Debug for DryRun {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DryRun")
            .field("store", &self.store)
            .field("changes", &self.changes)
            .field("result", &self.result)
            .finish()
    }
}

impl DryRun {
    /// The commit result the delta would produce if committed.
    pub fn result(&self) -> &crate::store::CommitResult {
        &self.result
    }
    /// Whether the delta would assert or retract at least one Element.
    pub fn changes(&self) -> bool {
        self.changes
    }
    /// The validated candidate (`Cand`), including live sets before and after.
    pub fn candidate(&self) -> &Cand {
        &self.cand
    }
    /// A read-only view of the hypothetical post-delta state (`ReadView + Sync`),
    /// suitable for running `metastrudel-query` or `Reasoner` queries without committing.
    pub fn view(&self) -> crate::store::PostDeltaView<'_> {
        crate::store::PostDeltaView::new(
            &self.cand,
            self.store,
            self.last_commit,
            self.last_checker.clone(),
        )
    }
}

fn build_dry_run(
    g: &[Element],
    c: Cand,
    changes: bool,
    store: crate::store::StoreId,
    base: Option<Timestamp>,
    last_checker: Option<String>,
    checker: &dyn crate::store::Checker,
) -> Result<DryRun, crate::store::CommitError> {
    use crate::store::{CommitError, CommitResult, PostDeltaView};
    let checker_delta = c.checker_delta();
    let view = PostDeltaView::new(&c, store, base, last_checker.clone());
    let vs = checker.check(&view, &checker_delta).map_err(CommitError::Check)?;
    if !vs.is_empty() {
        return Err(CommitError::Violations(sort_violations(vs)));
    }
    let name = checker.name().to_string();
    let result = if !changes {
        CommitResult {
            tx: last_tx(g),
            asserted: vec![],
            retracted: vec![],
            noops: c.noops.clone(),
            checker: name,
        }
    } else {
        CommitResult {
            tx: c.t,
            asserted: c.asserted(),
            retracted: c.c.clone(),
            noops: c.noops.clone(),
            checker: name,
        }
    };
    Ok(DryRun {
        cand: c,
        store,
        last_commit: base,
        last_checker,
        changes,
        result,
    })
}

/// Evaluate a write transaction's delta against the kernel and `checker`
/// without applying it or advancing transaction time. Drops `tx` immediately
/// so the store's writer slot is released with nothing written, and never
/// notifies `checker.committed`.
///
/// The verdict is identical to [`commit`] over the same transaction. On
/// success, [`DryRun::view`] exposes the hypothetical post-delta graph for
/// read-only queries (e.g. agent "what-if" hypothesis checks).
// @tg: implements:: [[decisions#Zero-commit dry runs expose the post-delta view]]
pub fn dry_run<T: crate::store::WriteTx>(
    tx: T,
    checker: &dyn crate::store::Checker,
) -> Result<DryRun, crate::store::CommitError> {
    use crate::store::CommitError;
    let g = tx.snapshot().map_err(CommitError::Storage)?;
    let (c, changes) =
        evaluate(tx.hash(), &g, tx.delta(), tx.clock_now()).map_err(CommitError::Violations)?;
    let store = tx.store_id();
    let base = last_commit(&g);
    let last_checker = tx.last_checker();
    drop(tx);
    build_dry_run(&g, c, changes, store, base, last_checker, checker)
}

/// Lock-free hypothetical evaluation of `delta` over any [`crate::store::ReadView`]
/// (including historical `AsOf` views), without opening a write transaction.
///
/// Judges against the Elements visible in `view` (not retracted history) with
/// `last_checker = None`, so stateful checkers run a full check. When sharing a
/// cached checker such as `FastChecker::new()` with live commits, pass an
/// uncached checker (`FastChecker::without_cache()`) to avoid disturbing its
/// cache.
// @tg: implements:: [[decisions#Zero-commit dry runs expose the post-delta view]]
pub fn dry_run_view(
    view: &dyn crate::store::ReadView,
    hash: HashFn,
    delta: &[Op],
    clock: Timestamp,
    checker: &dyn crate::store::Checker,
) -> Result<DryRun, crate::store::CommitError> {
    use crate::store::{CommitError, StoreId};
    let mut g = view
        .scan_all(&ScanPattern::default())
        .map_err(CommitError::Storage)?;
    g.sort_by_key(|e| (e.tx.start, e.id));
    let (c, changes) = evaluate(hash, &g, delta, clock).map_err(CommitError::Violations)?;
    let base = last_commit(&g);
    build_dry_run(&g, c, changes, StoreId::fresh(), base, None, checker)
}

/// The single commit driver (design D6): normalise, cascade, check the kernel
/// rules over one post-delta view, run the checker over the same view, then
/// let the store apply the checked delta. Nothing is written on any violation,
/// on a failed read (`CommitError::Storage`) or on a checker error
/// (`CommitError::Check`). The kernel reads retained versions only, those near
/// the delta where they decide it (`candidate`), and the transaction time comes
/// from the last commit (add-persistent-stores D3). After a commit that changed a version, the checker is notified
/// (`Checker::committed`); a rejected or unchanged commit is not.
// @tg: implements:: [[openspec:store#Commit order is fixed by the kernel]]
// @tg: implements:: [[openspec:store#Atomic commit]]
// @tg: implements:: [[openspec:store#Checker sees the commits it builds on]]
// @tg: implements:: [[openspec:store#Commits record their checker]]
// @tg: implements:: [[openspec:store#Commits after compaction]]
// @tg: implements:: [[openspec:store#Transaction time]]
// @tg: implements:: [[openspec:store#Checker errors abort the commit]]
pub fn commit<T: crate::store::WriteTx>(
    tx: T,
    checker: &dyn crate::store::Checker,
) -> Result<crate::store::CommitResult, crate::store::CommitError> {
    use crate::store::{CommitError, CommitNotice, CommitResult, PostDeltaView};
    let (c, changes, last) = candidate(&tx, checker)?;
    let store = tx.store_id();
    let base = after_prelude(last);
    let last_checker = tx.last_checker();
    let checker_delta = c.checker_delta();
    let view = PostDeltaView::new(&c, store, base, last_checker);
    let vs = checker.check(&view, &checker_delta).map_err(CommitError::Check)?;
    if !vs.is_empty() {
        return Err(CommitError::Violations(sort_violations(vs)));
    }
    let name = checker.name().to_string();
    if !changes {
        return Ok(CommitResult {
            tx: last,
            asserted: vec![],
            retracted: vec![],
            noops: c.noops,
            checker: name,
        });
    }
    let result = CommitResult {
        tx: c.t,
        asserted: c.asserted(),
        retracted: c.c.clone(),
        noops: c.noops.clone(),
        checker: name.clone(),
    };
    let checked = CheckedDelta {
        closes: c.c,
        versions: c.n,
        t: c.t,
        checker: name,
    };
    tx.apply(checked).map_err(CommitError::Storage)?;
    checker.committed(&CommitNotice {
        store,
        base,
        result: result.clone(),
    });
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::identity::{content_id, key_link_id, weak8};

    fn atom(id: u128, home: Id, ty: Id) -> Op {
        Op::Assert(NewElement {
            id: Id(id),
            home,
            ty,
            link: None,
            valid: None,
        })
    }
    fn link(id: u128, ty: Id, s: Id, o: Term) -> Op {
        Op::Assert(NewElement {
            id: Id(id),
            home: p::ROOT,
            ty,
            link: Some((s, o)),
            valid: None,
        })
    }

    const MONEY: Id = Id(70007);
    const AMOUNT: Id = Id(70008);
    const SHOP: Id = Id(70013);

    fn money(h: HashFn, amt: i128) -> (Id, Delta) {
        let e = KeyEntry {
            ty: AMOUNT,
            object: Term::Val(Value::dec(amt, 0)),
            subs: vec![],
        };
        let id = content_id(h, SHOP, MONEY, std::slice::from_ref(&e));
        let kl = key_link_id(h, id, &e);
        let d = vec![
            Op::Assert(NewElement {
                id,
                home: SHOP,
                ty: MONEY,
                link: None,
                valid: None,
            }),
            Op::Assert(NewElement {
                id: kl,
                home: SHOP,
                ty: AMOUNT,
                link: Some((id, e.object.clone())),
                valid: None,
            }),
        ];
        (id, d)
    }

    // @tg: verifies:: [[openspec:kernel#Content id collisions are detected#Colliding content is rejected]] {level: unit}
    #[test]
    fn colliding_content_is_rejected() {
        let h: HashFn = weak8;
        let schema = vec![
            atom(70007, p::ROOT, p::TYPE),
            atom(70008, p::ROOT, p::ATTRIBUTE),
            atom(70013, p::ROOT, p::CONTEXT),
            link(70100, p::KEY, MONEY, Term::Ref(AMOUNT)),
        ];
        let (first, d1) = money(h, 1);
        let (amt, (second, d2)) = (2..10_000)
            .map(|a| (a, money(h, a)))
            .find(|(_, (id, _))| *id == first)
            .expect("a weak8 collision");
        assert_ne!(amt, 1);
        let (g, _) = commit_graph(h, &crate::vocab::base(), &schema, 100).unwrap();
        let (g, _) = commit_graph(h, &g, &d1, 200).unwrap();
        let vs = commit_graph(h, &g, &d2, 300).unwrap_err();
        assert!(
            vs.iter()
                .any(|v| v.rule == "id-collision" && v.elements == vec![second]),
            "{vs:?}"
        );
    }

    #[test]
    fn wf_check_rejects_broken_graphs() {
        let h: HashFn = crate::identity::blake3;
        let mut g = crate::vocab::base();
        assert!(wf_check(h, &g).is_ok());
        // an element whose home is not a context
        g.push(Element {
            id: Id(70_000),
            home: Id(70_001),
            ty: p::TYPE,
            link: None,
            valid: Interval::from(1),
            tx: Interval::from(1),
        });
        g.push(Element {
            id: Id(70_001),
            home: p::ROOT,
            ty: Id(70_000),
            link: None,
            valid: Interval::from(1),
            tx: Interval::from(1),
        });
        assert!(wf_check(h, &g).unwrap_err().contains("home"));
        // a missing prelude element
        assert!(wf_check(h, &crate::vocab::base()[1..]).is_err());
        // two live versions of one id
        let mut d = crate::vocab::base();
        d.push(d[1].clone());
        assert!(wf_check(h, &d).is_err());
        // a sub_of cycle
        let mut c = crate::vocab::base();
        let a = |id: u128| Element {
            id: Id(id),
            home: p::ROOT,
            ty: p::TYPE,
            link: None,
            valid: Interval::from(1),
            tx: Interval::from(1),
        };
        let l = |id: u128, x: u128, y: u128| Element {
            id: Id(id),
            home: p::ROOT,
            ty: p::SUB_OF,
            link: Some((Id(x), Term::Ref(Id(y)))),
            valid: Interval::from(1),
            tx: Interval::from(1),
        };
        c.extend([
            a(70_010),
            a(70_011),
            l(70_012, 70_010, 70_011),
            l(70_013, 70_011, 70_010),
        ]);
        assert!(wf_check(h, &c).unwrap_err().contains("cycle"));
    }

    #[test]
    fn rule_names_are_disjoint_and_indexed() {
        assert!(RuleId::ALL
            .iter()
            .all(|k| TypingRuleId::from_name(k.name()).is_none()));
        let names: HashSet<&str> = TypingRuleId::ALL.iter().map(|r| r.name()).collect();
        assert_eq!(names.len(), 10);
        for r in RuleId::ALL
            .map(Rule::Kernel)
            .into_iter()
            .chain(TypingRuleId::ALL.map(Rule::Typing))
        {
            assert_eq!(Rule::from_name(r.name()), Some(r));
        }
        assert_eq!(Rule::Typing(TypingRuleId::AllowedType).index(), 20);
        assert!(
            Rule::Kernel(RuleId::NoUpdate).index()
                < Rule::Typing(TypingRuleId::AllowedType).index()
        );
    }

    // @tg: verifies:: [[openspec:certified-checking#External predicate#Well-formed commit-mode predicate]] {level: unit}
    // A shipped link type is Meta, so the `chk:mode` Link on an `external` Link (whose subject is a
    // Type, so a Schema Element) passes the `layer` rule.
    #[test]
    fn mode_link_on_an_external_link_is_layer_ok() {
        let h: HashFn = crate::identity::blake3;
        let base = vec![
            atom(70000, p::ROOT, p::TYPE),  // Email
            atom(70001, p::ROOT, p::TYPE),  // the checking predicate's atom
        ];
        let (g, _) = commit_graph(h, &crate::vocab::base(), &base, 100).unwrap();
        let ext = link(70002, p::EXTERNAL, Id(70000), Term::Ref(Id(70001)));
        let mode = link(
            70003,
            crate::vocab::CHK_MODE,
            Id(70002),
            Term::Val(Value::str("commit 1000")),
        );
        assert!(commit_graph(h, &g, &[ext, mode], 200).is_ok());
    }

    // @tg: verifies:: [[openspec:kernel#Meta link shapes#Unparsable pattern]] {level: unit}
    // @tg: verifies:: [[openspec:kernel#Meta link shapes#Predicate on a link type]] {level: unit}
    // @tg: verifies:: [[openspec:kernel#Meta link shapes#Element as a bound]] {level: unit}
    #[test]
    fn predicate_link_shapes() {
        let h: HashFn = crate::identity::blake3;
        let base = vec![
            atom(70000, p::ROOT, p::TYPE),      // Code
            atom(70001, p::ROOT, p::LINK_TYPE), // a link type
            atom(70002, p::ROOT, Id(70000)),    // an Element of Code
        ];
        let (g, _) = commit_graph(h, &crate::vocab::base(), &base, 100).unwrap();
        let shape = |op: Op| -> Vec<String> {
            match commit_graph(h, &g, &[op], 200) {
                Ok(_) => vec![],
                Err(vs) => vs.iter().map(|v| v.rule.name().to_string()).collect(),
            }
        };
        let str_ = |s: &str| Term::Val(Value::str(s));
        assert_eq!(
            shape(link(71000, p::PATTERN, Id(70000), str_("[a-"))),
            vec!["meta-shape"]
        );
        assert_eq!(
            shape(link(71000, p::PATTERN, Id(70000), str_("^[a-z]+$"))),
            vec!["meta-shape"]
        );
        assert!(shape(link(71000, p::PATTERN, Id(70000), str_("[a-z]+"))).is_empty());
        assert_eq!(
            shape(link(
                71000,
                p::MIN_VALUE,
                Id(70001),
                Term::Val(Value::Int(0))
            )),
            vec!["meta-shape"]
        );
        assert!(shape(link(
            71000,
            p::MIN_VALUE,
            Id(70000),
            Term::Val(Value::Int(0))
        ))
        .is_empty());
        assert_eq!(
            shape(link(71000, p::MAX_VALUE, Id(70000), Term::Ref(Id(70002)))),
            vec!["meta-shape"]
        );
        assert!(shape(link(71000, p::ONE_OF, Id(70000), str_("x"))).is_empty());
        assert!(shape(link(71000, p::LENGTH, Id(70000), str_("1..8"))).is_empty());
        assert_eq!(
            shape(link(71000, p::LENGTH, Id(70000), str_("8..1"))),
            vec!["meta-shape"]
        );
        assert_eq!(
            shape(link(71000, p::PATTERN, Id(70000), Term::Val(Value::Int(1)))),
            vec!["meta-shape"]
        );
    }

    // @tg: verifies:: [[kernel-invariants#^cascade]] {level: unit}
    #[test]
    fn cascade_retracts_links_transitively() {
        let h: HashFn = crate::identity::blake3;
        let d = vec![
            atom(70000, p::ROOT, p::TYPE),
            atom(70003, p::ROOT, p::ATTRIBUTE),
            atom(70001, p::ROOT, Id(70000)),
            link(70010, Id(70003), Id(70001), Term::Val(Value::str("Alice"))),
            link(70011, Id(70003), Id(70010), Term::Val(Value::str("x"))),
        ];
        let (g, _) = commit_graph(h, &crate::vocab::base(), &d, 100).unwrap();
        assert_eq!(
            cascade(&g, &[Id(70001)]),
            vec![Id(70001), Id(70010), Id(70011)]
        );
    }

    #[test]
    fn dry_run_view_validates_and_exposes_hypothetical_post_delta_view() {
        use crate::store::{IndexKey, NoopChecker, ReadView, Scan, Stats};
        struct SliceView(Vec<Element>);
        impl Stats for SliceView {
            fn versions(&self) -> u64 {
                self.0.len() as u64
            }
            fn estimate(&self, _: &ScanPattern) -> u64 {
                self.0.len() as u64
            }
            fn distinct(&self, _: IndexKey) -> u64 {
                1
            }
        }
        impl ReadView for SliceView {
            fn as_of(&self) -> AsOf {
                AsOf::Tx(100)
            }
            fn get(&self, id: Id) -> Result<Option<Element>, crate::store::StoreError> {
                Ok(self.0.iter().find(|e| e.id == id).cloned())
            }
            fn scan<'a>(&'a self, p: &ScanPattern) -> Scan<'a> {
                let v = Present::new(self.0.clone());
                let rows: Vec<Element> = self
                    .0
                    .iter()
                    .filter(|e| matches(&v, p, e))
                    .cloned()
                    .collect();
                Box::new(rows.into_iter().map(Ok))
            }
        }

        let h: HashFn = crate::identity::blake3;
        let base = crate::vocab::base();
        let view = SliceView(base.clone());
        let ty = Id(70_100);
        let inst = Id(70_101);
        let delta = vec![atom(ty.0, p::ROOT, p::TYPE), atom(inst.0, p::ROOT, ty)];

        let preview = dry_run_view(&view, h, &delta, 200, &NoopChecker).unwrap();
        assert!(preview.changes());
        assert_eq!(preview.result().asserted.len(), 2);
        assert!(preview.view().get(inst).unwrap().is_some());
        // Original view is untouched
        assert!(view.get(inst).unwrap().is_none());

        // Dangling reference is rejected cleanly
        let bad = vec![link(70_102, p::MEMBERSHIP, Id(99_999), Term::Ref(p::ROOT))];
        let err = dry_run_view(&view, h, &bad, 200, &NoopChecker)
            .err()
            .expect("dangling ref must be rejected");
        assert!(matches!(err, crate::store::CommitError::Violations(vs) if vs.iter().any(|v| v.rule == "dangling-ref")));
    }
}
