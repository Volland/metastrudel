//! What a commit reads of a store with indexes: the versions near its delta.
//!
//! The kernel's rules reach an Element from the delta by its id, its declared
//! type, its home, its subject and its object, and read the schema as a whole.
//! [`Nearby`] fetches just that, and the kernel judges the delta on it with the
//! same code as on the whole graph. A delta that changes the schema, or
//! retracts a Context, can matter anywhere, so [`Nearby::of`] declines it.

use crate::kernel::{Delta, Graph, Op};
use crate::prelude as p;
use crate::store::{StoreError, VersionIndex, VersionsBy};
use crate::{Element, Id, Term, Timestamp};
use std::collections::{BTreeMap, HashMap, HashSet};

/// The declared types of the schema: the classifiers, and every prelude link
/// type but `Membership` and `succeeds`, which relate data.
const SCHEMA_KINDS: [Id; 20] = [
    p::TYPE,
    p::LINK_TYPE,
    p::ROLE,
    p::ATTRIBUTE,
    p::PARAMETER,
    p::SIGNATURE,
    p::SUB_OF,
    p::REFINES,
    p::DOMAIN,
    p::RANGE,
    p::CARD,
    p::KEY,
    p::CONFORMS_TO,
    p::EXTENDS,
    p::MIN_VALUE,
    p::MAX_VALUE,
    p::ONE_OF,
    p::LENGTH,
    p::PATTERN,
    p::EXTERNAL,
];

/// Below this many versions a neighbourhood is always worth fetching.
const FLOOR: u64 = 4096;

/// The versions near a delta. Fetching stops when it is no longer cheaper than
/// reading the whole store: at a quarter of its versions.
// @tg: implements:: [[decisions#A commit reads what its delta reaches]]
pub(crate) struct Nearby<'a> {
    ix: &'a dyn VersionIndex,
    versions: BTreeMap<(Id, Timestamp), Element>,
    /// Ids whose versions, and whose types, homes and subjects, are here.
    supported: HashSet<Id>,
    /// Ids whose Links are here.
    linked: HashSet<Id>,
    /// Types some retained version key-marks.
    marked: HashSet<Id>,
    params: HashSet<Id>,
    /// Subtypes of `Context`, along the `sub_of` Links of any retained version.
    context_types: HashSet<Id>,
    read: u64,
    budget: u64,
}

/// Why fetching stopped.
enum Stop {
    /// The whole store has to be read, or is cheaper to read.
    Whole,
    Store(StoreError),
}

impl From<StoreError> for Stop {
    fn from(e: StoreError) -> Stop {
        Stop::Store(e)
    }
}

type Step<T> = Result<T, Stop>;

fn settle<T>(r: Step<T>) -> Result<Option<T>, StoreError> {
    match r {
        Ok(x) => Ok(Some(x)),
        Err(Stop::Whole) => Ok(None),
        Err(Stop::Store(e)) => Err(e),
    }
}

impl<'a> Nearby<'a> {
    /// The versions near `d`, or `None` if `d` has to be judged on the whole graph.
    pub(crate) fn of(ix: &'a dyn VersionIndex, d: &Delta) -> Result<Option<Nearby<'a>>, StoreError> {
        let mut n = Nearby {
            ix,
            versions: BTreeMap::new(),
            supported: HashSet::new(),
            linked: HashSet::new(),
            marked: HashSet::new(),
            params: HashSet::new(),
            context_types: HashSet::new(),
            read: 0,
            budget: FLOOR.max(ix.count() / 4),
        };
        settle(n.fetch(d).map(|()| n))
    }

    pub(crate) fn graph(&self) -> Graph {
        self.versions.values().cloned().collect()
    }

    /// Add what the judgment of the closed Contexts `ms` reads: their Members
    /// and the ends of their Links. `false` if the whole graph is cheaper.
    pub(crate) fn add_contexts(&mut self, ms: &[Id]) -> Result<bool, StoreError> {
        let r = ms.iter().try_for_each(|m| self.context(*m));
        settle(r).map(|x| x.is_some())
    }

    fn fetch(&mut self, d: &Delta) -> Step<()> {
        // a delta that names the schema is known without a read
        if d.iter().any(|o| matches!(o, Op::Assert(n) if SCHEMA_KINDS.contains(&n.ty))) {
            return Err(Stop::Whole);
        }
        self.schema()?;
        for o in d {
            match o {
                Op::Assert(n) => {
                    if self.params.contains(&n.ty) {
                        return Err(Stop::Whole);
                    }
                    self.support(n.ty)?;
                    self.support(n.home)?;
                    if let Some((s, o)) = &n.link {
                        self.support(*s)?;
                        if let Term::Ref(x) = o {
                            self.support(*x)?;
                        }
                    }
                    self.support(n.id)?;
                    self.key_links(n.id, n.ty)?;
                }
                Op::Retract(x) => self.cascade(*x)?,
            }
        }
        Ok(())
    }

    fn by(&mut self, key: VersionsBy) -> Step<Vec<Element>> {
        self.read += 1;
        let left = self.budget.saturating_sub(self.read) as usize;
        let es = self.ix.versions_by(key, left + 1)?;
        if es.len() > left {
            return Err(Stop::Whole);
        }
        self.read += es.len() as u64;
        for e in &es {
            self.versions.insert((e.id, e.tx.start), e.clone());
        }
        Ok(es)
    }

    /// Every version of the schema, with what the signature views read.
    fn schema(&mut self) -> Step<()> {
        let mut up: HashMap<Id, Vec<Id>> = HashMap::new();
        for ty in SCHEMA_KINDS {
            for e in self.by(VersionsBy::Type(ty))? {
                match (ty, &e.link) {
                    (p::PARAMETER, _) => {
                        if self.params.insert(e.id) {
                            // its Bindings
                            self.by(VersionsBy::Type(e.id))?;
                        }
                    }
                    (p::SIGNATURE, _) => {
                        // its Membership Links; its rules are of schema kinds
                        if self.linked.insert(e.id) {
                            self.by(VersionsBy::Subject(e.id))?;
                        }
                    }
                    (p::KEY, Some((s, _))) => {
                        self.marked.insert(*s);
                    }
                    (p::SUB_OF, Some((s, Term::Ref(o)))) => up.entry(*o).or_default().push(*s),
                    _ => {}
                }
            }
        }
        let mut stack = vec![p::CONTEXT];
        while let Some(t) = stack.pop() {
            if self.context_types.insert(t) {
                stack.extend(up.get(&t).into_iter().flatten());
            }
        }
        Ok(())
    }

    /// The versions of `x`, and those its layer, its home chain and its subject
    /// chain read.
    fn support(&mut self, x: Id) -> Step<Vec<Element>> {
        let mut first = None;
        let mut stack = vec![x];
        while let Some(y) = stack.pop() {
            if !self.supported.insert(y) {
                continue;
            }
            let es = self.by(VersionsBy::Id(y))?;
            for e in &es {
                stack.extend([e.ty, e.home]);
                stack.extend(e.subject());
            }
            if y == x {
                first = Some(es);
            }
        }
        Ok(match first {
            Some(es) => es,
            None => self
                .versions
                .range((x, Timestamp::MIN)..=(x, Timestamp::MAX))
                .map(|(_, e)| e.clone())
                .collect(),
        })
    }

    /// The Links whose object is `x`, and their ends.
    fn links_to(&mut self, x: Id) -> Step<Vec<Element>> {
        let es = self.by(VersionsBy::Object(x))?;
        for e in &es {
            self.support(e.id)?;
        }
        Ok(es)
    }

    /// The Links that make the key content of `x`, of type `ty`.
    fn key_links(&mut self, x: Id, ty: Id) -> Step<()> {
        let mut stack = vec![(x, ty)];
        while let Some((x, ty)) = stack.pop() {
            if self.marked.contains(&ty) && self.linked.insert(x) {
                for l in self.by(VersionsBy::Subject(x))? {
                    stack.push((l.id, l.ty));
                }
            }
        }
        Ok(())
    }

    /// What retracting `x` closes: its live Links, both ways, transitively.
    fn cascade(&mut self, x: Id) -> Step<()> {
        let mut seen = HashSet::new();
        let mut stack = vec![x];
        while let Some(x) = stack.pop() {
            if !seen.insert(x) {
                continue;
            }
            let Some(e) = self.support(x)?.into_iter().find(Element::live) else {
                continue;
            };
            if SCHEMA_KINDS.contains(&e.ty) || self.params.contains(&e.ty) || self.context_types.contains(&e.ty) {
                return Err(Stop::Whole);
            }
            let mut ls = self.by(VersionsBy::Subject(x))?;
            ls.extend(self.links_to(x)?);
            stack.extend(ls.iter().filter(|l| l.live()).map(|l| l.id));
        }
        Ok(())
    }

    fn context(&mut self, m: Id) -> Step<()> {
        self.support(m)?;
        let mut members = self.by(VersionsBy::Home(m))?;
        for l in self.by(VersionsBy::Subject(m))? {
            if let Some(x) = l.object_ref() {
                members.extend(self.support(x)?);
            }
        }
        for e in members.iter().filter(|e| e.live()) {
            self.support(e.ty)?;
            if let Some((s, o)) = &e.link {
                self.support(*s)?;
                if let Term::Ref(x) = o {
                    self.support(*x)?;
                }
            }
        }
        Ok(())
    }
}
