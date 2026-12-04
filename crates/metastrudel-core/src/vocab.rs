//! The shipped `q:` vocabulary (`kernel-invariants#^q-vocab-table`), generated
//! from the vector file that `metastrudel-ref` writes from `Vocab.lean`.
//!
//! Every store starts from [`base`]: the prelude, then the shipped vocabulary.
//! Shipped ids are append-only (ADR 0032, ADR 0078).

use std::sync::OnceLock;

use crate::identity::HashFn;
use crate::prelude::{self as p, PRELUDE_TX};
use crate::types::*;

/// The object of a shipped Link: an element, or a Str (the `card` bounds).
#[derive(Clone, Copy, Debug)]
pub enum VocabObject {
    Ref(u128),
    Str(&'static str),
}

include!(concat!(env!("OUT_DIR"), "/vocab_table.rs"));

pub const Q_LIBRARY: Id = Id(32768);
pub const Q_PROGRAM: Id = Id(32769);
pub const Q_CLAUSE: Id = Id(32770);
pub const Q_MATCH: Id = Id(32771);
pub const Q_CALL: Id = Id(32772);
pub const Q_PRED: Id = Id(32784);
pub const Q_BUILTIN: Id = Id(32786);
pub const Q_NAME: Id = Id(32787);
pub const Q_HYP_CLAUSE: Id = Id(32788);
pub const Q_ARG: Id = Id(32812);

// @tg: implements:: [[openspec:query-codec#Shipped q: vocabulary]]
/// The shipped `q:` elements, in the order of the Lean table.
pub fn vocab() -> Vec<Element> {
    VOCAB_ROWS
        .iter()
        .map(|&(id, home, ty, link)| Element {
            id: Id(id),
            home: Id(home),
            ty: Id(ty),
            link: link.map(|(s, o)| {
                let o = match o {
                    VocabObject::Ref(x) => Term::Ref(Id(x)),
                    VocabObject::Str(s) => Term::Val(Value::str(s)),
                };
                (Id(s), o)
            }),
            valid: Interval::ALWAYS,
            tx: PRELUDE_TX,
        })
        .collect()
}

// @tg: implements:: [[openspec:kernel#Prelude]]
// @tg: implements:: [[decisions#Shipped vocabulary as the initial graph]]
/// The initial graph of every store: the prelude, then the shipped vocabulary.
pub fn base() -> Vec<Element> {
    let mut g = p::prelude();
    g.extend(vocab());
    g
}

/// An id of the shipped `q:` vocabulary.
pub fn is_shipped_id(i: Id) -> bool {
    VOCAB_ROWS.iter().any(|r| r.0 == i.0)
}

/// An Element of the shipped vocabulary, field for field (the `prelude` case
/// of the well-formedness check accepts a reserved id only for these).
pub fn is_shipped_element(e: &Element) -> bool {
    static V: OnceLock<Vec<Element>> = OnceLock::new();
    V.get_or_init(vocab).contains(e)
}

/// The tables of the base, in the fixed order the base version hashes them
/// (ADR 0072): the prelude, then each shipped vocabulary.
pub fn base_tables() -> Vec<(&'static str, Vec<Element>)> {
    vec![("prelude", p::prelude()), ("q", vocab())]
}

// @tg: implements:: [[tg.md/adr/0072-base-version-on-disk]]
/// The base version (ADR 0072): the identity hash of the canonical encoding of
/// the base tables. Each table is its name, its element count and the storage
/// bytes ([`crate::codec::encode`]) of its elements, every part length-prefixed
/// (`u32`, big endian).
pub fn base_version(h: HashFn) -> Vec<u8> {
    base_version_of(&base_tables(), h)
}

/// The base versions this binary knows, oldest first: each hashes a prefix
/// of the append-only base tables, the last is [`base_version`] (ADR 0072).
pub fn base_versions(h: HashFn) -> Vec<Vec<u8>> {
    let t = base_tables();
    (1..=t.len()).map(|n| base_version_of(&t[..n], h)).collect()
}

/// The Elements of the base whose version is `base_versions(h)[n - 1]`.
pub fn base_prefix(n: usize) -> Vec<Element> {
    base_tables().into_iter().take(n).flat_map(|(_, t)| t).collect()
}

fn base_version_of(tables: &[(&'static str, Vec<Element>)], h: HashFn) -> Vec<u8> {
    let mut out = Vec::new();
    let part = |b: &[u8], out: &mut Vec<u8>| {
        out.extend_from_slice(&(b.len() as u32).to_be_bytes());
        out.extend_from_slice(b);
    };
    for (name, t) in tables {
        part(name.as_bytes(), &mut out);
        out.extend_from_slice(&(t.len() as u32).to_be_bytes());
        for e in t {
            part(&crate::codec::encode(e), &mut out);
        }
    }
    h(&out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{Op, Violation};
    use crate::prelude::is_prelude_id;

    #[test]
    fn table_shape() {
        let v = vocab();
        assert_eq!(v.len(), 141);
        assert!(v
            .iter()
            .all(|e| e.home == p::ROOT && (1 << 15..1 << 16).contains(&e.id.0)));
        let mut ids: Vec<u128> = v.iter().map(|e| e.id.0).collect();
        ids.sort();
        ids.dedup();
        assert_eq!(ids.len(), 141);
        assert!(v.iter().all(|e| !is_prelude_id(e.id)));
        assert_eq!(VOCAB_NAMES.len(), 141);
        assert_eq!(BUILTIN_SPELLINGS.len(), 21);
        assert_eq!(base().len(), 178);
    }

    // @tg: verifies:: [[openspec:query-codec#Shipped q: vocabulary#Fresh store has the q: vocabulary]] {level: unit}
    // @tg: verifies:: [[openspec:query-codec#Shipped q: vocabulary#Hypothetical clause type is shipped]] {level: unit}
    #[test]
    fn hyp_clause_and_card_links() {
        let v = vocab();
        let find = |id: u128| v.iter().find(|e| e.id == Id(id)).unwrap();
        assert!(find(32788).is_atom() && find(32788).ty == p::TYPE && find(32788).home == p::ROOT);
        assert_eq!((find(33127).ty, find(33127).link.clone()), (p::KEY, Some((Q_HYP_CLAUSE, Term::Ref(Id(32801))))));
        assert_eq!((find(33128).ty, find(33128).link.clone()), (p::KEY, Some((Q_HYP_CLAUSE, Term::Ref(Id(32802))))));
        assert_eq!(find(33037).link, Some((Q_HYP_CLAUSE, Term::Ref(p::CONTEXT))));
        assert_eq!(find(33170).ty, p::CARD);
        assert_eq!(
            find(33170).link,
            Some((Id(33128), Term::Val(Value::str("0..*"))))
        );
        assert!(BUILTIN_SPELLINGS.contains(&(32903, "=")));
        assert!(VOCAB_NAMES.contains(&(Q_PROGRAM.0, "q:Program")));
    }

    /// The id `VOCAB_NAMES` gives `name` in a vocabulary.
    fn id_named(v: &[Element], name: &str) -> Id {
        let (id, _) = VOCAB_NAMES.iter().find(|(_, n)| *n == name).unwrap();
        v.iter().find(|e| e.id == Id(*id)).map(|e| e.id).unwrap()
    }

    // @tg: verifies:: [[openspec:query-codec#Shipped q: vocabulary#Vocabulary ids are the same in every store]] {level: unit}
    #[test]
    fn vocabulary_ids_are_the_same_in_every_store() {
        // Two independently built bases, as two stores seed them.
        let (a, b) = (base(), base());
        for g in [&a, &b] {
            assert_eq!(id_named(g, "q:Call"), Id(32772));
            assert_eq!(id_named(g, "q:arg key q:pos"), Id(33123));
        }
        assert_eq!(a, b);
    }

    // @tg: verifies:: [[openspec:query-codec#Shipped q: vocabulary#Vocabulary layers]] {level: unit}
    #[test]
    fn vocabulary_layers() {
        use crate::kernel::{layer, live_set, Layer, Present};
        let g = base();
        let s = Present::new(live_set(&g));
        let at = |id: u128| layer(&s, g.iter().find(|e| e.id == Id(id)).unwrap());
        assert_eq!(at(Q_MATCH.0), Some(Layer::Schema));
        assert_eq!(at(33099), Some(Layer::Schema), "the mark q:Call → q:arg");
        assert_eq!(at(32903), Some(Layer::Data), "the builtin =");
    }

    fn commit(d: &[Op]) -> Vec<Violation> {
        crate::kernel::commit_graph(crate::identity::blake3, &base(), d, 100).unwrap_err()
    }
    fn prelude_on(vs: &[Violation], id: Id) -> bool {
        vs.iter().any(|v| v.rule == "prelude" && v.elements.contains(&id))
    }

    // @tg: verifies:: [[openspec:kernel#Prelude#Fresh store has the shipped vocabularies]] {level: unit}
    #[test]
    fn q_program_is_a_schema_type_in_root() {
        let g = base();
        let s = crate::kernel::Present::new(crate::kernel::live_set(&g));
        let e = g.iter().find(|e| e.id == Q_PROGRAM).unwrap();
        assert_eq!((e.ty, e.home), (p::TYPE, p::ROOT));
        assert_eq!(crate::kernel::layer(&s, e), Some(crate::kernel::Layer::Schema));
        assert!(crate::kernel::wf_check(crate::identity::blake3, &g).is_ok());
    }

    // @tg: verifies:: [[openspec:kernel#Closed Meta#Shipped vocabulary cannot be retracted]] {level: unit}
    #[test]
    fn retracting_q_call_is_rejected() {
        let vs = commit(&[Op::Retract(Q_CALL)]);
        assert!(prelude_on(&vs, Q_CALL), "{vs:?}");
    }

    // @tg: verifies:: [[openspec:kernel#Closed Meta#Shipped vocabulary cannot be extended]] {level: unit}
    #[test]
    fn a_domain_link_on_q_arg_is_rejected() {
        let l = Id(1 << 70);
        let vs = commit(&[Op::Assert(NewElement {
            id: l,
            home: p::ROOT,
            ty: p::DOMAIN,
            link: Some((Q_ARG, Term::Ref(p::NODE))),
            valid: None,
        })]);
        assert!(prelude_on(&vs, l), "{vs:?}");
    }

    // @tg: verifies:: [[openspec:kernel#Closed Meta#Reserved id]] {level: unit}
    #[test]
    fn an_atom_with_a_free_reserved_id_is_rejected() {
        for id in [500, 40_000] {
            let vs = commit(&[Op::Assert(NewElement {
                id: Id(id),
                home: p::ROOT,
                ty: p::TYPE,
                link: None,
                valid: None,
            })]);
            assert!(prelude_on(&vs, Id(id)), "{id}: {vs:?}");
        }
    }

    #[test]
    fn base_version_covers_both_tables() {
        let h = crate::identity::blake3;
        let v = base_version(h);
        assert_eq!(v, base_version(h));
        assert_eq!(base_tables().iter().map(|t| t.1.len()).sum::<usize>(), base().len());
        // a base without the q: table hashes differently
        let mut out = Vec::new();
        let (name, t) = &base_tables()[0];
        out.extend_from_slice(&(name.len() as u32).to_be_bytes());
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(&(t.len() as u32).to_be_bytes());
        for e in t {
            let b = crate::codec::encode(e);
            out.extend_from_slice(&(b.len() as u32).to_be_bytes());
            out.extend_from_slice(&b);
        }
        assert_ne!(h(&out), v);
    }
}
