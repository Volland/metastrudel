//! Content-addressed identity, mirroring `lean/Metastrudel/Identity.lean`
//! (design D3, ADR 0019, ADR 0020, ADR 0030). The hash is a parameter, so a
//! test can inject a weak hash and reach the collision path.

use crate::codec::{enc_id, enc_term};
use crate::types::*;

/// A content hash: bytes in, at least 16 bytes out.
pub type HashFn = fn(&[u8]) -> Vec<u8>;

/// The hash of `metastrudel/v1`.
pub fn blake3(b: &[u8]) -> Vec<u8> {
    ::blake3::hash(b).as_bytes().to_vec()
}

/// A deliberately weak hash for generated tests: the first byte of BLAKE3,
/// then zeros (the same as `Js.weak8` in Lean).
pub fn weak8(b: &[u8]) -> Vec<u8> {
    let mut v = vec![0u8; 32];
    v[0] = ::blake3::hash(b).as_bytes()[0];
    v
}

/// `(type, object, sub-entries)` of a key Link.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct KeyEntry {
    pub ty: Id,
    pub object: Term,
    pub subs: Vec<KeyEntry>,
}

/// Identity bytes of a key entry, sub-entries in the order given.
pub fn enc_ke(out: &mut Vec<u8>, k: &KeyEntry) {
    enc_id(out, k.ty);
    enc_term(out, &k.object);
    enc_kes(out, &k.subs);
}

fn enc_kes(out: &mut Vec<u8>, ks: &[KeyEntry]) {
    out.extend_from_slice(&(ks.len() as u32).to_be_bytes());
    for k in ks {
        enc_ke(out, k);
    }
}

pub fn ke_bytes(k: &KeyEntry) -> Vec<u8> {
    let mut v = Vec::new();
    enc_ke(&mut v, k);
    v
}

/// Sort by identity bytes (stable, as Lean's `mergeSort`).
fn sort_ke(mut l: Vec<KeyEntry>) -> Vec<KeyEntry> {
    l.sort_by_cached_key(ke_bytes);
    l
}

impl KeyEntry {
    /// The canonical form: sub-entries canonical and sorted.
    pub fn canon(&self) -> KeyEntry {
        KeyEntry {
            ty: self.ty,
            object: self.object.clone(),
            subs: canon_entries(&self.subs),
        }
    }
}

/// The canonical, sorted list of key entries.
pub fn canon_entries(es: &[KeyEntry]) -> Vec<KeyEntry> {
    sort_ke(es.iter().map(KeyEntry::canon).collect())
}

/// Domain tags of `metastrudel/v1`: the identity encoding never changes with the storage version.
// @tg: implements:: [[openspec:kernel#Identity encoding is versioned apart from storage]]
pub const DOMAIN_EL: &[u8] = b"metastrudel/v1/el";
pub const DOMAIN_KL: &[u8] = b"metastrudel/v1/kl";

pub fn el_identity_bytes(home: Id, ty: Id, entries: &[KeyEntry]) -> Vec<u8> {
    let mut v = DOMAIN_EL.to_vec();
    enc_id(&mut v, home);
    enc_id(&mut v, ty);
    enc_kes(&mut v, entries);
    v
}

pub fn kl_identity_bytes(subject: Id, e: &KeyEntry) -> Vec<u8> {
    let mut v = DOMAIN_KL.to_vec();
    enc_id(&mut v, subject);
    enc_ke(&mut v, e);
    v
}

/// The first 16 bytes of a hash as an id, with bit 127 set.
pub fn hash_to_id(h: &[u8]) -> Id {
    let mut b = [0u8; 16];
    for (i, x) in h.iter().take(16).enumerate() {
        b[i] = *x;
    }
    Id(u128::from_be_bytes(b) | Id::KIND_BIT)
}

/// The content id of an Atom of a content-addressed type.
// @tg: implements:: [[openspec:kernel#Content-addressed identity]]
pub fn content_id(h: HashFn, home: Id, ty: Id, es: &[KeyEntry]) -> Id {
    hash_to_id(&h(&el_identity_bytes(home, ty, &canon_entries(es))))
}

/// The id of a key Link with subject `subject` and key entry `e`.
// @tg: implements:: [[openspec:kernel#Content-addressed identity]]
pub fn key_link_id(h: HashFn, subject: Id, e: &KeyEntry) -> Id {
    hash_to_id(&h(&kl_identity_bytes(subject, &e.canon())))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn amount(m: i128) -> KeyEntry {
        KeyEntry {
            ty: Id(70011),
            object: Term::Val(Value::dec(m, 0)),
            subs: vec![],
        }
    }
    fn currency() -> KeyEntry {
        KeyEntry {
            ty: Id(70012),
            object: Term::Ref(Id(70013)),
            subs: vec![],
        }
    }

    // @tg: verifies:: [[openspec:kernel#Content-addressed identity#Key-link order does not matter]] {level: unit}
    #[test]
    fn order_does_not_matter() {
        let a = content_id(blake3, Id(70001), Id(70010), &[amount(5), currency()]);
        let b = content_id(blake3, Id(70001), Id(70010), &[currency(), amount(5)]);
        assert_eq!(a, b);
        assert!(a.is_hashed());
    }

    // @tg: verifies:: [[openspec:kernel#Content-addressed identity#Same content in another home is another element]] {level: unit}
    #[test]
    fn other_home_other_id() {
        assert_ne!(
            content_id(blake3, Id(70001), Id(70010), &[amount(5), currency()]),
            content_id(blake3, Id(70002), Id(70010), &[amount(5), currency()])
        );
    }

    // @tg: verifies:: [[openspec:kernel#Content-addressed identity#A key link on a key link changes the id]] {level: unit}
    #[test]
    fn key_link_on_key_link_changes_id() {
        let arg = |o: u128, p: i64| KeyEntry {
            ty: Id(70021),
            object: Term::Ref(Id(o)),
            subs: vec![KeyEntry {
                ty: Id(70022),
                object: Term::Val(Value::Int(p)),
                subs: vec![],
            }],
        };
        let a = content_id(
            blake3,
            Id(70001),
            Id(70020),
            &[arg(70030, 1), arg(70031, 2)],
        );
        let b = content_id(
            blake3,
            Id(70001),
            Id(70020),
            &[arg(70030, 2), arg(70031, 1)],
        );
        assert_ne!(a, b);
        assert_ne!(
            key_link_id(blake3, a, &arg(70030, 1)),
            key_link_id(blake3, b, &arg(70030, 2))
        );
    }

    /// The golden ids pinned in Lean (`IdentityExamples.golden`).
    // @tg: verifies:: [[openspec:kernel#Identity encoding is versioned apart from storage#Golden ids are stable]] {level: unit}
    #[test]
    fn golden_ids() {
        let five = content_id(blake3, Id(70001), Id(70010), &[amount(5), currency()]);
        assert_eq!(
            format!("{:032x}", five.0),
            "b164cbf9bc5a341cacd618348265e52e"
        );
        assert_eq!(
            format!("{:032x}", key_link_id(blake3, five, &amount(5)).0),
            "cd15e8519b343c4c0280332b486841e6"
        );
    }
}
