//! The Meta prelude (`kernel-invariants#^prelude-table`), generated from the
//! vector file that `metastrudel-ref` writes from `Prelude.lean`.

use crate::types::*;

include!(concat!(env!("OUT_DIR"), "/prelude_table.rs"));

pub const ROOT: Id = Id(1);
pub const TYPE: Id = Id(2);
pub const LINK_TYPE: Id = Id(3);
pub const SIGNATURE: Id = Id(4);
pub const PARAMETER: Id = Id(5);
pub const ROLE: Id = Id(6);
pub const ATTRIBUTE: Id = Id(7);
pub const NODE: Id = Id(8);
pub const EDGE: Id = Id(9);
pub const CONTEXT: Id = Id(10);
pub const MEMBERSHIP: Id = Id(11);
pub const SUB_OF: Id = Id(12);
pub const REFINES: Id = Id(13);
pub const DOMAIN: Id = Id(14);
pub const RANGE: Id = Id(15);
pub const CARD: Id = Id(16);
pub const KEY: Id = Id(17);
pub const CONFORMS_TO: Id = Id(18);
pub const EXTENDS: Id = Id(19);
pub const SUCCEEDS: Id = Id(20);
/// The refinement predicate link types (ADR 0037, add-typing design D3).
pub const MIN_VALUE: Id = Id(29);
pub const MAX_VALUE: Id = Id(30);
pub const ONE_OF: Id = Id(31);
pub const LENGTH: Id = Id(32);
pub const PATTERN: Id = Id(33);
/// The link type of External predicates (add-certified-checking, ADR 0064).
pub const EXTERNAL: Id = Id(34);

pub const PRELUDE_TX: Interval = Interval {
    start: 0,
    end: None,
};

// @tg: implements:: [[kernel-invariants#^prelude-table]]
/// The prelude elements, in the order of the Lean table.
// @tg: implements:: [[openspec:kernel#Prelude]]
pub fn prelude() -> Vec<Element> {
    PRELUDE_ROWS
        .iter()
        .map(|&(id, home, ty, link)| Element {
            id: Id(id),
            home: Id(home),
            ty: Id(ty),
            link: link.map(|(s, o)| (Id(s), Term::Ref(Id(o)))),
            valid: Interval::ALWAYS,
            tx: PRELUDE_TX,
        })
        .collect()
}

pub fn is_prelude_id(i: Id) -> bool {
    PRELUDE_ROWS.iter().any(|r| r.0 == i.0)
}

/// The ids of the shipped link types: the `q:` link types and Attributes `[32800, 32825)` and the
/// `chk:` link types `[40962, 40977)` (add-certified-checking design D1).
pub fn is_shipped_link_type_id(i: Id) -> bool {
    (32800..32825).contains(&i.0) || (40962..40977).contains(&i.0)
}

/// An Element of the Meta layer by id: a prelude Element, or a shipped link type. A shipped link
/// type is Meta like the prelude's, so that a Link of it may sit on a Schema Element (the
/// `chk:mode` Link on an `external` Link, whose subject is a Type).
pub fn is_meta_id(i: Id) -> bool {
    is_prelude_id(i) || is_shipped_link_type_id(i)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_shape() {
        let p = prelude();
        assert_eq!(p.len(), 38);
        assert!(p
            .iter()
            .all(|e| e.home == ROOT && e.id.0 > 0 && e.id.0 < 1 << 15));
        assert_eq!(p.iter().find(|e| e.id == ROOT).unwrap().ty, CONTEXT);
    }

    // @tg: verifies:: [[openspec:kernel#Prelude#Refinement predicate link types are in the prelude]] {level: unit}
    #[test]
    fn predicate_link_types_are_in_the_prelude() {
        let p = prelude();
        let names = [
            (MIN_VALUE, "min_value"),
            (MAX_VALUE, "max_value"),
            (ONE_OF, "one_of"),
            (LENGTH, "length"),
            (PATTERN, "pattern"),
        ];
        for (id, name) in names {
            let e = p.iter().find(|e| e.id == id).unwrap();
            assert!(e.is_atom() && e.ty == LINK_TYPE && e.home == ROOT, "{name}");
            assert!(PRELUDE_NAMES.contains(&(id.0, name)), "{name}");
        }
    }

    // @tg: verifies:: [[openspec:kernel#Prelude#External predicate link type is in the prelude]] {level: unit}
    #[test]
    fn external_is_in_the_prelude() {
        let p = prelude();
        let e = p.iter().find(|e| e.id == EXTERNAL).unwrap();
        assert!(e.is_atom() && e.ty == LINK_TYPE && e.home == ROOT);
        assert!(PRELUDE_NAMES.contains(&(34, "external")));
        assert!(is_prelude_id(Id(34)));
        assert!(!is_prelude_id(Id(35)), "the next id stays reserved");
    }
}
