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

/// The prelude as a graph (all versions).
pub fn prelude_graph() -> Vec<Element> {
    prelude()
}

pub fn is_prelude_id(i: Id) -> bool {
    PRELUDE_ROWS.iter().any(|r| r.0 == i.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn table_shape() {
        let p = prelude();
        assert_eq!(p.len(), 32);
        assert!(p
            .iter()
            .all(|e| e.home == ROOT && e.id.0 > 0 && e.id.0 < 1 << 15));
        assert_eq!(p.iter().find(|e| e.id == ROOT).unwrap().ty, CONTEXT);
    }
}
