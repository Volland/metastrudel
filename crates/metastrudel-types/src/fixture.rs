//! The scenario fixture of `specs/typing` (Purpose, "Scenario fixture"), with
//! the ids and helpers of `Fx` in `lean/Metastrudel/{Sig,Typing,FastCheck}.lean`,
//! for tests of this crate and of the stores that run the FastChecker.

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{commit_graph, Delta, Graph, Op};
use metastrudel_core::prelude::prelude_graph;
use metastrudel_core::{Id, NewElement, Term, Timestamp, Value};

pub const LIB: u128 = 71000;
pub const PERSON: u128 = 71001;
pub const ROBOT: u128 = 71002;
pub const OWNS: u128 = 71003;
pub const EMPLOYEE: u128 = 71004;
pub const OWNER: u128 = 71010;
pub const CO_OWNER: u128 = 71011;
pub const NAME: u128 = 71012;
pub const EMAIL: u128 = 71013;
pub const AGE: u128 = 71014;
pub const TEAM: u128 = 71020;
pub const ORG: u128 = 71021;
pub const FLEET: u128 = 71022;
pub const AUDIT: u128 = 71023;
pub const SQUAD: u128 = 71024;
/// Team's Membership Link to Person.
pub const TEAM_PERSON: u128 = 71030;
pub const HR: u128 = 71040;
pub const TEAM7: u128 = 71041;
pub const TEAM42: u128 = 71042;
pub const ALICE: u128 = 71050;
pub const BOB: u128 = 71051;
pub const R2D2: u128 = 71052;
pub const OWNS7: u128 = 71053;
/// The Parameter Agent of the binding scenarios.
pub const AGENT: u128 = 72300;

/// `Sc.atom`.
pub fn atom(id: u128, home: u128, ty: u128) -> Op {
    Op::Assert(NewElement {
        id: Id(id),
        home: Id(home),
        ty: Id(ty),
        link: None,
        valid: None,
    })
}

/// `Sc.link`.
pub fn link(id: u128, home: u128, ty: u128, s: u128, o: Term) -> Op {
    Op::Assert(NewElement {
        id: Id(id),
        home: Id(home),
        ty: Id(ty),
        link: Some((Id(s), o)),
        valid: None,
    })
}

/// `Sc.ref`.
pub fn r(n: u128) -> Term {
    Term::Ref(Id(n))
}

/// A Str object.
pub fn str(s: &str) -> Term {
    Term::Val(Value::str(s))
}

/// An Int object.
pub fn int(i: i64) -> Term {
    Term::Val(Value::Int(i))
}

/// `Sc.retract`.
pub fn retract(id: u128) -> Op {
    Op::Retract(Id(id))
}

/// The scenario fixture of `specs/typing`.
pub fn fixture() -> Delta {
    vec![
        atom(LIB, 1, 10),
        atom(PERSON, LIB, 2),
        atom(ROBOT, LIB, 2),
        atom(OWNS, LIB, 2),
        atom(EMPLOYEE, LIB, 2),
        link(71005, LIB, 12, EMPLOYEE, r(PERSON)),
        atom(OWNER, LIB, 3),
        atom(CO_OWNER, LIB, 3),
        atom(NAME, LIB, 3),
        atom(EMAIL, LIB, 3),
        atom(AGE, LIB, 3),
        link(71015, LIB, 12, CO_OWNER, r(OWNER)),
        atom(TEAM, LIB, 4),
        atom(ORG, LIB, 4),
        atom(FLEET, LIB, 4),
        atom(AUDIT, LIB, 4),
        atom(SQUAD, LIB, 4),
        link(TEAM_PERSON, LIB, 11, TEAM, r(PERSON)),
        link(71031, LIB, 11, TEAM, r(OWNS)),
        link(71032, LIB, 11, TEAM, r(OWNER)),
        link(71033, LIB, 11, TEAM, r(NAME)),
        link(71034, LIB, 11, TEAM, r(EMAIL)),
        link(71035, LIB, 11, TEAM, r(AGE)),
        atom(HR, LIB, 10),
        atom(TEAM7, LIB, 10),
        atom(TEAM42, LIB, 10),
        atom(ALICE, HR, PERSON),
        atom(BOB, HR, EMPLOYEE),
        atom(R2D2, HR, ROBOT),
        atom(OWNS7, HR, OWNS),
    ]
}

/// team42 `conforms_to` Team.
pub fn conf42() -> Op {
    link(72000, TEAM42, 18, TEAM42, r(TEAM))
}

/// team7 `conforms_to` Team.
pub fn conf7() -> Op {
    link(72001, TEAM7, 18, TEAM7, r(TEAM))
}

/// The rule `owner card 1..1` in Team.
pub fn card11() -> Op {
    link(72002, TEAM, 16, OWNER, str("1..1"))
}

/// The Binding Agent → `a` on team42's `conforms_to` Link.
pub fn bind42(id: u128, a: u128) -> Op {
    link(id, TEAM42, AGENT, 72000, r(a))
}

/// The clock of the `i`-th commit of a replay (`100 * (i + 1)`).
pub fn clock(i: usize) -> Timestamp {
    100 * (i as Timestamp + 1)
}

/// `Fx.graphOf`: commit the fixture and `steps` with the no-op Checker; `None`
/// if a commit fails.
pub fn graph_of(steps: &[Delta]) -> Option<Graph> {
    let mut g = prelude_graph();
    let all = std::iter::once(fixture()).chain(steps.iter().cloned());
    for (i, d) in all.enumerate() {
        g = commit_graph(blake3, &g, &d, clock(i)).ok()?.0;
    }
    Some(g)
}
