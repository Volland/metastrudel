//! Generators for the front-end differential tests (add-query-frontends 8.1): a
//! small view with names, and SPARQL and Cypher queries drawn from each grammar
//! production, well-designed by construction.
//!
//! Both are interpreters over random choices ([`Choices`]), so a failing case
//! shrinks with its choice vector.

use metastrudel_ref_bridge::gen::Choices;
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_core::{Id, NewElement, Scope, Term, Value};
use metastrudel_codec::q;

pub const LIB: Id = Id(80_100);
pub const PERSON: Id = Id(80_200);
pub const ORG: Id = Id(80_201);
pub const KNOWS: Id = Id(80_202);
pub const AGE: Id = Id(80_203);
pub const NAME: Id = Id(80_204);
/// The Contexts of the view; Elements of the view live in these and in Root.
pub const CTX: [Id; 3] = [Id(80_301), Id(80_302), Id(80_303)];
/// Individual `i` is `Id(81_000 + i)` and is named `p{i}`.
pub fn indiv(i: usize) -> Id {
    Id(81_000 + i as u128)
}

/// One generated view: its ops (one commit), the number of individuals, and the
/// scope the request runs in.
pub struct View {
    pub ops: Vec<Op>,
    pub n: usize,
    pub scope: Scope,
}

pub fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement { id, home, ty, link: None, valid: None })
}

pub fn link(id: u128, home: Id, ty: Id, s: Id, o: Term) -> Op {
    Op::Assert(NewElement { id: Id(id), home, ty, link: Some((s, o)), valid: None })
}

pub fn qname(home: Id, symbol: &str, target: Id) -> Vec<Op> {
    let es = [
        KeyEntry { ty: q::SYMBOL, object: Term::Val(Value::Str(symbol.into())), subs: vec![] },
        KeyEntry { ty: q::TARGET, object: Term::Ref(target), subs: vec![] },
    ];
    let n = content_id(blake3, home, Q_NAME, &es);
    let mut out = vec![atom(n, home, Q_NAME)];
    for e in es {
        out.push(Op::Assert(NewElement {
            id: key_link_id(blake3, n, &e),
            home,
            ty: e.ty,
            link: Some((n, e.object.clone())),
            valid: None,
        }));
    }
    out
}

/// A view of at most 8 individuals over Root and three Contexts, with names,
/// single-valued `age` and `name` Attributes, `knows` links (including cycles
/// and self-loops), two classes, and Elements outside the request scope.
pub fn view(c: &mut Choices) -> View {
    let homes = [p::ROOT, CTX[0], CTX[1], CTX[2]];
    let home = |c: &mut Choices| if c.chance(40) { p::ROOT } else { homes[1 + c.next(3)] };
    let mut ops = vec![
        atom(LIB, p::ROOT, Q_LIBRARY),
        atom(PERSON, p::ROOT, p::TYPE),
        atom(ORG, p::ROOT, p::TYPE),
        atom(KNOWS, p::ROOT, p::LINK_TYPE),
        atom(AGE, p::ROOT, p::ATTRIBUTE),
        atom(NAME, p::ROOT, p::ATTRIBUTE),
    ];
    for cx in CTX {
        ops.push(atom(cx, p::ROOT, p::CONTEXT));
    }
    let n = 3 + c.next(6);
    let mut next = 90_000u128;
    let mut fresh = || {
        next += 1;
        next
    };
    for i in 0..n {
        let ty = if c.chance(70) { PERSON } else { ORG };
        let h = home(c);
        ops.push(atom(indiv(i), h, ty));
    }
    for _ in 0..c.next(11) {
        let (s, o) = (c.next(n), c.next(n));
        let h = home(c);
        ops.push(link(fresh(), h, KNOWS, indiv(s), Term::Ref(indiv(o))));
    }
    let names = ["a", "b", "c"];
    for i in 0..n {
        if c.chance(70) {
            let h = home(c);
            let v = Value::Int(10 * c.next(5) as i64);
            ops.push(link(fresh(), h, AGE, indiv(i), Term::Val(v)));
        }
        if c.chance(60) {
            let h = home(c);
            let v = Value::Str(names[c.next(3)].into());
            ops.push(link(fresh(), h, NAME, indiv(i), Term::Val(v)));
        }
    }
    for (sym, id) in [("Person", PERSON), ("Org", ORG), ("knows", KNOWS), ("age", AGE), ("name", NAME)] {
        ops.extend(qname(LIB, sym, id));
    }
    for (i, cx) in CTX.iter().enumerate() {
        ops.extend(qname(LIB, &format!("C{}", i + 1), *cx));
    }
    for i in 0..n {
        ops.extend(qname(LIB, &format!("p{i}"), indiv(i)));
    }
    let scope = if c.chance(50) { Scope::All } else { Scope::Ctx(CTX[c.next(3)]) };
    View { ops, n, scope }
}

/* ---------- SPARQL ---------- */

struct Sp<'a, 'b> {
    c: &'a mut Choices<'b>,
    n: usize,
    fresh: usize,
}

impl Sp<'_, '_> {
    fn var(&mut self, p: &str) -> String {
        self.fresh += 1;
        format!("?{p}{}", self.fresh)
    }
    fn class(&mut self) -> &'static str {
        if self.c.chance(70) { "ms:Person" } else { "ms:Org" }
    }
    fn cmp(&mut self) -> &'static str {
        ["=", "!=", "<", "<=", ">", ">="][self.c.next(6)]
    }
    fn lit(&mut self) -> String {
        (10 * self.c.next(5)).to_string()
    }

    /// A group whose first triples bind `?x`; `bound` lists the variables it binds
    /// that are safe to filter on. `minus` forbids OPTIONAL (the grammar's rule).
    fn group(&mut self, depth: usize, minus: bool, bound: &mut Vec<String>) -> String {
        let mut s = String::new();
        let mut ages: Vec<String> = Vec::new();
        match self.c.next(4) {
            0 => s += &format!("?x a {} . ", self.class()),
            1 => {
                let y = self.var("y");
                s += &format!("?x ms:knows {y} . ");
                bound.push(y);
            }
            2 => {
                let a = self.var("a");
                s += &format!("?x ms:age {a} . ");
                ages.push(a.clone());
                bound.push(a);
            }
            _ => {
                let i = self.c.next(self.n);
                s += &format!("ms:p{i} ms:knows ?x . ");
            }
        }
        for _ in 0..self.c.next(3) {
            match self.c.next(if depth == 0 { 8 } else { 7 }) {
                0 => {
                    let a = self.var("a");
                    s += &format!("?x ms:age {a} . ");
                    ages.push(a.clone());
                    bound.push(a);
                }
                1 if !minus => {
                    // OPTIONAL: a fresh variable only in the right part; a filter
                    // inside may use the outer ?x.
                    let a = self.var("o");
                    let f = if self.c.chance(50) {
                        format!(" FILTER({a} {} {})", self.cmp(), self.lit())
                    } else {
                        String::new()
                    };
                    s += &format!("OPTIONAL {{ ?x ms:age {a}{f} }} ");
                    match self.c.next(3) {
                        0 => s += &format!("FILTER(!BOUND({a})) "),
                        1 => s += &format!("FILTER(BOUND({a})) "),
                        _ => {}
                    }
                    bound.push(a);
                }
                2 if !minus => {
                    let z = self.var("z");
                    s += &format!("OPTIONAL {{ ?x ms:knows {z} }} ");
                    bound.push(z);
                }
                3 => {
                    let w = self.var("w");
                    let ex = if self.c.chance(50) { "NOT EXISTS" } else { "EXISTS" };
                    s += &format!("FILTER {ex} {{ ?x ms:knows {w} }} ");
                }
                4 => {
                    let m = if self.c.chance(50) {
                        format!("?x ms:age {}", self.var("m"))
                    } else {
                        format!("?x ms:knows ms:p{}", self.c.next(self.n))
                    };
                    s += &format!("MINUS {{ {m} }} ");
                }
                5 => {
                    let (a, b) = (self.class(), self.class());
                    s += &format!("{{ ?x a {a} }} UNION {{ ?x a {b} }} ");
                }
                6 if depth == 0 => {
                    let g = self.c.next(3) + 1;
                    s += &format!("GRAPH ms:C{g} {{ ?x a {} }} ", self.class());
                }
                _ if !ages.is_empty() => {
                    let a = ages[self.c.next(ages.len())].clone();
                    let e1 = format!("{a} {} {}", self.cmp(), self.lit());
                    let e = match self.c.next(4) {
                        0 => format!("{e1} || {a} {} {}", self.cmp(), self.lit()),
                        1 => format!("{e1} && {a} {} {}", self.cmp(), self.lit()),
                        2 => format!("!({e1})"),
                        _ => e1,
                    };
                    s += &format!("FILTER({e}) ");
                }
                _ => {}
            }
        }
        s
    }
}

/// A SPARQL `SELECT` over `n` individuals, drawn from the grammar's productions.
pub fn sparql(c: &mut Choices, n: usize) -> String {
    let mut sp = Sp { c, n, fresh: 0 };
    let mut bound = vec!["?x".to_string()];
    let body = sp.group(0, false, &mut bound);
    bound.dedup();
    let cols: Vec<String> = bound.into_iter().filter(|_| sp.c.chance(60)).collect();
    let cols = if cols.is_empty() { vec!["?x".to_string()] } else { cols };
    let mut mods = String::new();
    if sp.c.chance(40) {
        // ORDER BY keys are selected columns, with a direction; slicing follows.
        let keys: Vec<String> = (0..1 + sp.c.next(2))
            .map(|_| {
                let v = cols[sp.c.next(cols.len())].clone();
                match sp.c.next(3) {
                    0 => format!("DESC({v})"),
                    1 => format!("ASC({v})"),
                    _ => v,
                }
            })
            .collect();
        mods += &format!(" ORDER BY {}", keys.join(" "));
        match sp.c.next(4) {
            0 => mods += &format!(" LIMIT {}", 1 + sp.c.next(5)),
            1 => mods += &format!(" LIMIT {} OFFSET {}", 1 + sp.c.next(5), sp.c.next(4)),
            2 => mods += &format!(" OFFSET {}", sp.c.next(4)),
            _ => {}
        }
    }
    format!("SELECT {} WHERE {{ {body}}}{mods}", cols.join(" "))
}

/* ---------- Cypher ---------- */

/// A Cypher query over `n` individuals, drawn from the grammar's productions.
pub fn cypher(c: &mut Choices, n: usize) -> String {
    let _ = n;
    let mut vars: Vec<&str> = vec!["x"];
    let class = |c: &mut Choices| if c.chance(70) { "Person" } else { "Org" };
    let mut q = String::from("MATCH ");
    match c.next(8) {
        0 => q += &format!("(x:{})", class(c)),
        1 => {
            q += "(x)-[:knows]->(y)";
            vars.push("y");
        }
        2 => {
            q += &format!("(x:{})-[:knows]->(y:{})", class(c), class(c));
            vars.push("y");
        }
        3 => {
            q += "(y)<-[:knows]-(x)";
            vars.push("y");
        }
        4 => {
            q += "(x)-[:knows]-(y)";
            vars.push("y");
        }
        5 => {
            q += "(x)-[:knows]->(y)-[:knows]->(w)";
            vars.extend(["y", "w"]);
        }
        6 => {
            q += "(x)-[:knows]->(y)<-[:knows]-(w)";
            vars.extend(["y", "w"]);
        }
        _ => q += &format!("(x {{name: \"{}\"}})", ["a", "b", "c"][c.next(3)]),
    }
    if c.chance(50) {
        let v = vars[c.next(vars.len())];
        let cmp = ["=", "<>", "<", "<=", ">", ">="][c.next(6)];
        let lit = 10 * c.next(5);
        let e = match c.next(6) {
            0 => format!("{v}.age {cmp} {lit}"),
            1 => format!("{v}.age IS NULL"),
            2 => format!("{v}.age IS NOT NULL"),
            3 => format!("NOT {v}.age {cmp} {lit}"),
            4 => format!("{v}.age {cmp} {lit} OR x.name = \"a\""),
            _ => format!("NOT ({v})-[:knows]->(:Org)"),
        };
        q += &format!(" WHERE {e}");
    }
    let mut returns: Vec<String> = Vec::new();
    if c.chance(40) {
        let z = if vars.contains(&"z") { "z2" } else { "z" };
        let optional = format!(" OPTIONAL MATCH (x)-[:knows]->({z})");
        q += &optional;
        returns.push(z.to_string());
    }
    for v in &vars {
        if c.chance(60) {
            returns.push(v.to_string());
        }
        if c.chance(35) {
            returns.push(format!("{v}.{}", if c.chance(70) { "age" } else { "name" }));
        }
    }
    if returns.is_empty() {
        returns.push("x".into());
    }
    q += &format!(" RETURN {}", returns.join(", "));
    if c.chance(40) {
        let keys: Vec<String> = (0..1 + c.next(2))
            .map(|_| {
                let r = returns[c.next(returns.len())].clone();
                match c.next(3) {
                    0 => format!("{r} DESC"),
                    1 => format!("{r} ASC"),
                    _ => r,
                }
            })
            .collect();
        q += &format!(" ORDER BY {}", keys.join(", "));
        match c.next(4) {
            0 => q += &format!(" LIMIT {}", 1 + c.next(5)),
            1 => q += &format!(" SKIP {} LIMIT {}", c.next(4), 1 + c.next(5)),
            2 => q += &format!(" SKIP {}", c.next(4)),
            _ => {}
        }
    }
    q
}

/* ---------- the fixed fixture of the scenario tests (task 8.3) ---------- */

pub const ROBOT: Id = Id(80_205);
pub const PARENT: Id = Id(80_206);
pub const NICK: Id = Id(80_207);
pub const ALICE: Id = Id(81_000);
pub const BOB: Id = Id(81_001);
pub const CAROL: Id = Id(81_002);
pub const DAN: Id = Id(81_003);
pub const EVE: Id = Id(81_004);
/// Contexts named `team7` and `team42`.
pub const TEAM7: Id = CTX[0];
pub const TEAM42: Id = CTX[1];

/// Five individuals: alice (30), bob (15, in team7), carol (no age), dan (a Robot)
/// and eve (40, in team42); `knows`: alice to bob and carol, bob to carol, carol to
/// alice; `parent`: alice to eve; alice has two `nick`s (a multi-valued property).
pub fn fixture() -> View {
    let (r, t7, t42) = (p::ROOT, TEAM7, TEAM42);
    let mut ops = vec![
        atom(LIB, r, Q_LIBRARY),
        atom(PERSON, r, p::TYPE),
        atom(ROBOT, r, p::TYPE),
        atom(KNOWS, r, p::LINK_TYPE),
        atom(PARENT, r, p::LINK_TYPE),
        atom(AGE, r, p::ATTRIBUTE),
        atom(NAME, r, p::ATTRIBUTE),
        atom(NICK, r, p::ATTRIBUTE),
    ];
    for cx in CTX {
        ops.push(atom(cx, r, p::CONTEXT));
    }
    for (id, ty, h) in [(ALICE, PERSON, r), (BOB, PERSON, t7), (CAROL, PERSON, r), (DAN, ROBOT, r), (EVE, PERSON, t42)] {
        ops.push(atom(id, h, ty));
    }
    let s = |x: &str| Term::Val(Value::Str(x.into()));
    let i = |n: i64| Term::Val(Value::Int(n));
    for (k, (ty, a, b, h)) in [
        (KNOWS, ALICE, Term::Ref(BOB), r),
        (KNOWS, ALICE, Term::Ref(CAROL), r),
        (KNOWS, BOB, Term::Ref(CAROL), t7),
        (KNOWS, CAROL, Term::Ref(ALICE), r),
        (PARENT, ALICE, Term::Ref(EVE), r),
        (AGE, ALICE, i(30), r),
        (AGE, BOB, i(15), t7),
        (AGE, EVE, i(40), t42),
        (NAME, ALICE, s("Alice"), r),
        (NAME, BOB, s("Bob"), t7),
        (NAME, CAROL, s("Carol"), r),
        (NAME, EVE, s("Eve"), t42),
        (NICK, ALICE, s("al"), r),
        (NICK, ALICE, s("ally"), r),
    ]
    .into_iter()
    .enumerate()
    {
        ops.push(link(95_000 + k as u128, h, ty, a, b));
    }
    for (sym, id) in [
        ("Person", PERSON), ("Robot", ROBOT), ("knows", KNOWS), ("parent", PARENT),
        ("age", AGE), ("name", NAME), ("nick", NICK), ("team7", TEAM7), ("team42", TEAM42),
        ("alice", ALICE), ("bob", BOB), ("carol", CAROL), ("dan", DAN), ("eve", EVE),
    ] {
        ops.extend(qname(LIB, sym, id));
    }
    View { ops, n: 5, scope: Scope::All }
}
