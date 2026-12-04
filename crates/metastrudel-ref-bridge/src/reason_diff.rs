//! The differential of the Datalog reasoner against `metastrudel-ref serve`'s
//! `solves` (add-reasoning task 5.2, design D11).
//!
//! A case is a format 1 request: a schema at 100, generated data at 200, a
//! generated stratified rule base at 300 (and sometimes more data at 400),
//! then one or two solves. The rule texts are parsed and encoded by the codec
//! the caller passes (`LeanCodec` in the test), and the encoded `q:` Elements
//! are committed like any other Elements, so the reference and the reasoner
//! under test read the same stored rules from the same view.
//!
//! The generator builds rule bases that are stratified by construction (each
//! predicate has a level; a positive Call goes to a level at most its own, a
//! negative one strictly below) and ordered-safe (tests and scopes use bound
//! variables only). A case the reference routes to lean-elpi anyway (outcome
//! `not-run`) is skipped and counted.
//!
//! What is compared, per solve: the error kind, or the outcome, the answer set
//! (sorted, each answer once) and the routes (each SCC as a sorted set). Step
//! counts are not compared: a Datalog step count is not replayable across
//! engines ([[openspec:reasoning#Budget steps]]).

use crate::gen::Choices;
use metastrudel_core::kernel::{Delta, Op};
use metastrudel_core::prelude as p;
use metastrudel_core::query::{Codec, NameEntry};
use metastrudel_core::reason::{Outcome, ReasonError, Solutions};
use metastrudel_core::vocab::{Q_LIBRARY, Q_PRED};
use metastrudel_core::{Dec, Id, NewElement, Term, Timestamp, Value};
use metastrudel_store_conformance::vectors::{self, AsOfSpec, Request};
use serde_json::{json, Value as J};
use smol_str::SmolStr;
use std::collections::{BTreeMap, BTreeSet};

/* ---------- the fixture ---------- */

pub const L: Id = Id(75000);
pub const L2: Id = Id(75001);
pub const PERSON: Id = Id(75002);
pub const EMPLOYEE: Id = Id(75003);
pub const ROBOT: Id = Id(75004);
pub const DEP: Id = Id(75005);
pub const MANAGER: Id = Id(75006);
pub const KNOWS: Id = Id(75007);
pub const VAL: Id = Id(75009);
pub const TEAM42: Id = Id(75010);
pub const TEAM7: Id = Id(75011);
pub const TEAM: Id = Id(75018);
pub const AGENT: Id = Id(75019);
pub const AGE: Id = Id(75020);
const NODE0: u128 = 75300;
const MAX_NODES: usize = 7;

pub fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement { id, home, ty, link: None, valid: None })
}

pub fn link(id: Id, home: Id, ty: Id, s: Id, o: Term) -> Op {
    Op::Assert(NewElement { id, home, ty, link: Some((s, o)), valid: None })
}

/// Types (Employee `sub_of` Person, Age `refines` Int within 0..150), link
/// types, two Contexts, two libraries, and the Signature Team with the
/// Parameter Agent, bound to Person in team42 and to Robot in team7.
fn schema() -> Delta {
    let r = Term::Ref;
    vec![
        atom(L, p::ROOT, Q_LIBRARY),
        atom(L2, p::ROOT, Q_LIBRARY),
        atom(PERSON, p::ROOT, p::TYPE),
        atom(EMPLOYEE, p::ROOT, p::TYPE),
        link(Id(75100), p::ROOT, p::SUB_OF, EMPLOYEE, r(PERSON)),
        atom(ROBOT, p::ROOT, p::TYPE),
        atom(AGE, p::ROOT, p::TYPE),
        link(Id(75101), p::ROOT, p::REFINES, AGE, r(Id(22))),
        link(Id(75102), p::ROOT, p::MIN_VALUE, AGE, Term::Val(Value::Int(0))),
        link(Id(75103), p::ROOT, p::MAX_VALUE, AGE, Term::Val(Value::Int(150))),
        atom(DEP, p::ROOT, p::LINK_TYPE),
        atom(MANAGER, p::ROOT, p::LINK_TYPE),
        atom(KNOWS, p::ROOT, p::LINK_TYPE),
        atom(VAL, p::ROOT, p::LINK_TYPE),
        atom(TEAM42, p::ROOT, p::CONTEXT),
        atom(TEAM7, p::ROOT, p::CONTEXT),
        atom(TEAM, p::ROOT, p::SIGNATURE),
        atom(AGENT, TEAM, p::PARAMETER),
        link(Id(75110), TEAM42, p::CONFORMS_TO, TEAM42, r(TEAM)),
        link(Id(75111), TEAM42, AGENT, Id(75110), r(PERSON)),
        link(Id(75112), TEAM7, p::CONFORMS_TO, TEAM7, r(TEAM)),
        link(Id(75113), TEAM7, AGENT, Id(75112), r(ROBOT)),
    ]
}

/// The Values of the data and of rule constants, every primitive, with their surface text.
pub fn value_pool() -> Vec<(Value, &'static str)> {
    vec![
        (Value::Bool(true), "(metastrudel.bool \"true\")"),
        (Value::Bool(false), "(metastrudel.bool \"false\")"),
        (Value::Int(-3), "(metastrudel.int \"-3\")"),
        (Value::Int(0), "0"),
        (Value::Int(5), "5"),
        (Value::Int(18), "18"),
        (Value::Int(30), "30"),
        (Value::Int(151), "151"),
        (Value::Dec(Dec::new(15, 1)), "(metastrudel.dec \"1.5\")"),
        (Value::Dec(Dec::new(10, 0)), "(metastrudel.dec \"10\")"),
        (Value::Dec(Dec::new(-25, 2)), "(metastrudel.dec \"-0.25\")"),
        (Value::str("a"), "\"a\""),
        (Value::str("b"), "\"b\""),
        (Value::Bytes(vec![0x00, 0xff]), "(metastrudel.bytes \"00ff\")"),
        (Value::Bytes(vec![]), "(metastrudel.bytes \"\")"),
        (Value::Time(5), "(metastrudel.time 5)"),
        (Value::Time(-1), "(metastrudel.time \"-1\")"),
        (Value::Duration(5), "(metastrudel.duration 5)"),
        (Value::Duration(10), "(metastrudel.duration 10)"),
        (Value::Iri(SmolStr::new("http://x")), "(metastrudel.iri \"http://x\")"),
        (Value::Iri(SmolStr::new("http://y")), "(metastrudel.iri \"http://y\")"),
    ]
}

/// The name of a Value's primitive, for the tally.
pub fn prim_name(v: &Value) -> &'static str {
    match v {
        Value::Bool(_) => "bool",
        Value::Int(_) => "int",
        Value::Dec(_) => "dec",
        Value::Str(_) => "str",
        Value::Bytes(_) => "bytes",
        Value::Time(_) => "time",
        Value::Duration(_) => "duration",
        Value::Iri(_) => "iri",
    }
}

pub const PRIMS: [&str; 8] = ["bool", "int", "dec", "str", "bytes", "time", "duration", "iri"];

pub fn node(i: usize) -> Id {
    Id(NODE0 + i as u128)
}

/// The name table of the rule texts.
pub fn names(n_nodes: usize, extra: &[(String, Id)]) -> Vec<NameEntry> {
    let e = |s: &str, target: Id, declared_type: Id| NameEntry { symbol: SmolStr::new(s), target, declared_type };
    let mut ns = vec![
        e("person", PERSON, p::TYPE),
        e("employee", EMPLOYEE, p::TYPE),
        e("robot", ROBOT, p::TYPE),
        e("age", AGE, p::TYPE),
        e("depends_on", DEP, p::LINK_TYPE),
        e("manager", MANAGER, p::LINK_TYPE),
        e("knows", KNOWS, p::LINK_TYPE),
        e("val", VAL, p::LINK_TYPE),
        e("team42", TEAM42, p::CONTEXT),
        e("team7", TEAM7, p::CONTEXT),
        e("agent", AGENT, p::PARAMETER),
    ];
    for i in 0..n_nodes {
        ns.push(e(&format!("n{i}"), node(i), p::NODE));
    }
    for (s, id) in extra {
        ns.push(e(s, *id, Q_PRED));
    }
    ns
}

/* ---------- cases ---------- */

/// A goal argument: a variable or a Term.
#[derive(Clone, Debug)]
pub enum GArg {
    Var(u32),
    Term(Term),
}

/// One solve of a case.
#[derive(Clone, Debug)]
pub struct SolveSpec {
    pub name: String,
    pub as_of: AsOfSpec,
    pub scope: Option<Id>,
    pub pred: Id,
    /// The generator's name of the predicate (none when the goal names no predicate).
    pub pred_name: Option<String>,
    pub args: Vec<GArg>,
    /// The goal's arity differs from its predicate's, or the goal names no predicate.
    pub error_expected: bool,
}

/// A generated case: its commits, its solves, the rule texts (for messages),
/// the features of its data, and per predicate the features its clauses use
/// and the predicates they Call (a solve counts the predicates it reaches).
pub struct Case {
    pub commits: Vec<(Delta, Timestamp)>,
    pub solves: Vec<SolveSpec>,
    pub texts: Vec<(Id, String)>,
    pub features: BTreeSet<&'static str>,
    pub pred_features: BTreeMap<String, BTreeSet<&'static str>>,
    pub calls: BTreeMap<String, BTreeSet<String>>,
    /// The data's nodes are `n0..n{n_nodes-1}`.
    pub n_nodes: usize,
}

/// Generous budgets on both sides: an exhausted outcome is not comparable,
/// since step counts differ between the engines.
pub const STEP_LIMIT: u64 = 1_000_000_000;

impl Case {
    /// The format 1 request of the case.
    pub fn request(&self) -> J {
        let req = Request { format: 1, commits: self.commits.clone(), ..Request::default() };
        let mut j = vectors::request_j(&req);
        j["solves"] = self
            .solves
            .iter()
            .map(|s| {
                let mut m = json!({
                    "name": s.name,
                    "asOf": vectors::as_of_j(&s.as_of),
                    "goal": { "pred": vectors::id_j(s.pred), "args": s.args.iter().map(|a| match a {
                        GArg::Var(i) => json!({ "var": i }),
                        GArg::Term(t) => json!({ "term": vectors::term_j(t) }),
                    }).collect::<Vec<_>>() },
                    "stepLimit": STEP_LIMIT.to_string(),
                });
                if let Some(sc) = s.scope {
                    m["scope"] = vectors::id_j(sc);
                }
                m
            })
            .collect();
        j
    }
}

/// A predicate of the generated rule base.
#[derive(Clone)]
struct Pred {
    name: String,
    arity: usize,
    level: u8,
    /// The name rule texts of L use for it (the L2 predicate is named through the name table).
    call_name: String,
}

/// The body under construction of one clause.
struct Body<'a, 'c> {
    c: &'a mut Choices<'c>,
    lits: Vec<String>,
    bound: Vec<u32>,
    next: u32,
    n_nodes: usize,
    features: &'a mut BTreeSet<&'static str>,
    /// The predicates the clause Calls, by name.
    calls: &'a mut Vec<String>,
}

const LINK_TYPES: [&str; 3] = ["depends_on", "knows", "manager"];
const TYPES: [&str; 3] = ["person", "employee", "robot"];
const CMP_OPS: [&str; 6] = ["<", "=<", ">", ">=", "=", "!="];

impl Body<'_, '_> {
    fn fresh(&mut self) -> u32 {
        self.next += 1;
        self.next - 1
    }

    fn node_const(&mut self) -> String {
        format!("n{}", self.c.next(self.n_nodes))
    }

    fn value_const(&mut self) -> String {
        let pool = value_pool();
        let (v, t) = pool[self.c.next(pool.len())].clone();
        self.features.insert(const_feature(&v));
        t.to_string()
    }

    /// An argument of a positive literal: a bound variable, a new one, or a constant.
    fn arg(&mut self, values: bool, new: &mut Vec<u32>) -> String {
        // mostly joins on a bound variable: a cross product of unrelated
        // Matches costs the reference's list-based naive evaluation dearly
        let k = self.c.next(100);
        if k < 65 && !self.bound.is_empty() {
            let v = self.c.pick(&self.bound).unwrap();
            format!("V{v}")
        } else if k < 85 {
            let v = self.fresh();
            new.push(v);
            format!("V{v}")
        } else if values {
            self.value_const()
        } else {
            self.node_const()
        }
    }

    /// The element of an `of`: bound when a variable is bound (an unbound one
    /// ranges over the whole active domain, which the reference's naive
    /// evaluation pays for in every round), rarely a new variable.
    fn of_arg(&mut self, values: bool, new: &mut Vec<u32>) -> String {
        if !self.bound.is_empty() && !self.c.chance(10) {
            format!("V{}", self.c.pick(&self.bound).unwrap())
        } else if self.c.chance(30) {
            self.features.insert("of-unbound");
            let v = self.fresh();
            new.push(v);
            format!("V{v}")
        } else if values {
            self.value_const()
        } else {
            self.node_const()
        }
    }

    /// A bound variable, or a constant when there is none (or sometimes).
    fn bound_arg(&mut self, values: bool) -> String {
        if !self.bound.is_empty() && !self.c.chance(15) {
            format!("V{}", self.c.pick(&self.bound).unwrap())
        } else if values {
            self.value_const()
        } else {
            self.node_const()
        }
    }

    /// A Match or typing literal that binds its new variables.
    fn data_lit(&mut self) -> String {
        let mut new = Vec::new();
        let s = match self.c.next(10) {
            0..=3 => {
                let lt = self.c.pick(&LINK_TYPES).unwrap();
                format!("{lt} {} {}", self.arg(false, &mut new), self.arg(false, &mut new))
            }
            4 => {
                self.features.insert("value-links");
                format!("val {} {}", self.arg(false, &mut new), self.arg(true, &mut new))
            }
            5 => {
                let x = self.arg(false, &mut new);
                let home = match self.c.next(5) {
                    0 => "q.here".to_string(),
                    1 => "team42".to_string(),
                    2 => {
                        let v = self.fresh();
                        new.push(v);
                        format!("V{v}")
                    }
                    _ => "_".to_string(),
                };
                if home == "q.here" {
                    self.features.insert("q.here");
                }
                // a new element with no type would range over every Element in scope
                let x_new = new.iter().any(|v| x == format!("V{v}"));
                let ty = if x_new || self.c.chance(50) { self.c.pick(&TYPES).unwrap() } else { "_" };
                format!("el {x} {home} {ty}")
            }
            6 => {
                let lt = self.c.pick(&LINK_TYPES).unwrap();
                format!("el _ _ {lt} {} {}", self.arg(false, &mut new), self.arg(false, &mut new))
            }
            7 => {
                let t = self.c.pick(&TYPES).unwrap();
                if t != "robot" {
                    self.features.insert("of-sub-of");
                }
                format!("{t} {}", self.of_arg(false, &mut new))
            }
            8 => {
                self.features.insert("of-binding");
                let m = match self.c.next(3) {
                    0 => "team42",
                    1 => "team7",
                    _ => "q.here",
                };
                format!("of {m} {} agent", self.of_arg(false, &mut new))
            }
            _ => {
                self.features.insert("of-refinement");
                format!("age {}", self.of_arg(true, &mut new))
            }
        };
        self.bound.extend(new);
        s
    }

    /// A positive Call of `q` (named `q.call_name`).
    fn call_lit(&mut self, q: &Pred) -> String {
        let mut new = Vec::new();
        let args: Vec<String> = (0..q.arity).map(|_| self.arg(false, &mut new)).collect();
        self.bound.extend(new);
        self.calls.push(q.name.clone());
        format!("{} {}", q.call_name, args.join(" ")).trim_end().to_string()
    }

    /// A scoped goal: a Context constant, or a bound scope variable.
    fn scoped(&mut self, callees: &[Pred]) {
        let scope = if self.c.chance(50) {
            self.features.insert("scoped-const");
            if self.c.chance(50) { "team42".to_string() } else { "team7".to_string() }
        } else {
            self.features.insert("scoped-bound-var");
            let m = self.fresh();
            match self.c.next(3) {
                // `M = team42` binds the scope variable
                0 | 1 => {
                    let ctx = if self.c.chance(50) { "team42" } else { "team7" };
                    self.lits.push(format!("V{m} = {ctx}"));
                }
                // the home of an element binds it (sometimes not a Context)
                _ => {
                    let x = self.node_const();
                    self.lits.push(format!("el {x} V{m} _"));
                }
            }
            self.bound.push(m);
            format!("V{m}")
        };
        let inner = if !callees.is_empty() && self.c.chance(40) {
            let q = self.c.pick(callees).unwrap();
            self.call_lit(&q)
        } else {
            self.data_lit()
        };
        self.lits.push(format!("{scope} |- ({inner})"));
    }

    /// A disjunction of two link literals over the same two new or bound variables.
    fn or_lit(&mut self) {
        self.features.insert("or");
        let mut new = Vec::new();
        let a = self.arg(false, &mut new);
        let b = self.arg(false, &mut new);
        let l1 = self.c.pick(&LINK_TYPES).unwrap();
        let l2 = self.c.pick(&LINK_TYPES).unwrap();
        self.bound.extend(new);
        self.lits.push(format!("({l1} {a} {b} ; {l2} {a} {b})"));
    }

    /// A test on bound variables: a negation or a comparison.
    fn test(&mut self, lower: &[Pred]) {
        match self.c.next(4) {
            0 | 1 if !lower.is_empty() => {
                self.features.insert("neg-call");
                let q = self.c.pick(lower).unwrap();
                self.calls.push(q.name.clone());
                let args: Vec<String> = (0..q.arity)
                    .map(|_| if self.c.chance(20) { "_".to_string() } else { self.bound_arg(false) })
                    .collect();
                self.lits.push(format!("not ({} {})", q.call_name, args.join(" ")).replace(" )", ")"));
            }
            0 | 1 => {
                self.features.insert("neg-match");
                let x = self.bound_arg(false);
                let g = match self.c.next(4) {
                    0 => format!("{} {x} _", self.c.pick(&LINK_TYPES).unwrap()),
                    1 => format!("{} _ {x}", self.c.pick(&LINK_TYPES).unwrap()),
                    2 => format!("el {x} _ {}", self.c.pick(&TYPES).unwrap()),
                    _ => format!("val {x} {}", self.bound_arg(true)),
                };
                if self.c.chance(25) {
                    self.features.insert("scoped-const");
                    self.lits.push(format!("team42 |- (not ({g}))"));
                } else {
                    self.lits.push(format!("not ({g})"));
                }
            }
            _ => {
                self.features.insert("comparison");
                let op = self.c.pick(&CMP_OPS).unwrap();
                let a = self.bound_arg(true);
                let b = if self.c.chance(50) { self.value_const() } else { self.bound_arg(true) };
                self.lits.push(format!("{a} {op} {b}"));
            }
        }
    }
}

fn const_feature(v: &Value) -> &'static str {
    match v {
        Value::Bool(_) => "const-bool",
        Value::Int(_) => "const-int",
        Value::Dec(_) => "const-dec",
        Value::Str(_) => "const-str",
        Value::Bytes(_) => "const-bytes",
        Value::Time(_) => "const-time",
        Value::Duration(_) => "const-duration",
        Value::Iri(_) => "const-iri",
    }
}

/// One clause of `me` (index `i` of `preds`): positive literals and tests,
/// interleaved, then the head over bound variables.
fn clause(
    c: &mut Choices,
    preds: &[Pred],
    i: usize,
    n_nodes: usize,
    features: &mut BTreeSet<&'static str>,
    calls: &mut Vec<String>,
) -> String {
    let me = &preds[i];
    let same_or_lower: Vec<Pred> = preds.iter().filter(|q| q.level <= me.level).cloned().collect();
    let lower: Vec<Pred> = preds.iter().filter(|q| q.level < me.level).cloned().collect();
    let mut b = Body { c, lits: Vec::new(), bound: Vec::new(), next: 0, n_nodes, features, calls };
    let steps = 1 + b.c.next(3);
    for k in 0..steps {
        let r = b.c.next(100);
        if k > 0 && r < 30 && (!b.bound.is_empty()) {
            b.test(&lower);
        } else if r < 50 && !same_or_lower.is_empty() {
            let q = b.c.pick(&same_or_lower).unwrap();
            if q.name == me.name {
                b.features.insert("self-recursion");
            } else if q.level == me.level {
                b.features.insert("same-level-call");
            }
            let l = b.call_lit(&q);
            b.lits.push(l);
        } else if r < 58 {
            // scoped goals cost the reference most (a Match in a Context
            // checks membership over the whole view), so they are rarer
            b.scoped(&same_or_lower);
        } else if r < 66 {
            b.or_lit();
        } else if r < 74 {
            // `X = t` binds
            b.features.insert("eq-binds");
            let v = b.fresh();
            let t = if b.c.chance(50) { b.value_const() } else { b.node_const() };
            b.lits.push(format!("V{v} = {t}"));
            b.bound.push(v);
        } else {
            let l = b.data_lit();
            b.lits.push(l);
        }
    }
    // every head argument is a bound variable (or, rarely, a constant)
    let mut head = Vec::new();
    for _ in 0..me.arity {
        if b.bound.is_empty() || b.c.chance(8) {
            head.push(b.node_const());
            continue;
        }
        head.push(format!("V{}", b.c.pick(&b.bound).unwrap()));
    }
    if b.lits.is_empty() {
        b.lits.push("el n0 _ _".into());
    }
    let h = if head.is_empty() { me.name.clone() } else { format!("{} {}", me.name, head.join(" ")) };
    format!("{h} :- {}.", b.lits.join(", "))
}

/// A clause of one data literal over new variables (or a binding to a
/// constant), its head over them: the facts the other clauses build on, and
/// the way Values reach the answers.
fn base_clause(c: &mut Choices, me: &Pred, n_nodes: usize, features: &mut BTreeSet<&'static str>) -> String {
    let pool = value_pool();
    let body = match c.next(6) {
        0 | 1 => {
            features.insert("value-links");
            "val V0 V1".to_string()
        }
        2 => format!("{} V0 V1", LINK_TYPES[c.next(3)]),
        3 => format!("el V0 _ {}, V1 = V0", TYPES[c.next(3)]),
        4 => {
            let (v, t) = pool[c.next(pool.len())].clone();
            features.insert("eq-binds");
            features.insert(const_feature(&v));
            format!("V0 = n{}, V1 = {t}", c.next(n_nodes))
        }
        _ => "depends_on V0 V1".to_string(),
    };
    // the last argument is mostly V1, the Value of a `val` Link
    let head: Vec<String> =
        (0..me.arity).map(|k| if k + 1 == me.arity && c.chance(75) { "V1".into() } else { format!("V{}", c.next(2)) }).collect();
    if head.is_empty() {
        format!("{} :- {body}.", me.name)
    } else {
        format!("{} {} :- {body}.", me.name, head.join(" "))
    }
}

/// The id of the predicate `name/arity` of `home`, read off the codec's parse of a fact.
pub fn pred_id(codec: &dyn Codec, home: Id, name: &str, arity: usize) -> Result<Id, String> {
    let text: String = std::iter::once(name).chain((0..arity).map(|_| "0")).collect::<Vec<_>>().join(" ") + ".";
    let (prog, _, _) = codec.parse(&text, &[], home).map_err(|e| format!("probe {text}: {e:?}"))?;
    prog.clauses.first().map(|c| c.pred).ok_or_else(|| format!("probe {text}: no clause"))
}

pub fn encode(codec: &dyn Codec, home: Id, text: &str, ns: &[NameEntry]) -> Result<Vec<Op>, String> {
    let (prog, locals, _) = codec.parse(text, ns, home).map_err(|e| format!("the generated text does not parse: {e:?}\n{text}"))?;
    let els = codec.encode(home, &prog, &locals).map_err(|e| format!("the generated program does not encode: {e:?}\n{text}"))?;
    Ok(els.into_iter().map(Op::Assert).collect())
}

/// Generate a case from the choices `ch`, encoding its rule texts with `codec`.
// @tg: implements:: [[openspec:reasoning#Datalog engine agrees with the reference]]
pub fn generate(ch: &[u32], codec: &dyn Codec) -> Result<Case, String> {
    let mut c = Choices { ch, i: 0 };
    let mut features = BTreeSet::new();
    // data
    let n_nodes = 3 + c.next(MAX_NODES - 2);
    let homes = [p::ROOT, TEAM42, TEAM7];
    let tys = [p::NODE, PERSON, EMPLOYEE, ROBOT];
    let mut data = Vec::new();
    for i in 0..n_nodes {
        let ty = c.pick(&tys).unwrap();
        if ty == EMPLOYEE {
            features.insert("data-employee");
        }
        data.push(atom(node(i), c.pick(&homes).unwrap(), ty));
    }
    let mut next_link = 75400u128;
    let mut fresh_link = || {
        next_link += 1;
        Id(next_link)
    };
    let pool = value_pool();
    for _ in 0..2 + c.next(9) {
        let lt = c.pick(&[DEP, DEP, KNOWS, MANAGER]).unwrap();
        let (s, o) = (node(c.next(n_nodes)), node(c.next(n_nodes)));
        data.push(link(fresh_link(), c.pick(&homes).unwrap(), lt, s, Term::Ref(o)));
    }
    for _ in 0..c.next(4) {
        let m = c.pick(&[TEAM42, TEAM7]).unwrap();
        data.push(link(fresh_link(), m, p::MEMBERSHIP, m, Term::Ref(node(c.next(n_nodes)))));
    }
    for _ in 0..2 + c.next(8) {
        let v = pool[c.next(pool.len())].0.clone();
        data.push(link(fresh_link(), c.pick(&homes).unwrap(), VAL, node(c.next(n_nodes)), Term::Val(v)));
    }
    // the rule base: predicates of L at levels 0..=2, and sometimes one of L2
    let mut preds: Vec<Pred> = (0..1 + c.next(3))
        .map(|i| {
            let name = format!("p{i}");
            let arity = if c.chance(15) { 0 } else { 1 + c.next(2) };
            Pred { call_name: name.clone(), name, arity, level: c.next(2) as u8 }
        })
        .collect();
    let mut texts: Vec<(Id, String)> = Vec::new();
    let mut pred_features: BTreeMap<String, BTreeSet<&'static str>> = BTreeMap::new();
    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut extra_names = Vec::new();
    let mut l2_pred = None;
    if c.chance(25) {
        let r = Pred { name: "r0".into(), call_name: "r0".into(), arity: 1 + c.next(2), level: 0 };
        let all = vec![r.clone()];
        let mut text = Vec::new();
        for _ in 0..1 + c.next(2) {
            let (f, cs) = (pred_features.entry("r0".into()).or_default(), calls.entry("r0".into()).or_default());
            let mut called = Vec::new();
            text.push(clause(&mut c, &all, 0, n_nodes, f, &mut called));
            cs.extend(called);
        }
        texts.push((L2, text.join("\n")));
        let id = pred_id(codec, L2, "r0", r.arity)?;
        extra_names.push(("lib2_r0".to_string(), id));
        l2_pred = Some((id, r.arity));
        preds.push(Pred { call_name: "lib2_r0".into(), ..r });
    }
    let n_l = preds.len() - usize::from(l2_pred.is_some());
    let mut l_clauses = Vec::new();
    for i in 0..n_l {
        for k in 0..1 + usize::from(c.chance(25)) {
            let name = preds[i].name.clone();
            let f = pred_features.entry(name.clone()).or_default();
            if k == 0 && c.chance(50) {
                l_clauses.push(base_clause(&mut c, &preds[i], n_nodes, f));
            } else {
                let mut called = Vec::new();
                l_clauses.push(clause(&mut c, &preds, i, n_nodes, f, &mut called));
                calls.entry(name).or_default().extend(called);
            }
        }
    }
    // the clauses of L in one program, or split in two
    if l_clauses.len() > 1 && c.chance(25) {
        features.insert("two-programs");
        let k = 1 + c.next(l_clauses.len() - 1);
        texts.push((L, l_clauses[..k].join("\n")));
        texts.push((L, l_clauses[k..].join("\n")));
    } else {
        texts.push((L, l_clauses.join("\n")));
    }
    let ns = names(n_nodes, &extra_names);
    let mut rules = Vec::new();
    for (h, t) in &texts {
        for o in encode(codec, *h, t, &ns)? {
            if !rules.contains(&o) {
                rules.push(o);
            }
        }
    }
    let mut commits = vec![(schema(), 100), (data, 200), (rules, 300)];
    let mut last_tx = 300;
    if c.chance(20) {
        features.insert("later-commit");
        let mut d = Vec::new();
        for _ in 0..1 + c.next(3) {
            let (s, o) = (node(c.next(n_nodes)), node(c.next(n_nodes)));
            d.push(link(fresh_link(), c.pick(&homes).unwrap(), DEP, s, Term::Ref(o)));
        }
        commits.push((d, 400));
        last_tx = 400;
    }
    // the solves
    let mut solves = Vec::new();
    for k in 0..1 + usize::from(c.chance(25)) {
        let (pred, arity, name) = if let Some((id, a)) = l2_pred.filter(|_| c.chance(15)) {
            (id, a, "r0".to_string())
        } else {
            let q = &preds[c.next(n_l)];
            (pred_id(codec, L, &q.name, q.arity)?, q.arity, q.name.clone())
        };
        let (pred, arity, pred_name, error_expected) = match c.next(100) {
            0..=2 => (pred, arity + 1, Some(name), true),
            3..=4 => (node(0), arity, None, true),
            _ => (pred, arity, Some(name), false),
        };
        let args = (0..arity)
            .map(|i| match c.next(100) {
                0..=9 => GArg::Term(Term::Ref(node(c.next(n_nodes)))),
                10..=14 => GArg::Term(Term::Val(pool[c.next(pool.len())].0.clone())),
                15..=24 if i > 0 => GArg::Var(0),
                _ => GArg::Var(i as u32),
            })
            .collect();
        let scope = match c.next(100) {
            0..=39 => None,
            40..=52 => Some(TEAM42),
            53..=64 => Some(TEAM7),
            65..=94 => Some(p::ROOT),
            _ => Some(node(c.next(n_nodes))),
        };
        let tx = if last_tx == 400 && c.chance(50) { Some(300) } else { None };
        solves.push(SolveSpec {
            name: format!("s{k}"),
            as_of: AsOfSpec { tx, valid: None },
            scope,
            pred,
            pred_name,
            args,
            error_expected,
        });
    }
    Ok(Case { commits, solves, texts, features, pred_features, calls, n_nodes })
}

/* ---------- comparing ---------- */

/// The comparable part of a reference solve reply: `{"error": kind}`, or the
/// outcome, the answer set and the routes; `None` when the reference did not
/// run it (an SCC routed to lean-elpi).
pub fn ref_reply(r: &J) -> Option<J> {
    if let Some(e) = r.get("error") {
        let kind = e.as_object().and_then(|m| m.keys().next().cloned()).unwrap_or_else(|| e.to_string());
        return Some(json!({ "error": kind }));
    }
    if r["outcome"] == "not-run" {
        return None;
    }
    let mut answers: Vec<J> = r["answers"].as_array().cloned().unwrap_or_default();
    answers.sort_by_key(|a| a.to_string());
    answers.dedup();
    let mut routes: Vec<J> = r["routes"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|x| {
            let mut scc: Vec<String> = x["scc"].as_array().into_iter().flatten().map(|i| i.as_str().unwrap_or("").to_string()).collect();
            scc.sort();
            json!({ "scc": scc, "route": x["route"] })
        })
        .collect();
    routes.sort_by_key(|x| x.to_string());
    Some(json!({ "outcome": r["outcome"], "answers": answers, "routes": routes }))
}

fn outcome_name(o: &Outcome) -> &'static str {
    match o {
        Outcome::Complete => "complete",
        Outcome::Truncated => "truncated",
        Outcome::Exhausted => "exhausted",
        Outcome::Cancelled => "cancelled",
        Outcome::Failed(_) => "failed",
    }
}

/// The comparable part of the reasoner's result, in the shape of [`ref_reply`].
pub fn rust_reply(r: &Result<Solutions, ReasonError>) -> J {
    match r {
        Err(e) => json!({ "error": e.kind() }),
        Ok(s) => {
            let mut answers: Vec<J> =
                s.answers.iter().map(|a| J::Array(a.iter().map(vectors::term_j).collect())).collect();
            answers.sort_by_key(|a| a.to_string());
            answers.dedup();
            let mut routes: Vec<J> = s
                .routes
                .iter()
                .map(|(scc, route)| {
                    let mut ids: Vec<String> = scc.iter().map(|i| vectors::id_j(*i).as_str().unwrap().to_string()).collect();
                    ids.sort();
                    json!({ "scc": ids, "route": route.name() })
                })
                .collect();
            routes.sort_by_key(|x| x.to_string());
            json!({ "outcome": outcome_name(&s.outcome), "answers": answers, "routes": routes })
        }
    }
}

/// What a run exercised: per feature, the number of solves (run by both
/// sides) whose rule base or goal used it.
#[derive(Default, Debug, Clone)]
pub struct Tally {
    pub cases: usize,
    pub solves: usize,
    pub compared: usize,
    /// Solves the reference did not run (an SCC routed to lean-elpi).
    pub not_run: usize,
    pub features: BTreeMap<String, usize>,
}

/// The features every run must hit.
pub fn required() -> Vec<String> {
    let mut r: Vec<String> = [
        "recursion",
        "mutual-recursion",
        "neg-call",
        "neg-match",
        "scoped-const",
        "scoped-bound-var",
        "comparison",
        "eq-binds",
        "scope-all",
        "of-sub-of",
        "of-binding",
        "of-refinement",
        "q.here",
        "or",
        "two-libraries",
        "nonempty-answers",
        "error:unknown-predicate",
        "error:arity",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    for p in PRIMS {
        r.push(format!("const-{p}"));
        r.push(format!("answer-{p}"));
    }
    r
}

impl Tally {
    /// The required features never hit.
    pub fn missing(&self) -> Vec<String> {
        required().into_iter().filter(|f| self.features.get(f).copied().unwrap_or(0) == 0).collect()
    }

    fn hit(&mut self, f: impl Into<String>) {
        *self.features.entry(f.into()).or_default() += 1;
    }

    /// Count one compared solve: the case's features, what the reference reply shows.
    pub fn count(&mut self, case: &Case, s: &SolveSpec, reference: &J, cmp: &J) {
        self.compared += 1;
        for f in &case.features {
            self.hit(*f);
        }
        // the features of the predicates the goal reaches
        let mut reached: Vec<String> = s.pred_name.iter().cloned().collect();
        let mut k = 0;
        while k < reached.len() {
            for q in case.calls.get(&reached[k]).into_iter().flatten() {
                if !reached.contains(q) {
                    reached.push(q.clone());
                }
            }
            k += 1;
        }
        let mut fs: BTreeSet<&'static str> = BTreeSet::new();
        for q in &reached {
            fs.extend(case.pred_features.get(q).into_iter().flatten());
        }
        if reached.iter().any(|q| q == "r0") && reached.iter().any(|q| q != "r0") {
            fs.insert("two-libraries");
        }
        for f in &fs {
            self.hit(*f);
        }
        let sccs: Vec<Vec<J>> =
            reference["routes"].as_array().into_iter().flatten().map(|x| x["scc"].as_array().cloned().unwrap_or_default()).collect();
        if sccs.iter().any(|c| c.len() > 1) {
            self.hit("mutual-recursion");
        }
        if fs.contains("self-recursion") || sccs.iter().any(|c| c.len() > 1) {
            self.hit("recursion");
        }
        if s.scope.is_none() {
            self.hit("scope-all");
        }
        if let Some(e) = cmp.get("error") {
            self.hit(format!("error:{}", e.as_str().unwrap_or("?")));
            return;
        }
        let answers = cmp["answers"].as_array().cloned().unwrap_or_default();
        if !answers.is_empty() {
            self.hit("nonempty-answers");
        }
        let mut prims = BTreeSet::new();
        for a in &answers {
            for t in a.as_array().into_iter().flatten() {
                if let Some(v) = t.get("val").and_then(|v| v.as_object()) {
                    if let Some(k) = v.keys().next() {
                        prims.insert(k.clone());
                    }
                }
            }
        }
        for p in prims {
            self.hit(format!("answer-{p}"));
        }
    }

    /// One line per feature, for the run's report.
    pub fn report(&self) -> String {
        let mut s = format!(
            "{} cases, {} solves: {} compared, {} not run by the reference (lean-elpi routes)\n",
            self.cases, self.solves, self.compared, self.not_run
        );
        let mut keys: BTreeSet<String> = self.features.keys().cloned().collect();
        keys.extend(required());
        for k in keys {
            s.push_str(&format!("  {k:<26} {}\n", self.features.get(&k).copied().unwrap_or(0)));
        }
        s
    }
}

/// The failure message of a divergence: the case as a format 1 vector (its
/// solves included) for `cargo xtask save-vector`, the rule texts and the
/// two compared replies.
pub fn divergence(case: &Case, req: &J, lean: &J, solve: &SolveSpec, reference: &J, got: &J) -> String {
    let vector = json!({ "format": 1, "capability": "regressions", "requirement": "generated",
        "scenario": "reasoning divergence", "request": req, "expected": lean });
    let texts: Vec<String> = case.texts.iter().map(|(h, t)| format!("-- in {:?}:\n{t}", h)).collect();
    format!(
        "the Datalog reasoner and metastrudel-ref diverge on solve {} ({:?} in {:?} as of {:?}):\n\
         reference: {reference}\nreasoner:  {got}\nrules:\n{}\nVECTOR: {vector}",
        solve.name,
        solve.pred,
        solve.scope,
        solve.as_of,
        texts.join("\n")
    )
}

/// Ask the reference for the case's solves: the full reply, and per solve its
/// reply under `solves.<name>`, through `ask` (a [`crate::RefProcess`], or
/// [`crate::ask`]). Every commit must be accepted.
pub fn ask_reference(case: &Case, ask: &mut dyn FnMut(&J) -> J) -> Result<(J, J, Vec<J>), String> {
    let req = case.request();
    let lean = ask(&req);
    for (i, c) in lean["commits"].as_array().into_iter().flatten().enumerate() {
        if c.pointer("/result/ok").is_none() {
            return Err(format!("the reference rejected generated commit {i}: {c}"));
        }
    }
    let replies = case
        .solves
        .iter()
        .map(|s| lean.pointer(&format!("/solves/{}", s.name)).cloned().unwrap_or(J::Null))
        .collect();
    Ok((req, lean, replies))
}

/// A hand-written case, to minimise a divergence or time the reference: the
/// data `generate` draws from `ch`, the rule text `text` in L, and one solve
/// of `name/arity` (all arguments variables) in `scope`.
pub fn probe(ch: &[u32], codec: &dyn Codec, text: &str, name: &str, arity: usize, scope: Option<Id>) -> Result<Case, String> {
    let mut case = generate(ch, codec)?;
    let ns = names(case.n_nodes, &[]);
    let rules = encode(codec, L, text, &ns)?;
    case.commits.truncate(2);
    case.commits.push((rules, 300));
    case.texts = vec![(L, text.to_string())];
    case.solves = vec![SolveSpec {
        name: "s0".into(),
        as_of: AsOfSpec { tx: None, valid: None },
        scope,
        pred: pred_id(codec, L, name, arity)?,
        pred_name: Some(name.to_string()),
        args: (0..arity as u32).map(GArg::Var).collect(),
        error_expected: false,
    }];
    Ok(case)
}
