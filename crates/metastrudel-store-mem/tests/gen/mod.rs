//! The M0 commit generator, shared by the store and query differentials: an
//! interpreter over random choices that builds commits from the prelude.
#![allow(dead_code)]

use metastrudel_core::identity::{content_id, key_link_id, HashFn};
use metastrudel_core::kernel::{live_set, Graph, Present};
use metastrudel_core::prelude as p;
use metastrudel_core::*;

/* ---------- the generator: an interpreter over random choices ---------- */

pub struct Choices<'a> {
    pub ch: &'a [u32],
    pub i: usize,
}

impl Choices<'_> {
    pub fn next(&mut self, n: usize) -> usize {
        let v = self.ch.get(self.i).copied().unwrap_or(0) as usize;
        self.i += 1;
        if n == 0 {
            0
        } else {
            v % n
        }
    }
    pub fn chance(&mut self, pct: usize) -> bool {
        self.next(100) < pct
    }
    pub fn pick<T: Clone>(&mut self, xs: &[T]) -> Option<T> {
        if xs.is_empty() {
            None
        } else {
            Some(xs[self.next(xs.len())].clone())
        }
    }
}

pub struct World {
    pub g: Graph,
    pub hash: HashFn,
    pub next: u128,
    pub clock: Timestamp,
}

pub fn atom(id: Id, home: Id, ty: Id, valid: Option<Interval>) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid,
    })
}
pub fn link(id: Id, home: Id, ty: Id, s: Id, o: Term, valid: Option<Interval>) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: Some((s, o)),
        valid,
    })
}

impl World {
    pub fn fresh(&mut self) -> Id {
        self.next += 1;
        Id(self.next)
    }
    pub fn live(&self) -> Present {
        Present::new(live_set(&self.g))
    }
    pub fn client(&self) -> Vec<Element> {
        live_set(&self.g)
            .into_iter()
            // the generator's pool leaves out the prelude and the shipped vocabulary
            .filter(|e| !e.id.is_reserved())
            .collect()
    }
    pub fn retracted(&self) -> Vec<Element> {
        let s = self.live();
        self.g
            .iter()
            .filter(|e| !e.live() && !s.has(e.id))
            .cloned()
            .collect()
    }
}

pub fn value(c: &mut Choices) -> Value {
    match c.next(9) {
        0 => Value::Bool(c.chance(50)),
        1 => Value::Int(c.next(2000) as i64 - 1000),
        2 => Value::dec(c.next(100_000) as i128 - 50_000, c.next(5) as u8),
        3 => Value::str(["a", "Alice", "bob", "", "ünïcode"][c.next(5)]),
        4 => Value::Bytes(vec![c.next(256) as u8; c.next(4)]),
        5 => Value::Time(c.next(1_000_000) as i64),
        6 => Value::Duration(c.next(1_000_000) as i64 - 500_000),
        7 => Value::Iri(["urn:x", "http://e/1"][c.next(2)].into()),
        _ => Value::Int(1),
    }
}

/// Content-addressed instance of `ty` (marked with exactly the links in `marks`) in `home`.
pub fn content(w: &World, home: Id, ty: Id, marks: &[Id], amt: i128) -> (Id, Delta) {
    let es: Vec<KeyEntry> = marks
        .iter()
        .enumerate()
        .map(|(i, l)| KeyEntry {
            ty: *l,
            object: Term::Val(Value::dec(amt + i as i128, 0)),
            subs: vec![],
        })
        .collect();
    let id = content_id(w.hash, home, ty, &es);
    let mut d = vec![atom(id, home, ty, None)];
    for e in &es {
        d.push(link(
            key_link_id(w.hash, id, e),
            home,
            e.ty,
            id,
            e.object.clone(),
            None,
        ));
    }
    (id, d)
}

/// One action: good (likely accepted) or a fault aimed at one rule.
pub fn action(w: &mut World, c: &mut Choices, fault: bool) -> Delta {
    let s = w.live();
    let client = w.client();
    let atom_types: Vec<Id> = client
        .iter()
        .filter(|e| e.is_atom() && e.ty == p::TYPE && s.marks(e.id).is_empty())
        .map(|e| e.id)
        .collect();
    let content_types: Vec<Id> = client
        .iter()
        .filter(|e| e.is_atom() && e.ty == p::TYPE && !s.marks(e.id).is_empty())
        .map(|e| e.id)
        .collect();
    let attrs: Vec<Id> = client
        .iter()
        .filter(|e| e.ty == p::ATTRIBUTE)
        .map(|e| e.id)
        .collect();
    let mut contexts: Vec<Id> = client
        .iter()
        .filter(|e| s.is_context(e.id))
        .map(|e| e.id)
        .collect();
    contexts.push(p::ROOT);
    let data: Vec<Element> = client
        .iter()
        .filter(|e| e.is_atom() && atom_types.contains(&e.ty))
        .cloned()
        .collect();
    let contents: Vec<Element> = client
        .iter()
        .filter(|e| e.is_atom() && content_types.contains(&e.ty))
        .cloned()
        .collect();
    let links: Vec<Element> = client.iter().filter(|e| e.is_link()).cloned().collect();
    let sub_ofs: Vec<Element> = links
        .iter()
        .filter(|e| e.ty == p::SUB_OF)
        .cloned()
        .collect();
    let key_links: Vec<Element> = links.iter().filter(|e| s.is_key_link(e)).cloned().collect();
    let t = w.clock;
    if !fault {
        match c.next(14) {
            0 => vec![atom(w.fresh(), p::ROOT, p::TYPE, None)],
            1 => vec![atom(w.fresh(), p::ROOT, p::ATTRIBUTE, None)],
            2 => {
                let home = c.pick(&contexts).unwrap();
                vec![atom(w.fresh(), home, p::CONTEXT, None)]
            }
            3 | 4 => match c.pick(&atom_types) {
                Some(ty) => {
                    let home = c.pick(&contexts).unwrap();
                    let valid = if c.chance(20) {
                        Some(Interval::from(t + 1_000_000))
                    } else {
                        None
                    };
                    vec![atom(w.fresh(), home, ty, valid)]
                }
                None => vec![atom(w.fresh(), p::ROOT, p::TYPE, None)],
            },
            5 | 6 => match (c.pick(&data), c.pick(&attrs)) {
                (Some(x), Some(a)) => {
                    vec![link(w.fresh(), x.home, a, x.id, Term::Val(value(c)), None)]
                }
                _ => vec![atom(w.fresh(), p::ROOT, p::ATTRIBUTE, None)],
            },
            7 => match (c.pick(&contexts), c.pick(&data)) {
                (Some(m), Some(x)) => vec![link(
                    w.fresh(),
                    p::ROOT,
                    p::MEMBERSHIP,
                    m,
                    Term::Ref(x.id),
                    None,
                )],
                _ => vec![],
            },
            8 => {
                if atom_types.len() >= 2 {
                    let a = c.pick(&atom_types).unwrap();
                    let b = c.pick(&atom_types).unwrap();
                    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                    if lo != hi && !sub_ofs.iter().any(|l| l.link == Some((hi, Term::Ref(lo)))) {
                        return vec![link(w.fresh(), p::ROOT, p::SUB_OF, hi, Term::Ref(lo), None)];
                    }
                }
                vec![atom(w.fresh(), p::ROOT, p::TYPE, None)]
            }
            9 => match c.pick(&client) {
                Some(x) => vec![Op::Retract(x.id)],
                None => vec![],
            },
            10 | 11 => match c.pick(&content_types) {
                Some(ty) => {
                    let marks = s.marks(ty).to_vec();
                    let home = c.pick(&contexts).unwrap();
                    content(w, home, ty, &marks, c.next(20) as i128).1
                }
                None => {
                    let (m, a) = (w.fresh(), w.fresh());
                    vec![
                        atom(m, p::ROOT, p::TYPE, None),
                        atom(a, p::ROOT, p::ATTRIBUTE, None),
                        link(w.fresh(), p::ROOT, p::KEY, m, Term::Ref(a), None),
                    ]
                }
            },
            12 => match c.pick(&w.retracted()) {
                Some(old) if !content_types.contains(&old.ty) || old.is_atom() => {
                    vec![Op::Assert(NewElement {
                        id: old.id,
                        home: old.home,
                        ty: old.ty,
                        link: old.link.clone(),
                        valid: if old.id.is_hashed() {
                            None
                        } else {
                            Some(Interval::from(t))
                        },
                    })]
                }
                _ => vec![],
            },
            _ => match c.pick(&data) {
                // valid-time correction
                Some(x) => vec![
                    Op::Retract(x.id),
                    atom(x.id, x.home, x.ty, Some(Interval::from(x.valid.start - 10))),
                ],
                None => vec![],
            },
        }
    } else {
        // rare rules get extra weight: 20–27 map to id-collision, member-type, context-type, sub-cycle
        let k = match c.next(32) {
            20..=22 => 17,
            23 | 24 => 10,
            25 => 11,
            26 | 27 => 7,
            28 | 29 => 19,
            30 | 31 => 18,
            k => k,
        };
        match k {
            0 => vec![Op::Retract(w.fresh())],
            1 => match c.pick(&data) {
                Some(x) => vec![link(
                    w.fresh(),
                    x.home,
                    attrs.first().copied().unwrap_or(p::SUB_OF),
                    x.id,
                    Term::Val(Value::Dec(Dec {
                        mantissa: 1,
                        scale: 29,
                    })),
                    None,
                )],
                None => vec![atom(
                    w.fresh(),
                    p::ROOT,
                    p::TYPE,
                    Some(Interval::new(5, Some(5))),
                )],
            },
            2 => vec![link(
                w.fresh(),
                p::ROOT,
                attrs.first().copied().unwrap_or(p::SUB_OF),
                w.fresh(),
                Term::Val(Value::Int(1)),
                None,
            )],
            3 => match c.pick(&atom_types) {
                Some(ty) => vec![atom(Id(w.fresh().0 | Id::KIND_BIT), p::ROOT, ty, None)],
                None => vec![atom(Id(w.fresh().0 | Id::KIND_BIT), p::ROOT, p::TYPE, None)],
            },
            4 => match (c.pick(&atom_types), c.pick(&attrs)) {
                (Some(ty), Some(a)) => vec![link(
                    w.fresh(),
                    p::ROOT,
                    a,
                    ty,
                    Term::Val(Value::str("x")),
                    None,
                )],
                _ => vec![],
            },
            5 => vec![if c.chance(50) {
                Op::Retract(p::CONTEXT)
            } else {
                atom(Id(500), p::ROOT, p::TYPE, None)
            }],
            6 => match c.pick(&atom_types) {
                Some(ty) => vec![link(
                    w.fresh(),
                    p::ROOT,
                    p::KEY,
                    ty,
                    Term::Val(Value::str("amount")),
                    None,
                )],
                None => vec![link(
                    w.fresh(),
                    p::ROOT,
                    p::SUB_OF,
                    p::NODE,
                    Term::Ref(p::EDGE),
                    None,
                )],
            },
            7 => match c.pick(&sub_ofs) {
                Some(l) => {
                    let (a, b) = (l.subject().unwrap(), l.object_ref().unwrap());
                    vec![link(w.fresh(), p::ROOT, p::SUB_OF, b, Term::Ref(a), None)]
                }
                None => vec![],
            },
            8 => match (c.pick(&data), c.pick(&atom_types)) {
                (Some(x), Some(ty)) => vec![atom(w.fresh(), x.id, ty, None)],
                _ => vec![],
            },
            9 => {
                let homes: Vec<Id> = contexts
                    .iter()
                    .copied()
                    .filter(|m| *m != p::ROOT && client.iter().any(|e| e.home == *m && e.id != *m))
                    .collect();
                match c.pick(&homes) {
                    Some(m) => vec![Op::Retract(m)],
                    None => vec![],
                }
            }
            10 => {
                let used: Vec<Id> = attrs
                    .iter()
                    .copied()
                    .filter(|a| links.iter().any(|l| l.ty == *a))
                    .collect();
                match c.pick(&used) {
                    Some(a) => vec![link(
                        w.fresh(),
                        p::ROOT,
                        p::SUB_OF,
                        a,
                        Term::Ref(p::MEMBERSHIP),
                        None,
                    )],
                    None => vec![],
                }
            }
            11 => {
                // a context type in use: create it, or retract its sub_of link
                let ct_links: Vec<Element> = sub_ofs
                    .iter()
                    .filter(|l| l.object_ref() == Some(p::CONTEXT))
                    .cloned()
                    .collect();
                match c.pick(&ct_links) {
                    Some(l) => vec![Op::Retract(l.id)],
                    None => {
                        let (ct, x, y) = (w.fresh(), w.fresh(), w.fresh());
                        let ty = atom_types.first().copied().unwrap_or(p::TYPE);
                        vec![
                            atom(ct, p::ROOT, p::TYPE, None),
                            link(
                                w.fresh(),
                                p::ROOT,
                                p::SUB_OF,
                                ct,
                                Term::Ref(p::CONTEXT),
                                None,
                            ),
                            atom(x, p::ROOT, ct, None),
                            atom(y, x, if ty == p::TYPE { ct } else { ty }, None),
                        ]
                    }
                }
            }
            12 => match (c.pick(&data), c.pick(&attrs)) {
                (Some(x), Some(a)) => vec![link(
                    w.fresh(),
                    x.home,
                    a,
                    x.id,
                    Term::Val(Value::Int(2)),
                    Some(Interval::from(x.valid.start.saturating_sub(1_000))),
                )],
                _ => vec![],
            },
            13 => {
                let used: Vec<Id> = atom_types
                    .iter()
                    .copied()
                    .filter(|ty| client.iter().any(|e| e.ty == *ty))
                    .collect();
                match c.pick(&used) {
                    Some(ty) => vec![Op::Retract(ty)],
                    None => vec![],
                }
            }
            14 => match (c.pick(&content_types), c.pick(&attrs)) {
                (Some(ty), Some(a)) if !s.marks(ty).contains(&a) => {
                    vec![link(w.fresh(), p::ROOT, p::KEY, ty, Term::Ref(a), None)]
                }
                _ => vec![],
            },
            15 => match c.pick(&content_types) {
                Some(ty) => {
                    let marks = s.marks(ty).to_vec();
                    let (_, mut d) = content(w, p::ROOT, ty, &marks, 1000 + c.next(50) as i128);
                    if c.chance(50) {
                        d.truncate(1); // a missing key link
                    } else if let Op::Assert(n) = &mut d[0] {
                        n.id = Id(w.next | Id::KIND_BIT); // a wrong id
                    }
                    d
                }
                None => vec![],
            },
            16 => match c.pick(&key_links) {
                Some(k) => vec![Op::Retract(k.id)],
                None => vec![],
            },
            17 => {
                // id-collision under the weak hash: other content with the id of a live content atom
                let mut out = vec![];
                if let Some(x) = c.pick(&contents) {
                    let marks = s.marks(x.ty).to_vec();
                    let theirs: Vec<Id> = client
                        .iter()
                        .filter(|l| l.subject() == Some(x.id))
                        .map(|l| l.id)
                        .collect();
                    for amt in 0..3000 {
                        let (id, d) = content(w, x.home, x.ty, &marks, amt);
                        let new_kl = d
                            .iter()
                            .skip(1)
                            .any(|o| matches!(o, Op::Assert(n) if !theirs.contains(&n.id)));
                        if id == x.id && new_kl {
                            out = d;
                            break;
                        }
                    }
                }
                out
            }
            18 => match c.pick(&data) {
                Some(x) => vec![atom(x.id, x.home, x.ty, None)],
                None => vec![],
            },
            _ => {
                let rs: Vec<Element> = w
                    .retracted()
                    .into_iter()
                    .filter(|e| e.is_atom() && !e.id.is_hashed())
                    .collect();
                match (c.pick(&rs), c.pick(&atom_types)) {
                    (Some(old), Some(ty)) if ty != old.ty => vec![atom(old.id, old.home, ty, None)],
                    _ => vec![],
                }
            }
        }
    }
}

