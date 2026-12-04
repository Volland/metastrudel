//! `LeanCodec` and the view helpers against an in-memory store: one test per
//! entry point, through the Lean worker pool.

use metastrudel_codec::*;
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::kernel::Op;
use metastrudel_core::prelude as p;
use metastrudel_core::query::*;
use metastrudel_core::store::{CommitError, CommitResult, NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Id, NewElement, Term, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_id::{SystemClock, UlidGen};
use metastrudel_store_mem::{commit, MemStore};
use std::sync::Arc;

struct Fixture {
    store: MemStore,
    ids: UlidGen,
    lib: Id,
    owns: Id,
    /// The `q:Name` atom that names owns.
    owns_name: Id,
    alice: [Id; 2],
}

fn atom(id: Id, home: Id, ty: Id) -> NewElement {
    NewElement { id, home, ty, link: None, valid: None }
}

/// A keyed `q:Name` atom in `home` with its two key Links.
fn name(home: Id, symbol: &str, target: Id) -> Vec<NewElement> {
    let es = [
        KeyEntry { ty: q::SYMBOL, object: Term::Val(Value::Str(symbol.into())), subs: vec![] },
        KeyEntry { ty: q::TARGET, object: Term::Ref(target), subs: vec![] },
    ];
    let n = content_id(blake3, home, Q_NAME, &es);
    let mut out = vec![atom(n, home, Q_NAME)];
    for e in es {
        out.push(NewElement {
            id: key_link_id(blake3, n, &e),
            home,
            ty: e.ty,
            link: Some((n, e.object.clone())),
            valid: None,
        });
    }
    out
}

impl Fixture {
    fn new() -> Fixture {
        let store = MemStore::open(Arc::new(SystemClock), blake3);
        let mut ids = UlidGen::new();
        let mut next = || metastrudel_core::store::IdGen::next_id(&mut ids);
        let (lib, owns, owner, person, team42) = (next(), next(), next(), next(), next());
        let alice = [next(), next()];
        let mut puts = vec![
            atom(lib, p::ROOT, Q_LIBRARY),
            atom(owns, p::ROOT, p::TYPE),
            atom(owner, p::ROOT, p::LINK_TYPE),
            atom(person, p::ROOT, p::TYPE),
            atom(team42, p::ROOT, p::NODE),
            atom(alice[0], p::ROOT, p::NODE),
            atom(alice[1], p::ROOT, p::NODE),
        ];
        for (s, t) in [("owns", owns), ("owner", owner), ("person", person), ("team42", team42),
                       ("alice", alice[0]), ("alice", alice[1])] {
            puts.extend(name(lib, s, t));
        }
        let owns_name = name(lib, "owns", owns)[0].id;
        let f = Fixture { store, ids, lib, owns, owns_name, alice };
        f.commit(puts, vec![]).expect("the fixture commits");
        f
    }

    fn commit(&self, puts: Vec<NewElement>, retracts: Vec<Id>) -> Result<CommitResult, CommitError> {
        let mut tx = self.store.write().unwrap();
        for n in puts {
            tx.put(n);
        }
        for r in retracts {
            tx.retract(r);
        }
        commit(tx, &NoopChecker)
    }

    fn names(&self) -> Vec<NameEntry> {
        names(&self.store.view(AsOf::Now).unwrap(), self.lib).unwrap()
    }

    /// Parse, encode and commit `text` in the library with its hints; the root.
    fn store_text(&mut self, text: &str) -> Id {
        let c = codec();
        let (q, ls, hs) = c.parse(text, &self.names(), self.lib).unwrap();
        let els = c.encode(self.lib, &q, &ls).unwrap();
        let root = root_of(&els).unwrap();
        let hints = {
            let view = self.store.view(AsOf::Now).unwrap();
            // The clauses are not committed yet: no hint exists for them.
            store_hints(&view, self.lib, &clause_ids(root, &els), &hs, &mut self.ids).unwrap()
        };
        self.commit(els, vec![]).unwrap();
        let hint_els = {
            let view = self.store.view(AsOf::Now).unwrap();
            let cs: Vec<Id> = hints.iter().map(|h| h.link.as_ref().unwrap().0).collect();
            let strs: Vec<String> = hints
                .iter()
                .map(|h| match &h.link.as_ref().unwrap().1 {
                    Term::Val(Value::Str(s)) => s.to_string(),
                    _ => unreachable!(),
                })
                .collect();
            // Recomputed against the committed program: still the same hints.
            store_hints(&view, self.lib, &cs, &strs, &mut self.ids).unwrap()
        };
        assert_eq!(hint_els.len(), hints.len());
        self.commit(hint_els, vec![]).unwrap();
        root
    }

    /// Load, decode and print the program at `root`, with its stored hints.
    fn print_stored(&self, root: Id) -> String {
        let view = self.store.view(AsOf::Now).unwrap();
        let g = load(&view, root).unwrap().unwrap();
        let c = codec();
        let (q, ls) = c.decode(&g).unwrap();
        let hints: Vec<Option<String>> = q
            .clauses
            .iter()
            .map(|cl| {
                let cid = clause_id_of(&g, root, cl, &q);
                g.elements.iter().find_map(|e| match &e.link {
                    Some((s, Term::Val(Value::Str(h)))) if e.ty == q::HINTS && Some(*s) == cid => {
                        Some(h.to_string())
                    }
                    _ => None,
                })
            })
            .collect();
        c.print(&q, &self.names(), self.lib, &ls, &hints).unwrap()
    }
}

/// The id of the clause at the position of `cl` in `q`, from the root's
/// `q:clause` Links and their `q:pos`.
fn clause_id_of(g: &QueryGraph, root: Id, cl: &Clause, q: &Program) -> Option<Id> {
    // `q:pos` counts from 1.
    let i = q.clauses.iter().position(|c| c == cl)? as i64 + 1;
    g.elements.iter().find_map(|l| match &l.link {
        Some((s, Term::Ref(c))) if l.ty == q::CLAUSE && *s == root => {
            let pos = g.elements.iter().find_map(|p| match &p.link {
                Some((s2, Term::Val(Value::Int(n)))) if p.ty == q::POS && *s2 == l.id => Some(*n),
                _ => None,
            })?;
            (pos == i).then_some(*c)
        }
        _ => None,
    })
}

fn codec() -> LeanCodec {
    LeanCodec::new().expect("the Lean pool starts")
}

// @tg: verifies:: [[openspec:query-codec#Name table#Ambiguous name]] {level: integration}
#[test]
fn names_reads_the_library_table() {
    let f = Fixture::new();
    let t = f.names();
    let symbols: Vec<&str> = t.iter().map(|n| n.symbol.as_str()).collect();
    assert_eq!(symbols, ["alice", "alice", "owner", "owns", "person", "team42"]);
    let owns = t.iter().find(|n| n.symbol == "owns").unwrap();
    assert_eq!((owns.target, owns.declared_type), (f.owns, p::TYPE));
    assert!(t.iter().filter(|n| n.symbol == "alice").map(|n| n.target).eq(f.alice));
    // A query that mentions alice is ambiguous.
    match codec().parse("p X :- owner X alice.", &t, f.lib) {
        Err(CodecFailure::Codec(e)) => assert_eq!(e.code, CodecErrorCode::AmbiguousName),
        other => panic!("{other:?}"),
    }
}

// @tg: verifies:: [[openspec:query-codec#Variable name hints#Parse returns one hint per clause]] {level: integration}
#[test]
fn parse_returns_program_locals_and_hints() {
    let f = Fixture::new();
    let (q, ls, hs) = codec().parse("p X :- q X Y. p Z :- r Z.", &f.names(), f.lib).unwrap();
    assert_eq!(q.clauses.len(), 2);
    assert_eq!(hs, ["X Y", "Z"]);
    assert!(ls.contains(&Local::Pred { name: "p".into(), arity: 1 }));
    match codec().parse("price X 1.5.", &f.names(), f.lib) {
        Err(CodecFailure::Codec(e)) => {
            assert_eq!(e.code, CodecErrorCode::FloatNumber);
            assert!(matches!(e.at, ErrorAt::Pos { .. }));
        }
        other => panic!("{other:?}"),
    }
}

// @tg: verifies:: [[openspec:query-codec#Stored-query homes#Second store of the same program]] {level: integration}
#[test]
fn encode_homes_every_element_and_a_second_store_is_a_noop() {
    let f = Fixture::new();
    let c = codec();
    let (q, ls, _) = c.parse("owners X :- owns E, owner E X.", &f.names(), f.lib).unwrap();
    let els = c.encode(f.lib, &q, &ls).unwrap();
    assert!(els.iter().all(|n| n.home == f.lib));
    f.commit(els.clone(), vec![]).unwrap();
    // An α-equivalent program encodes to the same Elements: every assert is a no-op.
    let (q2, ls2, _) = c.parse("owners Y :- owns F, owner F Y.", &f.names(), f.lib).unwrap();
    let els2 = c.encode(f.lib, &q2, &ls2).unwrap();
    assert_eq!(els2, els);
    let r = f.commit(els2, vec![]).unwrap();
    assert!(r.asserted.is_empty());
    assert_eq!(r.noops.len(), els.len());
}

// @tg: verifies:: [[openspec:query-codec#Decoded query interface#Engine reads the decoded form]] {level: integration}
#[test]
fn load_and_decode_give_the_program_back() {
    let mut f = Fixture::new();
    let c = codec();
    let text = "owners X :- owns E, owner E X.";
    let (q, ls, _) = c.parse(text, &f.names(), f.lib).unwrap();
    let root = f.store_text(text);
    let view = f.store.view(AsOf::Now).unwrap();
    let g = load(&view, root).unwrap().unwrap();
    assert_eq!((g.home, g.root), (f.lib, root));
    assert!(g.elements.iter().all(|e| e.home == f.lib));
    assert_eq!(c.decode(&g).unwrap(), (q, ls));
    assert!(load(&view, Id(123_456_789)).unwrap().is_none());
    // A root that is not a program is a codec error.
    let g2 = QueryGraph { home: f.lib, root: f.owns, elements: g.elements.clone() };
    assert!(matches!(c.decode(&g2), Err(CodecFailure::Codec(_))));
}

// @tg: verifies:: [[openspec:query-codec#Variable name hints#Hints restore names]] {level: integration}
// @tg: verifies:: [[openspec:query-codec#Variable name hints#Shared clause keeps the first hint]] {level: integration}
#[test]
fn print_and_store_hints() {
    let mut f = Fixture::new();
    let r1 = f.store_text("owners X :- owns E, owner E X.");
    assert_eq!(f.print_stored(r1), "owners X :- of q.here E owns, owner E X.\n");
    let ra = f.store_text("p A :- q A.");
    // The same clause again, with another name: no second hint.
    let c = codec();
    let (q, ls, hs) = c.parse("p B :- q B.", &f.names(), f.lib).unwrap();
    let els = c.encode(f.lib, &q, &ls).unwrap();
    let view = f.store.view(AsOf::Now).unwrap();
    let root = root_of(&els).unwrap();
    assert_eq!(root, ra);
    assert!(store_hints(&view, f.lib, &clause_ids(root, &els), &hs, &mut f.ids).unwrap().is_empty());
    assert_eq!(f.print_stored(ra), "p A :- q A.\n");
    // Without hints, printing falls back to X0, X1, …
    let (q, ls) = c.decode(&load(&view, ra).unwrap().unwrap()).unwrap();
    assert_eq!(c.print(&q, &f.names(), f.lib, &ls, &[None]).unwrap(), "p X0 :- q X0.\n");
}

// @tg: verifies:: [[openspec:query-codec#Clauses of a predicate#Clauses of two programs]] {level: integration}
// @tg: verifies:: [[openspec:query-codec#Clauses of a predicate#Hypothetical clause is not a rule]] {level: integration}
#[test]
fn clauses_of_reads_every_program_of_the_home() {
    let mut f = Fixture::new();
    f.store_text("reach X Y :- edge X Y.");
    f.store_text("reach X Z :- edge X Y, reach Y Z.");
    f.store_text("h X :- (hq X :- hr X) => hs X.");
    let c = codec();
    let view = f.store.view(AsOf::Now).unwrap();
    let home = load_home(&view, f.lib).unwrap();
    assert!(home.iter().all(|e| e.home == f.lib));
    let (q, _, _) = c.parse("reach X Y :- edge X Y.", &f.names(), f.lib).unwrap();
    let reach = q.clauses[0].pred;
    let cs = c.clauses_of(f.lib, reach, &home).unwrap();
    assert_eq!(cs.len(), 2);
    assert!(cs.contains(&q.clauses[0]));
    let (qh, _, _) = c.parse("hq X :- hr X.", &f.names(), f.lib).unwrap();
    assert_eq!(c.clauses_of(f.lib, qh.clauses[0].pred, &home).unwrap(), vec![]);
}

// The heads of the stored clauses of a home, through the ABI: every `q:Clause`
// with the predicate its head Calls, in id order (one Rust test per entry point).
#[test]
fn clause_heads_reads_every_clause_of_the_home() {
    let mut f = Fixture::new();
    f.store_text("reach X Y :- edge X Y.");
    f.store_text("reach X Z :- edge X Y, reach Y Z. h X :- (hq X :- hr X) => hs X.");
    let c = codec();
    let view = f.store.view(AsOf::Now).unwrap();
    let home = load_home(&view, f.lib).unwrap();
    let (q, _, _) = c.parse("reach X Y :- edge X Y. h X :- hs X.", &f.names(), f.lib).unwrap();
    let (reach, h) = (q.clauses[0].pred, q.clauses[1].pred);
    let heads = c.clause_heads(f.lib, &home).unwrap();
    let mut preds: Vec<Id> = heads.iter().map(|(_, p)| *p).collect();
    preds.sort();
    let mut want = vec![reach, reach, h];
    want.sort();
    assert_eq!(preds, want);
    assert!(heads.windows(2).all(|w| w[0].0 < w[1].0));
    assert!(heads.iter().all(|(x, _)| home.iter().any(|e| e.id == *x && e.ty == metastrudel_core::vocab::Q_CLAUSE)));
}

// @tg: verifies:: [[openspec:query-codec#Retracting a stored query#Retract a program, then its target]] {level: integration}
// @tg: verifies:: [[openspec:query-codec#Retracting a stored query#Shared nodes stay]] {level: integration}
#[test]
fn retract_program_then_its_target() {
    let mut f = Fixture::new();
    let p1 = f.store_text("p X :- q X. r X :- owns X.");
    let p2 = f.store_text("p X :- q X.");
    let c = codec();
    let before = {
        let view = f.store.view(AsOf::Now).unwrap();
        c.decode(&load(&view, p2).unwrap().unwrap()).unwrap()
    };
    let delta = {
        let view = f.store.view(AsOf::Now).unwrap();
        c.retract_program(f.lib, p1, &load_home(&view, f.lib).unwrap()).unwrap()
    };
    assert_eq!(delta.first(), Some(&Op::Retract(p1)));
    let ids: Vec<Id> = delta.iter().map(|o| match o { Op::Retract(i) => *i, Op::Assert(_) => unreachable!() }).collect();
    f.commit(vec![], ids).unwrap();
    let view = f.store.view(AsOf::Now).unwrap();
    assert!(load(&view, p1).unwrap().is_none());
    assert_eq!(c.decode(&load(&view, p2).unwrap().unwrap()).unwrap(), before);
    // No program left in L uses owns, so owns can go, with the q:Name that names it
    // (retracting only owns would cascade to the Name's q:target key Link).
    f.commit(vec![], vec![f.owns, f.owns_name]).unwrap();
}

// @tg: verifies:: [[openspec:query-codec#Codec exported over the C ABI]] {level: integration}
#[test]
fn failures_map_to_the_abi_statuses() {
    let f = Fixture::new();
    let c = codec();
    // A program that is not Encodable: a codec error, not a malformed request.
    let bad = Program { clauses: vec![Clause { pred: f.owns, args: vec![], body: vec![] }] };
    assert!(matches!(c.encode(f.lib, &bad, &[]), Err(CodecFailure::Codec(_))));
    // Locals that are not exactly the program's: malformed (status 2) for print.
    let (q, mut ls, _) = c.parse("p X :- q X.", &f.names(), f.lib).unwrap();
    ls.push(Local::Sym { name: "unused".into() });
    assert_eq!(c.print(&q, &f.names(), f.lib, &ls, &[]), Err(CodecFailure::MalformedRequest));
}


/* ---------- stored queries in a store (task 9.4) ---------- */

impl Fixture {
    /// Parse and encode `text` in the library; the Elements, not committed.
    fn encoded(&self, text: &str) -> Vec<NewElement> {
        let c = codec();
        let (q, ls, _) = c.parse(text, &self.names(), self.lib).unwrap();
        c.encode(self.lib, &q, &ls).unwrap()
    }
}

/// The violations of a rejected commit.
fn violations(r: Result<CommitResult, CommitError>) -> Vec<metastrudel_core::kernel::Violation> {
    match r {
        Err(CommitError::Violations(vs)) => vs,
        Err(e) => panic!("the commit failed: {e}"),
        Ok(_) => panic!("the commit was accepted"),
    }
}

/// The `q:target` key Link of the `q:Const` for `x` among `els`.
fn const_target(els: &[NewElement], x: Id) -> Id {
    els.iter().find(|n| n.ty == q::TARGET && n.link.as_ref().map(|l| &l.1) == Some(&Term::Ref(x))).unwrap().id
}

// @tg: verifies:: [[openspec:query-codec#Encoded programs commit#Commit of a new program]] {level: integration}
#[test]
fn commit_of_a_new_program() {
    let f = Fixture::new();
    let els = f.encoded("owners X :- owns E, owner E X.");
    f.commit(els.clone(), vec![]).unwrap();
    let view = f.store.view(AsOf::Now).unwrap();
    use metastrudel_core::store::ReadView;
    assert!(els.iter().all(|n| view.get(n.id).unwrap().is_some()), "every emitted Element is live");
}

// @tg: verifies:: [[openspec:query-codec#Encoded programs commit#Dangling constant]] {level: integration}
#[test]
fn dangling_constant() {
    let mut f = Fixture::new();
    let bob = metastrudel_core::store::IdGen::next_id(&mut f.ids);
    f.commit(vec![atom(bob, p::ROOT, p::NODE)], vec![]).unwrap();
    f.commit(vec![], vec![bob]).unwrap();
    let els = f.encoded(&format!("p X :- q X (metastrudel.ref \"{:032x}\").", bob.0));
    let vs = violations(f.commit(els.clone(), vec![]));
    let v = vs.iter().find(|v| v.rule == "dangling-ref").expect("a dangling-ref violation");
    assert_eq!(v.elements.first(), Some(&const_target(&els, bob)), "the primary element is the q:target key Link");
}

// @tg: verifies:: [[openspec:query-codec#Stored queries are queryable#Queries that touch a type]] {level: integration}
#[test]
fn queries_that_touch_a_type() {
    use metastrudel_core::store::ReadView;
    use metastrudel_core::types::{ScanPattern, TyFilter};
    use metastrudel_core::vocab::Q_MATCH;
    let f = Fixture::new();
    let progs: Vec<Vec<NewElement>> =
        ["a E :- el E _ owns _ _.", "b E X :- el E _ owns X _.", "c X :- person X."].iter().map(|t| f.encoded(t)).collect();
    for els in &progs {
        f.commit(els.clone(), vec![]).unwrap();
    }
    let view = f.store.view(AsOf::Now).unwrap();
    let targets = view.scan_all(&ScanPattern {
        ty: Some(TyFilter::Exact(q::TARGET)),
        object: Some(Term::Ref(f.owns)),
        ..Default::default()
    })
    .unwrap();
    let mut found: Vec<Id> = targets
        .iter()
        .flat_map(|t| {
            let k = t.link.as_ref().unwrap().0;
            view.scan_all(&ScanPattern { object: Some(Term::Ref(k)), ..Default::default() }).unwrap()
        })
        .map(|slot| slot.link.unwrap().0)
        .collect();
    found.sort();
    found.dedup();
    let matches_of = |els: &[NewElement]| -> Vec<Id> { els.iter().filter(|n| n.ty == Q_MATCH && n.link.is_none()).map(|n| n.id).collect() };
    let mut want: Vec<Id> = matches_of(&progs[0]).into_iter().chain(matches_of(&progs[1])).collect();
    want.sort();
    assert_eq!(want.len(), 2);
    assert_eq!(found, want, "exactly the Matches of the two programs that match on owns");
}

// @tg: verifies:: [[openspec:query-codec#Stored-query validity#Call without a predicate]] {level: integration}
#[test]
fn call_without_a_predicate() {
    use metastrudel_core::vocab::Q_CALL;
    let f = Fixture::new();
    let call = Id(Id::KIND_BIT | 70990);
    let vs = violations(f.commit(vec![atom(call, f.lib, Q_CALL)], vec![]));
    assert!(vs.iter().any(|v| v.rule == "key-hash" && v.elements.contains(&call)), "{vs:?}");
}

// @tg: verifies:: [[openspec:query-codec#Query references pin their targets#A named element is pinned]] {level: integration}
#[test]
fn a_named_element_is_pinned() {
    let f = Fixture::new();
    let els = f.encoded("owners X :- owns E, owner E X.");
    f.commit(els.clone(), vec![]).unwrap();
    let vs = violations(f.commit(vec![], vec![f.owns]));
    let t = const_target(&els, f.owns);
    assert!(vs.iter().any(|v| v.rule == "key-stable" && v.elements.first() == Some(&t)), "{vs:?}");
}

// @tg: verifies:: [[openspec:query-codec#Encoding checks its input#Hand-built program with a Value subject]] {level: integration}
#[test]
fn hand_built_program_with_a_value_subject() {
    let f = Fixture::new();
    let c = codec();
    let (mut q, ls, _) = c.parse("p X :- owner X Y.", &f.names(), f.lib).unwrap();
    match &mut q.clauses[0].body[0] {
        Goal::Match(m) => m.subject = Some(Slot::Val(Value::Int(5))),
        g => panic!("not a Match: {g:?}"),
    }
    match c.encode(f.lib, &q, &ls) {
        Err(CodecFailure::Codec(e)) => assert_eq!(e.code, CodecErrorCode::BadSlot),
        r => panic!("expected status 1 with bad-slot, got {r:?}"),
    }
}
