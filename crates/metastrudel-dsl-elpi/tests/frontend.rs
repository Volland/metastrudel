//! `ElpiFrontend` against an in-memory store: compile, commit, load and render,
//! and every unknown name reported in one error.

use metastrudel_codec::{clause_ids, load, names, q, store_hints};
use metastrudel_core::identity::{blake3, content_id, key_link_id, KeyEntry};
use metastrudel_core::prelude as p;
use metastrudel_core::query::{CodecErrorCode, CodecFailure, ErrorAt, NameEntry};
use metastrudel_core::store::{IdGen, NoopChecker, OpenStore, Store, WriteTx};
use metastrudel_core::types::{AsOf, Id, NewElement, Term, Value};
use metastrudel_core::vocab::{Q_LIBRARY, Q_NAME};
use metastrudel_dsl_elpi::{ElpiFrontend, Frontend};
use metastrudel_id::{SystemClock, UlidGen};
use metastrudel_store_mem::{commit, MemStore};
use std::sync::Arc;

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

struct Fixture {
    store: MemStore,
    ids: UlidGen,
    lib: Id,
}

impl Fixture {
    /// A library that names owns (a Type) and owner (a LinkType).
    fn new() -> Fixture {
        let store = MemStore::open(Arc::new(SystemClock), blake3);
        let mut ids = UlidGen::new();
        let (lib, owns, owner) = (ids.next_id(), ids.next_id(), ids.next_id());
        let mut puts = vec![atom(lib, p::ROOT, Q_LIBRARY), atom(owns, p::ROOT, p::TYPE), atom(owner, p::ROOT, p::LINK_TYPE)];
        puts.extend(name(lib, "owns", owns));
        puts.extend(name(lib, "owner", owner));
        let f = Fixture { store, ids, lib };
        f.commit(puts);
        f
    }

    fn commit(&self, puts: Vec<NewElement>) {
        let mut tx = self.store.write().unwrap();
        for n in puts {
            tx.put(n);
        }
        commit(tx, &NoopChecker).expect("the commit succeeds");
    }

    fn names(&self) -> Vec<NameEntry> {
        names(&self.store.view(AsOf::Now).unwrap(), self.lib).unwrap()
    }
}

fn frontend() -> ElpiFrontend {
    ElpiFrontend::new().expect("the Lean pool starts")
}

// @tg: verifies:: [[openspec:query-codec#Variable name hints#Hints restore names]] {level: integration}
#[test]
fn compile_commit_load_render() {
    let mut f = Fixture::new();
    let fe = frontend();
    let (root, els, hints) = fe.compile("owners X :- owns E, owner E X.", &f.names(), f.lib).unwrap();
    assert_eq!(hints, ["X E"]);
    let hint_els = {
        let view = f.store.view(AsOf::Now).unwrap();
        store_hints(&view, f.lib, &clause_ids(root, &els), &hints, &mut f.ids).unwrap()
    };
    f.commit(els);
    f.commit(hint_els);

    let g = load(&f.store.view(AsOf::Now).unwrap(), root).unwrap().unwrap();
    // Typing sugar is not printed back; the variable names come from the hints.
    assert_eq!(fe.render(&g, &f.names()).unwrap(), "owners X :- of q.here E owns, owner E X.\n");
}

// @tg: [[decisions#Unknown names are reported together]]
// @tg: verifies:: [[openspec:query-codec#Name resolution#Unknown constant]] {level: integration}
#[test]
fn every_unknown_name_is_reported_together() {
    let f = Fixture::new();
    let fe = frontend();
    match fe.compile("p X :- owner X alice, owner X bob, q X alice.", &f.names(), f.lib) {
        Err(CodecFailure::Codec(e)) => {
            assert_eq!(e.code, CodecErrorCode::UnknownName);
            assert_eq!(e.detail, "alice, bob");
            assert!(matches!(e.at, ErrorAt::Pos { .. }), "the position of the first: {:?}", e.at);
        }
        r => panic!("expected unknown-name, got {r:?}"),
    }
    // One unknown name is reported as the codec reports it.
    match fe.parse("status X active.", &f.names(), f.lib) {
        Err(CodecFailure::Codec(e)) => assert_eq!((e.code, e.detail.as_str()), (CodecErrorCode::UnknownName, "active")),
        r => panic!("expected unknown-name, got {r:?}"),
    }
    // Other errors pass through unchanged.
    match fe.parse("owns X :- owner X Y.", &f.names(), f.lib) {
        Err(CodecFailure::Codec(e)) => assert_eq!(e.code, CodecErrorCode::HeadNotPredicate),
        r => panic!("expected head-not-predicate, got {r:?}"),
    }
}
