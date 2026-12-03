//! Marshalling round trip (task 9.1): generated canonical programs and Element
//! lists cross the ABI unchanged, and encode-then-decode through the ABI
//! returns the program.
//! The programs come from [`gen`].

mod gen;

use gen::{locals, locals_of, Locals, B};
use metastrudel_codec::wire::{self, Payload};
use metastrudel_codec::{root_of, Codec, LeanCodec};
use metastrudel_core::query::*;
use metastrudel_core::types::{Element, Id, Interval, Term as ElTerm};
use metastrudel_lean_sys::{self as sys, Lane};
use proptest::prelude::*;
use proptest::test_runner::{Config, TestCaseError, TestRunner};

/// The home of the generated programs.
const HOME: Id = Id(0x111d4);

/// Forty non-local, non-builtin constants.
fn consts() -> Vec<Id> {
    (100_000..100_040).map(Id).collect()
}

/// A list of Elements in the bounds of the storage encoding.
fn elements(ch: &[u32]) -> Vec<Element> {
    let dummy = Locals { preds: vec![], sym: (Local::Sym { name: "f".into() }, Id(0)), consts: consts() };
    let mut b = B { ch, i: 0, next_var: 0, l: &dummy };
    let n = b.pick(5);
    (0..n)
        .map(|_| {
            let id = Id(((b.pick(u32::MAX) as u128) << 96) | b.pick(1 << 20) as u128);
            let link = match b.pick(3) {
                0 => None,
                1 => Some((b.konst(), ElTerm::Ref(b.konst()))),
                _ => Some((b.konst(), ElTerm::Val(b.value()))),
            };
            let start = b.pick(1000) as i64 - 500;
            let end = (b.pick(2) == 1).then(|| start + 1 + b.pick(1000) as i64);
            Element {
                id,
                home: b.konst(),
                ty: b.konst(),
                link,
                valid: Interval { start, end },
                tx: Interval { start: b.pick(100) as i64, end: None },
            }
        })
        .collect()
}

fn runner() -> TestRunner {
    TestRunner::new(Config { cases: 1000, failure_persistence: None, ..Config::default() })
}

fn choices() -> impl Strategy<Value = Vec<u32>> {
    proptest::collection::vec(any::<u32>(), 0..300)
}

// @tg: verifies:: [[openspec:query-codec#Marshalling round trip#Program bytes are unchanged by Lean]] {level: integration}
#[test]
fn program_bytes_are_unchanged_by_lean() {
    let c = LeanCodec::new().expect("the Lean pool starts");
    let pool = sys::pool().unwrap();
    let l = locals(&c, HOME, consts());
    runner()
        .run(&(choices(), choices()), |(pc, ec)| {
            let q = B { ch: &pc, i: 0, next_var: 0, l: &l }.program();
            let ls = locals_of(&l, &q);
            let payloads = vec![
                Payload::Id(HOME),
                Payload::Program(q.clone()),
                Payload::Locals(ls),
                Payload::Elements(elements(&ec)),
            ];
            let req = wire::encode(&payloads);
            let r = req.clone();
            // SAFETY: an entry point of the shim; `r` lives until it returns.
            let (status, body) = pool.run(Lane::Reserved, move || unsafe { sys::call_raw(sys::metastrudel_echo, &r) }).unwrap();
            prop_assert_eq!(status, 0);
            prop_assert_eq!(&body, &req, "Lean changed the bytes");
            prop_assert_eq!(wire::decode(&body).unwrap(), payloads);
            Ok(())
        })
        .unwrap();
}

// @tg: verifies:: [[openspec:query-codec#Marshalling round trip#Encode then decode through the ABI]] {level: integration}
#[test]
fn encode_then_decode_through_the_abi() {
    let c = LeanCodec::new().expect("the Lean pool starts");
    let l = locals(&c, HOME, consts());
    let seen = std::sync::Mutex::new(std::collections::HashSet::new());
    runner()
        .run(&choices(), |ch| {
            let q = B { ch: &ch, i: 0, next_var: 0, l: &l }.program();
            let ls = locals_of(&l, &q);
            let shown = format!("{q:?}");
            for k in ["Hyp(", "Lam(", "Or(", "Within(", "Pi(", "Sigma(", "Not(", "App(", "Dec(", "with_subtypes: true"] {
                if shown.contains(k) {
                    seen.lock().unwrap().insert(k);
                }
            }
            let els = c.encode(HOME, &q, &ls).map_err(|e| TestCaseError::fail(format!("encode {q:?}: {e:?}")))?;
            let root = root_of(&els).unwrap();
            let elements = els
                .into_iter()
                .map(|n| Element {
                    id: n.id,
                    home: n.home,
                    ty: n.ty,
                    link: n.link,
                    valid: n.valid.unwrap_or(Interval::ALWAYS),
                    tx: Interval { start: 1, end: None },
                })
                .collect();
            let g = QueryGraph { home: HOME, root, elements };
            let (q2, ls2) = c.decode(&g).map_err(|e| TestCaseError::fail(format!("decode {q:?}: {e:?}")))?;
            prop_assert_eq!(q2, q);
            prop_assert_eq!(ls2, ls);
            Ok(())
        })
        .unwrap();
    // The generator reaches every goal and term form.
    assert_eq!(seen.lock().unwrap().len(), 10, "forms seen: {:?}", seen.lock().unwrap());
}
