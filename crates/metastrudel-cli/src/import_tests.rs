use super::*;
use metastrudel_core::store::OpenStore;
use metastrudel_id::SystemClock;
use metastrudel_store_mem::MemStore;
use metastrudel_types::FastChecker;
use proptest::prelude::*;

fn fault(text: &str) -> (usize, String) {
    let f = parse(text).unwrap_err();
    (f.line, f.message)
}

fn store() -> MemStore {
    MemStore::open(Arc::new(SystemClock), blake3)
}

fn load(s: &MemStore, text: &str, home: Option<Id>) -> Result<(Id, usize, usize), String> {
    let r = import_into(s, text, home).map_err(|e| e.message)?;
    let id = u128::from_str_radix(&r["library"].as_str().unwrap()[2..], 16).unwrap();
    Ok((Id(id), r["asserted"].as_u64().unwrap() as usize, r["unchanged"].as_u64().unwrap() as usize))
}

const PEOPLE: &str = r#"
{"kind": "link", "type": "knows", "from": "alice", "to": "bob"}
{"kind": "type", "name": "Agent"}
{"kind": "type", "name": "Person", "sub_of": "Agent"}
{"kind": "link_type", "name": "knows"}
{"kind": "attribute", "name": "age"}

{"kind": "context", "name": "team42"}
{"kind": "atom", "name": "alice", "type": "Person", "in": "team42", "attributes": {"age": [30, 31, 30]}}
{"kind": "atom", "name": "bob", "type": "Person"}
{"kind": "link", "type": "age", "from": "bob", "value": {"dec": "1.50"}}
"#;

#[test]
fn every_kind_is_read_with_its_line() {
    let d = parse(PEOPLE).unwrap();
    assert_eq!(d.iter().map(|x| x.0).collect::<Vec<_>>(), [2, 3, 4, 5, 6, 8, 9, 10, 11]);
    assert_eq!(
        d[6].1,
        Decl::Atom {
            name: "alice".into(),
            ty: "Person".into(),
            home: Some("team42".into()),
            attributes: vec![("age".into(), vec![Value::Int(30), Value::Int(31), Value::Int(30)])],
        }
    );
    assert_eq!(d[8].1, Decl::Link { ty: "age".into(), from: "bob".into(), object: Object::Value(Value::dec(15, 1)), home: None });
}

// @tg: verifies:: [[openspec:command-line#Import file format#An unknown field is an error]] {level: unit}
#[test]
fn a_malformed_line_is_named() {
    let ok = "{\"kind\": \"type\", \"name\": \"T\"}\n\n";
    let bad = |l: &str| fault(&format!("{ok}{l}"));
    for (l, says) in [
        (r#"{"kind": "type", "name": "T", "size": 3}"#, "no field `size`"),
        (r#"{"kind": "type", "name": "T", "in": "c"}"#, "no field `in`"),
        (r#"{"kind": "type", "name": "T", "name": "U"}"#, "`name` is given twice"),
        (r#"{"kind": "atom", "name": "a", "type": "T", "attributes": {"x": 1, "x": 2}}"#, "`x` is given twice"),
        (r#"{"kind": "atom", "name": "a"}"#, "needs the field `type`"),
        (r#"{"kind": "atom", "name": "", "type": "T"}"#, "`name` takes a name"),
        (r#"{"kind": "node", "name": "a"}"#, "unknown kind `node`"),
        (r#"{"name": "a"}"#, "`kind` is missing"),
        (r#"{"kind": "link", "type": "k", "from": "a"}"#, "one of the fields `to` and `value`"),
        (r#"{"kind": "link", "type": "k", "from": "a", "to": "b", "value": 1}"#, "one of the fields `to` and `value`"),
        (r#"[1]"#, "not a JSON object"),
        (r#"{"kind": "#, "column"),
    ] {
        let (line, m) = bad(l);
        assert_eq!(line, 3, "{l}");
        assert!(m.contains(says), "{l}: {m}");
    }
}

// @tg: verifies:: [[openspec:command-line#Import values are exact#A bare fraction is rejected]] {level: unit}
#[test]
fn inexact_values_are_rejected() {
    let value_of = |v: &str| parse(&format!(r#"{{"kind": "link", "type": "k", "from": "a", "value": {v}}}"#)).map_err(|f| f.message);
    assert!(value_of("1.5").unwrap_err().contains(r#"write {"dec": "1.5"}"#));
    for v in [
        "1e3", "1.0", "9223372036854775808", "-9223372036854775809", "null", "[1]", "{}", r#"{"dec": 1}"#, r#"{"dec": "1e3"}"#,
        r#"{"dec": ".5"}"#, r#"{"dec": "+1"}"#, r#"{"dec": "0.00000000000000000000000000001"}"#, r#"{"bytes": "abc"}"#,
        r#"{"bytes": "zz"}"#, r#"{"iri": ""}"#, r#"{"time": "now"}"#, r#"{"time": 1, "dec": "1"}"#, r#"{"date": "x"}"#,
    ] {
        assert!(value_of(v).is_err(), "{v}");
    }
    for v in ["9223372036854775807", "-9223372036854775808", r#"{"dec": "-0.50"}"#, r#"{"bytes": ""}"#] {
        assert!(value_of(v).is_ok(), "{v}");
    }
}

fn write_value(v: &Value) -> serde_json::Value {
    use serde_json::json;
    match v {
        Value::Bool(b) => json!(b),
        Value::Int(i) => json!(i),
        Value::Str(s) => json!(s.as_str()),
        Value::Dec(d) => json!({"dec": d.to_decimal().unwrap().to_string()}),
        Value::Time(t) => json!({ "time": t }),
        Value::Duration(t) => json!({ "duration": t }),
        Value::Iri(s) => json!({"iri": s.as_str()}),
        Value::Bytes(b) => json!({"bytes": b.iter().map(|x| format!("{x:02x}")).collect::<String>()}),
    }
}

fn any_value() -> impl Strategy<Value = Value> {
    let max = (1i128 << 96) - 1;
    prop_oneof![
        any::<bool>().prop_map(Value::Bool),
        any::<i64>().prop_map(Value::Int),
        any::<String>().prop_map(|s| Value::str(&s)),
        (-max..=max, 0u8..=28).prop_map(|(m, s)| Value::dec(m, s)),
        any::<i64>().prop_map(Value::Time),
        any::<i64>().prop_map(Value::Duration),
        "[^\\x00]{1,20}".prop_map(|s| Value::Iri(s.as_str().into())),
        any::<Vec<u8>>().prop_map(Value::Bytes),
    ]
}

// @tg: verifies:: [[openspec:command-line#Import names#Later lines are found]] {level: unit}
#[test]
fn lines_come_in_any_order() {
    let s = store();
    // 9 declarations less one link; 2 more elements for each name's links; sub_of; ages 30, 31 and
    // 1.5; the library
    let (_, asserted, unchanged) = load(&s, PEOPLE, None).unwrap();
    assert_eq!((asserted, unchanged), (7 * 4 + 1 + 3 + 1 + 1, 0));
}

// @tg: verifies:: [[openspec:command-line#Import names#A second file builds on the first]] {level: unit}
#[test]
fn a_second_file_builds_on_the_first() {
    let s = store();
    let (lib, ..) = load(&s, PEOPLE, None).unwrap();
    let more = r#"{"kind": "atom", "name": "carol", "type": "Person"}
{"kind": "link", "type": "knows", "from": "carol", "to": "alice"}"#;
    assert_eq!(load(&s, more, Some(lib)).unwrap(), (lib, 5, 0));
    let view = s.view(AsOf::Now).unwrap();
    let names = names(&view, lib).unwrap();
    assert_eq!(names.iter().filter(|n| n.symbol == "Person" || n.symbol == "alice").count(), 2);
}

// @tg: verifies:: [[openspec:command-line#Import name errors#An unknown name is an error]] {level: unit}
#[test]
fn names_that_do_not_fit_are_errors() {
    let s = store();
    let (lib, ..) = load(&s, PEOPLE, None).unwrap();
    let before = s.last_commit();
    for (l, says) in [
        (r#"{"kind": "link", "type": "knows", "from": "alice", "to": "dave"}"#, "`dave` is neither"),
        (r#"{"kind": "atom", "name": "x", "type": "alice"}"#, "`type` needs a type, and `alice` is an atom"),
        (r#"{"kind": "atom", "name": "x", "type": "knows"}"#, "`knows` is a link type"),
        (r#"{"kind": "atom", "name": "x", "type": "Person", "attributes": {"knows": 1}}"#, "needs an attribute"),
        (r#"{"kind": "atom", "name": "x", "type": "Person", "in": "Person"}"#, "`in` needs a context"),
        (r#"{"kind": "link", "type": "age", "from": "alice", "to": "bob"}"#, "needs a link type, and `age` is an attribute"),
        (r#"{"kind": "type", "name": "X", "sub_of": "knows"}"#, "`sub_of` needs a type"),
    ] {
        let e = load(&s, &format!("\n{l}"), Some(lib)).unwrap_err();
        assert!(e.starts_with("line 2: ") && e.contains(says), "{l}: {e}");
    }
    let twice = "{\"kind\": \"type\", \"name\": \"X\"}\n{\"kind\": \"context\", \"name\": \"X\"}";
    assert!(load(&s, twice, Some(lib)).unwrap_err().contains("already declared on line 1"));
    assert_eq!(s.last_commit(), before);
}

#[test]
fn an_ambiguous_library_name_is_an_error() {
    let s = store();
    let (lib, ..) = load(&s, PEOPLE, None).unwrap();
    let view = s.view(AsOf::Now).unwrap();
    let bob = names(&view, lib).unwrap().into_iter().find(|n| n.symbol == "bob").unwrap().target;
    drop(view);
    let mut tx = s.write().unwrap();
    for e in name_elements(lib, "alice", bob) {
        tx.put(e);
    }
    metastrudel_core::kernel::commit(tx, &FastChecker::new()).unwrap();
    let e = load(&s, r#"{"kind": "link", "type": "knows", "from": "alice", "to": "bob"}"#, Some(lib)).unwrap_err();
    assert!(e.contains("ambiguous"), "{e}");
}

// @tg: verifies:: [[openspec:command-line#Import is one checked commit#An import cannot write Verdicts]] {level: unit}
#[test]
fn an_import_cannot_write_to_the_ledger() {
    let s = store();
    let (lib, ..) = load(&s, PEOPLE, None).unwrap();
    let mut tx = s.write().unwrap();
    for e in name_elements(lib, "ledger", metastrudel_core::vocab::CHK_LEDGER) {
        tx.put(e);
    }
    metastrudel_core::kernel::commit(tx, &FastChecker::new()).unwrap();
    let before = s.last_commit();
    let r = load(&s, r#"{"kind": "atom", "name": "mallory", "type": "Person", "in": "ledger"}"#, Some(lib));
    assert!(r.as_ref().is_err_and(|e| e.contains("ledger-write")), "{r:?}");
    assert_eq!(s.last_commit(), before);
}

// @tg: verifies:: [[openspec:command-line#Repeating an import changes nothing#A changed declaration is refused]] {level: unit}
#[test]
fn a_changed_declaration_is_refused() {
    let s = store();
    let (lib, ..) = load(&s, PEOPLE, None).unwrap();
    let before = s.last_commit();
    for l in [
        "{\"kind\": \"type\", \"name\": \"Robot\"}\n{\"kind\": \"atom\", \"name\": \"bob\", \"type\": \"Robot\"}",
        r#"{"kind": "atom", "name": "bob", "type": "Person", "in": "team42"}"#,
        r#"{"kind": "context", "name": "bob"}"#,
    ] {
        assert!(load(&s, l, Some(lib)).unwrap_err().contains("already has a `bob`"), "{l}");
    }
    assert_eq!(s.last_commit(), before);
}

/// Files over a fixed schema: atoms with ages and links between them.
fn any_file() -> impl Strategy<Value = String> {
    let atoms = proptest::collection::vec((proptest::collection::vec(any_value(), 0..3), any::<bool>()), 1..6);
    let links = proptest::collection::vec((0usize..6, 0usize..6, any::<bool>()), 0..12);
    (atoms, links).prop_map(|(atoms, links)| {
        let mut out = vec![
            r#"{"kind": "type", "name": "T"}"#.to_string(),
            r#"{"kind": "link_type", "name": "k"}"#.into(),
            r#"{"kind": "attribute", "name": "v"}"#.into(),
            r#"{"kind": "context", "name": "c"}"#.into(),
        ];
        let n = atoms.len();
        for (i, (vs, inside)) in atoms.into_iter().enumerate() {
            let vs: Vec<_> = vs.iter().map(write_value).collect();
            let mut a = serde_json::json!({"kind": "atom", "name": format!("a{i}"), "type": "T", "attributes": {"v": vs}});
            if inside {
                a["in"] = "c".into();
            }
            out.push(a.to_string());
        }
        for (a, b, inside) in links {
            let mut l = serde_json::json!({"kind": "link", "type": "k", "from": format!("a{}", a % n), "to": format!("a{}", b % n)});
            if inside {
                l["in"] = "c".into();
            }
            out.push(l.to_string());
        }
        out.join("\n")
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    // @tg: verifies:: [[openspec:command-line#Import value forms#Values round trip]] {level: unit}
    #[test]
    fn values_round_trip(v in any_value()) {
        let j: Json = serde_json::from_str(&write_value(&v).to_string()).unwrap();
        prop_assert_eq!(value(j), Ok(v));
    }

    // @tg: verifies:: [[openspec:command-line#Repeating an import changes nothing#The same file twice]] {level: unit}
    #[test]
    fn importing_twice_asserts_nothing(file in any_file()) {
        let s = store();
        let (lib, first, _) = load(&s, &file, None).unwrap();
        prop_assert!(first > 0);
        let before = s.last_commit();
        let (_, second, _) = load(&s, &file, Some(lib)).unwrap();
        prop_assert_eq!(second, 0);
        prop_assert_eq!(s.last_commit(), before);
    }
}
