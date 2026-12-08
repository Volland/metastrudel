//! SPARQL 1.1 Query Results JSON and Cypher row JSON serialisers
//! (`[[openspec:frontends#SPARQL result format]]`, `[[openspec:frontends#Cypher result format]]`).

use crate::types::{ResultRow, ResultShape};
use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use metastrudel_core::types::{Dec, Id, Term as ElTerm, Value};
use serde_json::{json, Map, Value as Json};

const XSD: &str = "http://www.w3.org/2001/XMLSchema#";

/// Format an `Id` as 32 lowercase hex digits.
pub fn format_id_hex(id: Id) -> String {
    format!("{:032x}", id.0)
}

/// Format a normalised [`Dec`] canonically (e.g. `1.5`, `0`, `-0.05`).
pub fn format_dec(d: Dec) -> String {
    let d = Dec::new(d.mantissa, d.scale);
    if d.scale == 0 {
        return d.mantissa.to_string();
    }
    let neg = d.mantissa < 0;
    let abs = d.mantissa.unsigned_abs().to_string();
    let scale = d.scale as usize;
    let body = if abs.len() <= scale {
        format!("0.{}{}", "0".repeat(scale - abs.len()), abs)
    } else {
        let split = abs.len() - scale;
        format!("{}.{}", &abs[..split], &abs[split..])
    };
    if neg { format!("-{body}") } else { body }
}

/// Format a UTC microsecond timestamp as an ISO-8601 `xsd:dateTime` with `Z`.
pub fn format_time_utc(us: i64) -> String {
    let secs = us.div_euclid(1_000_000);
    let frac = us.rem_euclid(1_000_000) as u32;
    let days = secs.div_euclid(86_400);
    let sod = secs.rem_euclid(86_400) as u32;
    let (year, month, day) = civil_from_days(days);
    let hour = sod / 3600;
    let min = (sod % 3600) / 60;
    let sec = sod % 60;
    let y_str = if year < 0 {
        format!("-{:04}", -year)
    } else {
        format!("{year:04}")
    };
    if frac == 0 {
        format!("{y_str}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}Z")
    } else {
        let mut f = format!("{frac:06}");
        while f.ends_with('0') {
            f.pop();
        }
        format!("{y_str}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}.{f}Z")
    }
}

/// Howard Hinnant's civil-from-days algorithm (days since 1970-01-01).
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe as i64 + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    (y, m as u32, d as u32)
}

/// Format a microsecond duration as canonical `xsd:dayTimeDuration` (e.g. `PT0S`, `P1DT2H3M4.5S`).
pub fn format_duration(us: i64) -> String {
    if us == 0 {
        return "PT0S".to_string();
    }
    let neg = us < 0;
    let abs: u128 = (us as i128).unsigned_abs();
    let total_secs = abs / 1_000_000;
    let frac = (abs % 1_000_000) as u32;
    let days = total_secs / 86_400;
    let rem = total_secs % 86_400;
    let hours = rem / 3600;
    let mins = (rem % 3600) / 60;
    let secs = rem % 60;
    let mut s = String::new();
    if neg {
        s.push('-');
    }
    s.push('P');
    if days > 0 {
        s.push_str(&format!("{days}D"));
    }
    if hours > 0 || mins > 0 || secs > 0 || frac > 0 {
        s.push('T');
        if hours > 0 {
            s.push_str(&format!("{hours}H"));
        }
        if mins > 0 {
            s.push_str(&format!("{mins}M"));
        }
        if secs > 0 || frac > 0 {
            if frac == 0 {
                s.push_str(&format!("{secs}S"));
            } else {
                let mut f = format!("{frac:06}");
                while f.ends_with('0') {
                    f.pop();
                }
                s.push_str(&format!("{secs}.{f}S"));
            }
        }
    }
    s
}

/// Serialise one bound Term in SPARQL 1.1 Query Results JSON Format.
pub fn sparql_term_json(term: &ElTerm) -> Json {
    match term {
        ElTerm::Ref(id) => json!({
            "type": "uri",
            "value": format!("urn:metastrudel:id:{}", format_id_hex(*id))
        }),
        ElTerm::Val(v) => match v {
            Value::Str(s) => json!({
                "type": "literal",
                "value": s.as_str()
            }),
            Value::Bool(b) => json!({
                "type": "literal",
                "value": if *b { "true" } else { "false" },
                "datatype": format!("{XSD}boolean")
            }),
            Value::Int(i) => json!({
                "type": "literal",
                "value": i.to_string(),
                "datatype": format!("{XSD}integer")
            }),
            Value::Dec(d) => json!({
                "type": "literal",
                "value": format_dec(*d),
                "datatype": format!("{XSD}decimal")
            }),
            Value::Bytes(bs) => json!({
                "type": "literal",
                "value": BASE64.encode(bs),
                "datatype": format!("{XSD}base64Binary")
            }),
            Value::Time(us) => json!({
                "type": "literal",
                "value": format_time_utc(*us),
                "datatype": format!("{XSD}dateTime")
            }),
            Value::Duration(us) => json!({
                "type": "literal",
                "value": format_duration(*us),
                "datatype": format!("{XSD}dayTimeDuration")
            }),
            Value::Iri(s) => json!({
                "type": "literal",
                "value": s.as_str(),
                "datatype": format!("{XSD}anyURI")
            }),
        },
    }
}

// @tg: implements:: [[openspec:frontends#SPARQL result format]]
/// Serialise SPARQL `SELECT` results in SPARQL 1.1 Query Results JSON Format.
pub fn sparql_select_json(shape: &ResultShape, rows: &[ResultRow]) -> Json {
    let vars: Vec<Json> = shape
        .columns
        .iter()
        .map(|(name, _)| Json::String(name.clone()))
        .collect();
    let bindings: Vec<Json> = rows
        .iter()
        .map(|row| {
            let mut obj = Map::new();
            for ((name, _), cell) in shape.columns.iter().zip(row.iter()) {
                if let Some(term) = cell {
                    obj.insert(name.clone(), sparql_term_json(term));
                }
            }
            Json::Object(obj)
        })
        .collect();
    json!({
        "head": { "vars": vars },
        "results": { "bindings": bindings }
    })
}

// @tg: implements:: [[openspec:frontends#SPARQL result format]]
/// Serialise a SPARQL `ASK` result in SPARQL 1.1 Query Results JSON Format.
pub fn sparql_ask_json(answer: bool) -> Json {
    json!({
        "head": {},
        "boolean": answer
    })
}

/// Serialise one optional Term in Cypher row JSON (test-vector encoding; `null` for unbound).
pub fn cypher_cell_json(cell: &Option<ElTerm>) -> Json {
    match cell {
        None => Json::Null,
        Some(ElTerm::Ref(id)) => json!({ "ref": format_id_hex(*id) }),
        Some(ElTerm::Val(v)) => match v {
            Value::Bool(b) => json!({ "bool": b }),
            Value::Int(i) => json!({ "int": i.to_string() }),
            Value::Dec(d) => json!({ "dec": format_dec(*d) }),
            Value::Str(s) => json!({ "str": s.as_str() }),
            Value::Bytes(bs) => json!({ "bytes": BASE64.encode(bs) }),
            Value::Time(us) => json!({ "time": us.to_string() }),
            Value::Duration(us) => json!({ "duration": us.to_string() }),
            Value::Iri(s) => json!({ "iri": s.as_str() }),
        },
    }
}

// @tg: implements:: [[openspec:frontends#Cypher result format]]
/// Serialise Cypher `RETURN` rows as JSON (`columns` + `rows` in `RETURN` order).
pub fn cypher_results_json(shape: &ResultShape, rows: &[ResultRow]) -> Json {
    let columns: Vec<Json> = shape
        .columns
        .iter()
        .map(|(name, _)| Json::String(name.clone()))
        .collect();
    let json_rows: Vec<Json> = rows
        .iter()
        .map(|row| Json::Array(row.iter().map(cypher_cell_json).collect()))
        .collect();
    json!({
        "columns": columns,
        "rows": json_rows
    })
}
