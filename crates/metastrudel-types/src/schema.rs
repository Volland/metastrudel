//! Closed-context schema introspection and JSON Schema export for agentic
//! write tooling.
//!
//! Reads a closed Context's effective Signatures, Parameter bindings, Link type
//! rules (`domain`, `range`, `card`), member cardinalities, and refined value
//! types directly from a [`Ps`] (or [`ReadView`]), and compiles them into:
//!
//! - [`ContextSchema`]: a structured, resolved view of everything an agent may
//!   assert inside one Context.
//! - [`ContextSchema::to_json_schema`]: a JSON Schema Draft 2020-12 document
//!   suitable for tool definitions and constrained decoding.
//! - [`ContextSchema::to_prompt_summary`]: a compact schema card for LLM prompts.

use crate::rules::{card_of, domain_of, range_of};
use crate::sig::{
    allowed, binding_of, closure, conformances, decode_sig, dedup_ids, is_link_type, is_param,
    table, Ps,
};
use crate::typed::{base_of, preds, reach_refines, Pred};
use metastrudel_core::kernel::{parse_card, Present};
use metastrudel_core::prelude as p;
use metastrudel_core::vocab::{Q_NAME, VOCAB_NAMES};
use metastrudel_core::{Dec, Element, Id, ReadView, ScanPattern, StoreError, Term, Value};
use std::collections::{BTreeMap, HashMap, HashSet};

/// `q:target` link type id (`Vocab.lean`): `Name -> target`.
const Q_TARGET: Id = Id(32814);
/// `q:symbol` link type id (`Vocab.lean`): `Name -> Str`.
const Q_SYMBOL: Id = Id(32822);

/* ---------- NameMap ---------- */

/// Maps Element ids to human- and agent-readable names, seeded from the Meta
/// prelude, the shipped `q:` vocabulary, live `q:Name` atoms, and any
/// caller-supplied symbol table.
#[derive(Clone, Debug, Default)]
pub struct NameMap {
    by_id: HashMap<Id, String>,
}

impl NameMap {
    /// Empty map (no builtins).
    pub fn empty() -> NameMap {
        NameMap {
            by_id: HashMap::new(),
        }
    }

    /// Seeded with the Meta prelude names and shipped `q:` vocabulary names.
    pub fn with_builtins() -> NameMap {
        let mut m = NameMap::empty();
        for &(id, name) in p::PRELUDE_NAMES {
            m.by_id.insert(Id(id), name.to_string());
        }
        for &(id, name) in VOCAB_NAMES {
            m.by_id.insert(Id(id), name.to_string());
        }
        m
    }

    /// Builtins plus every live `q:Name` atom in `present`.
    pub fn from_present(present: &Present) -> NameMap {
        let mut m = NameMap::with_builtins();
        m.load_q_names(&present.elems);
        m
    }

    /// Builtins plus every live `q:Name` atom visible in `view`.
    pub fn from_view(view: &dyn ReadView) -> Result<NameMap, StoreError> {
        let elems = view.scan_all(&ScanPattern::default())?;
        let mut m = NameMap::with_builtins();
        m.load_q_names(&elems);
        Ok(m)
    }

    /// Load live `q:Name` atoms (`q:symbol` + `q:target`) from an element slice.
    pub fn load_q_names(&mut self, elems: &[Element]) {
        let mut symbols: HashMap<Id, String> = HashMap::new();
        let mut targets: HashMap<Id, Id> = HashMap::new();
        let mut names: Vec<Id> = Vec::new();
        for e in elems {
            if e.ty == Q_NAME && e.is_atom() {
                names.push(e.id);
            } else if e.ty == Q_SYMBOL {
                if let Some((subj, Term::Val(Value::Str(sym)))) = &e.link {
                    symbols.insert(*subj, sym.to_string());
                }
            } else if e.ty == Q_TARGET {
                if let Some((subj, Term::Ref(target))) = &e.link {
                    targets.insert(*subj, *target);
                }
            }
        }
        names.sort();
        for n in names {
            if let (Some(sym), Some(target)) = (symbols.get(&n), targets.get(&n)) {
                self.by_id.entry(*target).or_insert_with(|| sym.clone());
            }
        }
    }

    /// Record or override the display name of `id`.
    pub fn insert(&mut self, id: Id, name: impl Into<String>) {
        self.by_id.insert(id, name.into());
    }

    /// Extend from an iterator of `(Id, name)` pairs.
    pub fn extend_names<S: Into<String>>(&mut self, pairs: impl IntoIterator<Item = (Id, S)>) {
        for (id, name) in pairs {
            self.by_id.insert(id, name.into());
        }
    }

    /// The known display name of `id`, if any.
    pub fn get(&self, id: Id) -> Option<&str> {
        self.by_id.get(&id).map(String::as_str)
    }

    /// Display name if known, otherwise `#<hex>`.
    pub fn label(&self, id: Id) -> String {
        match self.by_id.get(&id) {
            Some(n) => n.clone(),
            None => format!("#{:x}", id.0),
        }
    }

    /// Full 32-hex-digit canonical id string.
    pub fn hex(id: Id) -> String {
        format!("{:032x}", id.0)
    }
}

/* ---------- Value and card formatting ---------- */

/// Exact decimal string for a Metastrudel [`Dec`].
pub fn format_dec(d: Dec) -> String {
    let neg = d.mantissa < 0;
    let abs = d.mantissa.unsigned_abs();
    let s = d.scale as usize;
    let digits = abs.to_string();
    let body = if s == 0 {
        digits
    } else if digits.len() <= s {
        let zeros = "0".repeat(s - digits.len());
        format!("0.{zeros}{digits}")
    } else {
        let split = digits.len() - s;
        format!("{}.{}", &digits[..split], &digits[split..])
    };
    if neg {
        format!("-{body}")
    } else {
        body
    }
}

/// Human-readable representation of a [`Value`].
pub fn format_value(v: &Value) -> String {
    match v {
        Value::Bool(b) => b.to_string(),
        Value::Int(i) => i.to_string(),
        Value::Dec(d) => format_dec(*d),
        Value::Str(s) => format!("\"{}\"", escape_str(s)),
        Value::Bytes(b) => format!("bytes({}B)", b.len()),
        Value::Time(t) => format!("time({t})"),
        Value::Duration(d) => format!("duration({d}us)"),
        Value::Iri(i) => format!("<{i}>"),
    }
}

/// Human-readable representation of a [`Term`].
pub fn format_term(t: &Term, names: &NameMap) -> String {
    match t {
        Term::Ref(id) => names.label(*id),
        Term::Val(v) => format_value(v),
    }
}

/// Format a cardinality bound `(lo, hi)` as `"lo..hi"` or `"lo..*"`.
pub fn format_card(lo: u128, hi: Option<u128>) -> String {
    match hi {
        Some(h) => format!("{lo}..{h}"),
        None => format!("{lo}..*"),
    }
}

fn escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

/* ---------- Tiny deterministic JSON builder (zero extra deps) ---------- */

pub(crate) mod json_fmt {
    use super::{escape_str, format_dec};
    use metastrudel_core::Value;

    #[derive(Clone, Debug)]
    pub(crate) enum Json {
        Null,
        Bool(bool),
        Int(i128),
        RawNum(String),
        Str(String),
        Arr(Vec<Json>),
        Obj(Vec<(String, Json)>),
    }

    impl Json {
        pub(crate) fn str(s: impl Into<String>) -> Json {
            Json::Str(s.into())
        }

        pub(crate) fn of_value(v: &Value) -> Json {
            match v {
                Value::Bool(b) => Json::Bool(*b),
                Value::Int(i) => Json::Int(*i as i128),
                Value::Dec(d) => Json::RawNum(format_dec(*d)),
                Value::Str(s) => Json::Str(s.to_string()),
                Value::Bytes(b) => Json::Str(format!("bytes:{}", b.len())),
                Value::Time(t) => Json::Int(*t as i128),
                Value::Duration(d) => Json::Int(*d as i128),
                Value::Iri(i) => Json::Str(i.to_string()),
            }
        }

        pub(crate) fn encode(&self) -> String {
            let mut out = String::new();
            self.write_to(&mut out, 0);
            out
        }

        fn write_to(&self, out: &mut String, indent: usize) {
            match self {
                Json::Null => out.push_str("null"),
                Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
                Json::Int(i) => out.push_str(&i.to_string()),
                Json::RawNum(s) => out.push_str(s),
                Json::Str(s) => {
                    out.push('"');
                    out.push_str(&escape_str(s));
                    out.push('"');
                }
                Json::Arr(xs) => {
                    if xs.is_empty() {
                        out.push_str("[]");
                        return;
                    }
                    out.push('[');
                    let simple = xs.iter().all(|x| !matches!(x, Json::Arr(_) | Json::Obj(_)));
                    if simple {
                        for (i, x) in xs.iter().enumerate() {
                            if i > 0 {
                                out.push_str(", ");
                            }
                            x.write_to(out, indent);
                        }
                    } else {
                        out.push('\n');
                        for (i, x) in xs.iter().enumerate() {
                            push_indent(out, indent + 2);
                            x.write_to(out, indent + 2);
                            if i + 1 < xs.len() {
                                out.push(',');
                            }
                            out.push('\n');
                        }
                        push_indent(out, indent);
                    }
                    out.push(']');
                }
                Json::Obj(kvs) => {
                    if kvs.is_empty() {
                        out.push_str("{}");
                        return;
                    }
                    out.push_str("{\n");
                    for (i, (k, v)) in kvs.iter().enumerate() {
                        push_indent(out, indent + 2);
                        out.push('"');
                        out.push_str(&escape_str(k));
                        out.push_str("\": ");
                        v.write_to(out, indent + 2);
                        if i + 1 < kvs.len() {
                            out.push(',');
                        }
                        out.push('\n');
                    }
                    push_indent(out, indent);
                    out.push('}');
                }
            }
        }
    }

    fn push_indent(out: &mut String, n: usize) {
        for _ in 0..n {
            out.push(' ');
        }
    }
}

/* ---------- Schema model ---------- */

/// Resolved constraints of a refined value type (combining its `refines` chain).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ValueRefinement {
    pub type_id: Id,
    pub name: String,
    pub base_primitive: Id,
    pub base_primitive_name: String,
    pub min_value: Option<Value>,
    pub max_value: Option<Value>,
    pub one_of: Vec<Value>,
    pub length: Option<(u128, Option<u128>)>,
    pub patterns: Vec<String>,
}

impl ValueRefinement {
    /// Extract a refined value type's full predicate set across its `refines` chain.
    pub fn inspect(s: &Ps, ty: Id, names: &NameMap) -> Option<ValueRefinement> {
        let base = base_of(s, ty)?;
        let mut min_value: Option<Value> = None;
        let mut max_value: Option<Value> = None;
        let mut one_of: Vec<Value> = Vec::new();
        let mut length: Option<(u128, Option<u128>)> = None;
        let mut patterns: Vec<String> = Vec::new();

        for &r in reach_refines(s, ty).iter() {
            let mut local_one_of: Vec<Value> = Vec::new();
            for pr in preds(s, r) {
                match pr {
                    Pred::MinValue(v) => {
                        if min_value.as_ref().is_none_or(|cur| v > *cur) {
                            min_value = Some(v);
                        }
                    }
                    Pred::MaxValue(v) => {
                        if max_value.as_ref().is_none_or(|cur| v < *cur) {
                            max_value = Some(v);
                        }
                    }
                    Pred::OneOf(v) => local_one_of.push(v),
                    Pred::Length(v) => {
                        if let Some((lo, hi)) = parse_card(&v) {
                            length = Some(intersect_card(length, (lo, hi)));
                        }
                    }
                    Pred::Pattern(Value::Str(pat)) => {
                        let p = pat.to_string();
                        if !patterns.contains(&p) {
                            patterns.push(p);
                        }
                    }
                    Pred::Pattern(_) | Pred::External(_, _) => {}
                }
            }
            if !local_one_of.is_empty() {
                if one_of.is_empty() {
                    one_of = local_one_of;
                } else {
                    one_of.retain(|v| local_one_of.contains(v));
                }
            }
        }
        one_of.sort();
        one_of.dedup();
        patterns.sort();

        Some(ValueRefinement {
            type_id: ty,
            name: names.label(ty),
            base_primitive: base,
            base_primitive_name: names.label(base),
            min_value,
            max_value,
            one_of,
            length,
            patterns,
        })
    }

    /// List of human-readable constraint clauses.
    pub fn constraint_list(&self) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(v) = &self.min_value {
            out.push(format!("min_value: {}", format_value(v)));
        }
        if let Some(v) = &self.max_value {
            out.push(format!("max_value: {}", format_value(v)));
        }
        if !self.one_of.is_empty() {
            let vals: Vec<String> = self.one_of.iter().map(format_value).collect();
            out.push(format!("one_of: {}", vals.join(", ")));
        }
        if let Some((lo, hi)) = self.length {
            out.push(format!("length: {}", format_card(lo, hi)));
        }
        for pat in &self.patterns {
            out.push(format!("pattern: /{pat}/"));
        }
        out
    }

    /// Concise description such as `Status (Str; one_of: "open", "doing", "done")`.
    pub fn describe(&self) -> String {
        let cs = self.constraint_list();
        if cs.is_empty() {
            format!("{} ({})", self.name, self.base_primitive_name)
        } else {
            format!(
                "{} ({}; {})",
                self.name,
                self.base_primitive_name,
                cs.join("; ")
            )
        }
    }

    /// JSON Schema object for a value of this refined type.
    pub(crate) fn to_json_val(&self) -> json_fmt::Json {
        use json_fmt::Json;
        let mut kvs = vec![
            ("title".into(), Json::str(&self.name)),
            (
                "type".into(),
                Json::str(json_type_of_prim(self.base_primitive)),
            ),
        ];
        if self.base_primitive == crate::typed::IRI {
            kvs.push(("format".into(), Json::str("iri")));
        }
        if let Some(v) = &self.min_value {
            kvs.push(("minimum".into(), Json::of_value(v)));
        }
        if let Some(v) = &self.max_value {
            kvs.push(("maximum".into(), Json::of_value(v)));
        }
        if !self.one_of.is_empty() {
            kvs.push((
                "enum".into(),
                Json::Arr(self.one_of.iter().map(Json::of_value).collect()),
            ));
        }
        if let Some((lo, hi)) = self.length {
            kvs.push(("minLength".into(), Json::Int(lo as i128)));
            if let Some(h) = hi {
                kvs.push(("maxLength".into(), Json::Int(h as i128)));
            }
        }
        if self.patterns.len() == 1 {
            kvs.push(("pattern".into(), Json::str(&self.patterns[0])));
        } else if self.patterns.len() > 1 {
            kvs.push((
                "allOf".into(),
                Json::Arr(
                    self.patterns
                        .iter()
                        .map(|p| Json::Obj(vec![("pattern".into(), Json::str(p))]))
                        .collect(),
                ),
            ));
        }
        Json::Obj(kvs)
    }
}

fn json_type_of_prim(prim: Id) -> &'static str {
    if prim == crate::typed::BOOL {
        "boolean"
    } else if prim == crate::typed::INT
        || prim == crate::typed::TIME
        || prim == crate::typed::DURATION
    {
        "integer"
    } else if prim == crate::typed::DEC {
        "number"
    } else {
        "string"
    }
}

fn intersect_card(
    cur: Option<(u128, Option<u128>)>,
    next: (u128, Option<u128>),
) -> (u128, Option<u128>) {
    match cur {
        None => next,
        Some((lo1, hi1)) => {
            let lo = lo1.max(next.0);
            let hi = match (hi1, next.1) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            };
            (lo, hi)
        }
    }
}

/// A domain or range type slot resolved inside a specific closed Context.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeSlot {
    /// Original type named in the Signature rule (may be a Parameter).
    pub raw_type: Id,
    pub raw_name: String,
    /// Concrete type in this Context (bound Parameter target, or `raw_type`).
    pub resolved_type: Id,
    pub resolved_name: String,
    pub is_parameter: bool,
    pub is_primitive: bool,
    pub refinement: Option<ValueRefinement>,
}

impl TypeSlot {
    pub fn describe(&self, ctx_name: &str) -> String {
        if let Some(r) = &self.refinement {
            return r.describe();
        }
        if self.is_parameter && self.raw_type != self.resolved_type {
            format!(
                "{} (bound to {} in {})",
                self.raw_name, self.resolved_name, ctx_name
            )
        } else {
            self.resolved_name.clone()
        }
    }

    pub fn is_value_slot(&self) -> bool {
        self.is_primitive || self.refinement.is_some()
    }
}

/// Resolved rules for one Link type inside a closed Context.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LinkSpec {
    pub id: Id,
    pub name: String,
    pub kind: String,
    pub domains: Vec<TypeSlot>,
    pub ranges: Vec<TypeSlot>,
    pub card: Option<(u128, Option<u128>)>,
}

/// Resolved member cardinality rule inside a closed Context.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MemberCardSpec {
    pub ty: TypeSlot,
    pub lo: u128,
    pub hi: Option<u128>,
}

/// The complete effective schema of a closed Context, with all Signature
/// extensions merged and all Parameters resolved through the Context's Bindings.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ContextSchema {
    pub context: Id,
    pub context_name: String,
    pub signatures: Vec<(Id, String)>,
    pub bindings: Vec<(Id, String, Id, String)>,
    pub allowed_types: Vec<(Id, String)>,
    pub refinements: Vec<ValueRefinement>,
    pub links: Vec<LinkSpec>,
    pub member_cards: Vec<MemberCardSpec>,
}

fn make_slot(s: &Ps, raw: Id, resolved: Id, names: &NameMap) -> TypeSlot {
    let is_parameter = is_param(s, raw);
    let is_primitive = crate::typed::is_primitive(resolved);
    let refinement = ValueRefinement::inspect(s, resolved, names);
    TypeSlot {
        raw_type: raw,
        raw_name: names.label(raw),
        resolved_type: resolved,
        resolved_name: names.label(resolved),
        is_parameter,
        is_primitive,
        refinement,
    }
}

fn link_kind_name(s: &Ps, lt: Id) -> String {
    match s.s.type_of(lt) {
        Some(t) if t == p::ROLE => "Role".into(),
        Some(t) if t == p::ATTRIBUTE => "Attribute".into(),
        Some(t) if t == p::PARAMETER => "Parameter".into(),
        _ => "LinkType".into(),
    }
}

/// Inspect the effective schema of a closed Context `ctx` in `s`.
/// Returns `None` if `ctx` is open (has no live `conforms_to` Link).
// @tg: implements:: [[decisions#Schema export and repair diagnostics stay in metastrudel-types]]
pub fn inspect_context_schema(s: &Ps, ctx: Id, names: &NameMap) -> Option<ContextSchema> {
    let confs = conformances(s, ctx);
    if confs.is_empty() {
        return None;
    }

    let mut signatures: Vec<(Id, String)> = Vec::new();
    let mut bindings_vec: Vec<(Id, String, Id, String)> = Vec::new();
    let mut allowed_ids: Vec<Id> = Vec::new();
    let mut raw_domains: BTreeMap<Id, Vec<(Id, Id)>> = BTreeMap::new();
    let mut raw_ranges: BTreeMap<Id, Vec<(Id, Id)>> = BTreeMap::new();
    let mut cards: BTreeMap<Id, (u128, Option<u128>)> = BTreeMap::new();
    let mut member_cards: Vec<MemberCardSpec> = Vec::new();

    for &(c, sig_id) in confs.iter() {
        let cl = closure(s, sig_id);
        for &sid in cl.iter() {
            if !signatures.iter().any(|(id, _)| *id == sid) {
                signatures.push((sid, names.label(sid)));
            }
            let view = decode_sig(s, sid);
            for &param in &view.params {
                if let Some(bound) = binding_of(s, c, param) {
                    let entry = (param, names.label(param), bound, names.label(bound));
                    if !bindings_vec.contains(&entry) {
                        bindings_vec.push(entry);
                    }
                }
            }
            for r in &view.rules {
                match r.body {
                    crate::sig::RuleBody::Domain(raw) => {
                        let res = if is_param(s, raw) {
                            binding_of(s, c, raw).unwrap_or(raw)
                        } else {
                            raw
                        };
                        let entry = raw_domains.entry(r.lt).or_default();
                        if !entry.contains(&(raw, res)) {
                            entry.push((raw, res));
                        }
                    }
                    crate::sig::RuleBody::Range(raw) => {
                        let res = if is_param(s, raw) {
                            binding_of(s, c, raw).unwrap_or(raw)
                        } else {
                            raw
                        };
                        let entry = raw_ranges.entry(r.lt).or_default();
                        if !entry.contains(&(raw, res)) {
                            entry.push((raw, res));
                        }
                    }
                    crate::sig::RuleBody::Card(lo, hi) => {
                        let merged = intersect_card(cards.get(&r.lt).copied(), (lo, hi));
                        cards.insert(r.lt, merged);
                    }
                }
            }
            for mc in &view.member_cards {
                let res = if is_param(s, mc.ty) {
                    binding_of(s, c, mc.ty).unwrap_or(mc.ty)
                } else {
                    mc.ty
                };
                member_cards.push(MemberCardSpec {
                    ty: make_slot(s, mc.ty, res, names),
                    lo: mc.lo,
                    hi: mc.hi,
                });
            }
        }
        allowed_ids.extend(allowed(s, ctx, c));
    }

    // Also include any rules from the resolved table for link types that may only carry cards.
    let tbl = table(s, ctx);
    let mut link_ids: Vec<Id> = raw_domains
        .keys()
        .chain(raw_ranges.keys())
        .chain(cards.keys())
        .copied()
        .collect();
    for r in &tbl.rules {
        link_ids.push(r.lt);
        if domain_of(r).is_some() || range_of(r).is_some() || card_of(r).is_some() {
            link_ids.push(r.lt);
        }
    }
    for &t in &allowed_ids {
        if is_link_type(s, t) && !is_param(s, t) {
            link_ids.push(t);
        }
    }
    link_ids = dedup_ids(link_ids);
    link_ids.sort();

    let allowed_ids = dedup_ids(allowed_ids);
    let allowed_types: Vec<(Id, String)> = allowed_ids
        .iter()
        .map(|&id| (id, names.label(id)))
        .collect();

    let mut refinement_ids: HashSet<Id> = HashSet::new();
    let mut refinements: Vec<ValueRefinement> = Vec::new();
    for &id in &allowed_ids {
        if let Some(vr) = ValueRefinement::inspect(s, id, names) {
            if refinement_ids.insert(id) {
                refinements.push(vr);
            }
        }
    }

    let mut links: Vec<LinkSpec> = Vec::new();
    for lt in link_ids {
        let domains: Vec<TypeSlot> = raw_domains
            .get(&lt)
            .into_iter()
            .flatten()
            .map(|&(raw, res)| make_slot(s, raw, res, names))
            .collect();
        let ranges: Vec<TypeSlot> = raw_ranges
            .get(&lt)
            .into_iter()
            .flatten()
            .map(|&(raw, res)| {
                let slot = make_slot(s, raw, res, names);
                if let Some(vr) = &slot.refinement {
                    if refinement_ids.insert(vr.type_id) {
                        refinements.push(vr.clone());
                    }
                }
                slot
            })
            .collect();
        links.push(LinkSpec {
            id: lt,
            name: names.label(lt),
            kind: link_kind_name(s, lt),
            domains,
            ranges,
            card: cards.get(&lt).copied(),
        });
    }
    refinements.sort_by_key(|r| r.type_id);

    Some(ContextSchema {
        context: ctx,
        context_name: names.label(ctx),
        signatures,
        bindings: bindings_vec,
        allowed_types,
        refinements,
        links,
        member_cards,
    })
}

/// Convenience wrapper over any [`ReadView`].
pub fn inspect_context_schema_view(
    view: &dyn ReadView,
    ctx: Id,
    names: &NameMap,
) -> Result<Option<ContextSchema>, StoreError> {
    let mut elems = view.scan_all(&ScanPattern::default())?;
    elems.sort_by_key(|e| e.id);
    let present = Present::new(elems);
    let s = Ps::new(&present);
    Ok(inspect_context_schema(&s, ctx, names))
}

impl ContextSchema {
    /// Emit a JSON Schema Draft 2020-12 document describing valid link
    /// assertions and retractions inside this closed Context, ready for LLM
    /// tool definitions or schema-constrained decoding.
    pub fn to_json_schema(&self) -> String {
        use json_fmt::Json;

        let mut defs: Vec<(String, Json)> = Vec::new();
        for vr in &self.refinements {
            defs.push((vr.name.clone(), vr.to_json_val()));
        }

        let mut link_variants: Vec<Json> = Vec::new();
        for l in &self.links {
            let domain_desc = if l.domains.is_empty() {
                "Any live element id".to_string()
            } else {
                l.domains
                    .iter()
                    .map(|d| d.describe(&self.context_name))
                    .collect::<Vec<_>>()
                    .join(" & ")
            };

            let subject_schema = Json::Obj(vec![
                ("type".into(), Json::str("string")),
                (
                    "description".into(),
                    Json::str(format!("Element id or name of type: {domain_desc}")),
                ),
            ]);

            let object_schema = if l.ranges.len() == 1 {
                slot_to_json_schema(&l.ranges[0], &self.context_name)
            } else if l.ranges.is_empty() {
                Json::Obj(vec![(
                    "description".into(),
                    Json::str("Any live element id or primitive value"),
                )])
            } else {
                Json::Obj(vec![(
                    "allOf".into(),
                    Json::Arr(
                        l.ranges
                            .iter()
                            .map(|r| slot_to_json_schema(r, &self.context_name))
                            .collect(),
                    ),
                )])
            };

            let mut variant_desc = format!(
                "{} link '{}' in context '{}': subject ({domain_desc})",
                l.kind, l.name, self.context_name
            );
            if !l.ranges.is_empty() {
                let rs: Vec<String> = l
                    .ranges
                    .iter()
                    .map(|r| r.describe(&self.context_name))
                    .collect();
                variant_desc.push_str(&format!(" -> object ({})", rs.join(" & ")));
            }
            if let Some((lo, hi)) = l.card {
                variant_desc.push_str(&format!(
                    "; cardinality {} per subject (retract existing link to replace)",
                    format_card(lo, hi)
                ));
            }

            let mut props = vec![
                (
                    "op".into(),
                    Json::Obj(vec![("const".into(), Json::str("assert_link"))]),
                ),
                (
                    "link_type".into(),
                    Json::Obj(vec![("const".into(), Json::str(&l.name))]),
                ),
                ("subject".into(), subject_schema),
                ("object".into(), object_schema),
                (
                    "id".into(),
                    Json::Obj(vec![
                        ("type".into(), Json::str("string")),
                        (
                            "description".into(),
                            Json::str(
                                "Optional client label for referencing this link in meta-links",
                            ),
                        ),
                    ]),
                ),
            ];
            if let Some((lo, hi)) = l.card {
                props.push((
                    "x-metastrudel-card".into(),
                    Json::Obj(vec![
                        ("min".into(), Json::Int(lo as i128)),
                        (
                            "max".into(),
                            hi.map_or(Json::Null, |h| Json::Int(h as i128)),
                        ),
                    ]),
                ));
            }

            link_variants.push(Json::Obj(vec![
                ("title".into(), Json::str(format!("assert_{}", l.name))),
                ("description".into(), Json::str(variant_desc)),
                ("type".into(), Json::str("object")),
                ("additionalProperties".into(), Json::Bool(false)),
                ("properties".into(), Json::Obj(props)),
                (
                    "required".into(),
                    Json::Arr(vec![
                        Json::str("op"),
                        Json::str("link_type"),
                        Json::str("subject"),
                        Json::str("object"),
                    ]),
                ),
            ]));
        }

        // Retract op variant so the agent can revise beliefs atomically in one delta
        link_variants.push(Json::Obj(vec![
            ("title".into(), Json::str("retract")),
            (
                "description".into(),
                Json::str(
                    "Retract an existing live element (and cascade its dependent meta-links)",
                ),
            ),
            ("type".into(), Json::str("object")),
            ("additionalProperties".into(), Json::Bool(false)),
            (
                "properties".into(),
                Json::Obj(vec![
                    (
                        "op".into(),
                        Json::Obj(vec![("const".into(), Json::str("retract"))]),
                    ),
                    (
                        "id".into(),
                        Json::Obj(vec![
                            ("type".into(), Json::str("string")),
                            (
                                "description".into(),
                                Json::str("Existing live element id or name to retract"),
                            ),
                        ]),
                    ),
                ]),
            ),
            (
                "required".into(),
                Json::Arr(vec![Json::str("op"), Json::str("id")]),
            ),
        ]));

        let mut root = vec![
            (
                "$schema".into(),
                Json::str("https://json-schema.org/draft/2020-12/schema"),
            ),
            (
                "title".into(),
                Json::str(format!("MetastrudelDelta_{}", self.context_name)),
            ),
            (
                "description".into(),
                Json::str(format!(
                    "Typed memory transaction delta for closed context '{}'",
                    self.context_name
                )),
            ),
            ("type".into(), Json::str("object")),
            ("additionalProperties".into(), Json::Bool(false)),
            (
                "properties".into(),
                Json::Obj(vec![
                    (
                        "context".into(),
                        Json::Obj(vec![("const".into(), Json::str(&self.context_name))]),
                    ),
                    (
                        "ops".into(),
                        Json::Obj(vec![
                            ("type".into(), Json::str("array")),
                            ("minItems".into(), Json::Int(1)),
                            (
                                "items".into(),
                                Json::Obj(vec![("oneOf".into(), Json::Arr(link_variants))]),
                            ),
                        ]),
                    ),
                ]),
            ),
            (
                "required".into(),
                Json::Arr(vec![Json::str("context"), Json::str("ops")]),
            ),
        ];
        if !defs.is_empty() {
            root.push(("$defs".into(), Json::Obj(defs)));
        }

        Json::Obj(root).encode()
    }

    /// Compact, token-efficient schema summary designed for LLM system prompts.
    pub fn to_prompt_summary(&self) -> String {
        let mut out = String::new();
        let sigs: Vec<&str> = self.signatures.iter().map(|(_, n)| n.as_str()).collect();
        out.push_str(&format!(
            "Context '{}' conforms to [{}]",
            self.context_name,
            sigs.join(", ")
        ));
        if !self.bindings.is_empty() {
            let bs: Vec<String> = self
                .bindings
                .iter()
                .map(|(_, p, _, b)| format!("{p} := {b}"))
                .collect();
            out.push_str(&format!(" with bindings [{}]", bs.join(", ")));
        }
        out.push_str(".\n");

        if !self.refinements.is_empty() {
            out.push_str("Value types:\n");
            for r in &self.refinements {
                out.push_str(&format!("  - {}\n", r.describe()));
            }
        }
        if !self.links.is_empty() {
            out.push_str("Links:\n");
            for l in &self.links {
                let ds = if l.domains.is_empty() {
                    "*".into()
                } else {
                    l.domains
                        .iter()
                        .map(|d| d.describe(&self.context_name))
                        .collect::<Vec<_>>()
                        .join(" & ")
                };
                let rs = if l.ranges.is_empty() {
                    "*".into()
                } else {
                    l.ranges
                        .iter()
                        .map(|r| r.describe(&self.context_name))
                        .collect::<Vec<_>>()
                        .join(" & ")
                };
                let card = l
                    .card
                    .map(|(lo, hi)| format!(" (card {})", format_card(lo, hi)))
                    .unwrap_or_default();
                out.push_str(&format!("  - {}: {} -> {}{}\n", l.name, ds, rs, card));
            }
        }
        if !self.member_cards.is_empty() {
            out.push_str("Member cardinalities:\n");
            for mc in &self.member_cards {
                out.push_str(&format!(
                    "  - {}: {}\n",
                    mc.ty.describe(&self.context_name),
                    format_card(mc.lo, mc.hi)
                ));
            }
        }
        out
    }
}

fn slot_to_json_schema(slot: &TypeSlot, ctx_name: &str) -> json_fmt::Json {
    use json_fmt::Json;
    if let Some(vr) = &slot.refinement {
        let mut obj = vr.to_json_val();
        if let Json::Obj(ref mut kvs) = obj {
            kvs.push(("$ref_def".into(), Json::str(format!("#/$defs/{}", vr.name))));
        }
        return obj;
    }
    if slot.is_primitive {
        return Json::Obj(vec![
            (
                "type".into(),
                Json::str(json_type_of_prim(slot.resolved_type)),
            ),
            ("description".into(), Json::str(slot.describe(ctx_name))),
        ]);
    }
    Json::Obj(vec![
        ("type".into(), Json::str("string")),
        (
            "description".into(),
            Json::str(format!(
                "Existing live element id or name of type: {}",
                slot.describe(ctx_name)
            )),
        ),
    ])
}
