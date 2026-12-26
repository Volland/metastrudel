//! Streaming row assembly, `resultOrder`, request modifiers and outcome handling
//! (design D6 of `add-query-frontends`).

use crate::types::{Compiled, Dir, Lang, Modifiers, ResultRow, ResultShape, RunError, RunErrorKind};
use metastrudel_core::query::engine::{builtin, Outcome};
use metastrudel_core::query::{Goal, MatchPat, Shape as QShape, Slot, Term as QTerm};
use metastrudel_core::store::ReadView;
use metastrudel_core::types::{Id, ScanPattern, Scope, Shape as ElShape, Term as ElTerm, TyFilter, Value};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet};

// @tg: implements:: [[openspec:frontends#Optional patterns compile to presence masks]]
/// Assemble one [`ResultRow`] from one Answer of the entry predicate
/// `ans(B1, V1, …, Bn, Vn)`. Returns `None` if `answer.len() != 2 * n` or a flag
/// is not a `Value::Bool`.
pub fn assemble_row(shape: &ResultShape, answer: &[ElTerm]) -> Option<ResultRow> {
    let n = shape.columns.len();
    if answer.len() != 2 * n {
        return None;
    }
    let mut row = Vec::with_capacity(n);
    for i in 0..n {
        match &answer[2 * i] {
            ElTerm::Val(Value::Bool(true)) => row.push(Some(answer[2 * i + 1].clone())),
            ElTerm::Val(Value::Bool(false)) => row.push(None),
            _ => return None,
        }
    }
    Some(row)
}

/// True when `compiled` is a SPARQL `ASK` query (0 projected columns).
pub fn is_ask(compiled: &Compiled) -> bool {
    compiled.shape.lang == Lang::Sparql && compiled.shape.columns.is_empty()
}

// @tg: implements:: [[openspec:frontends#Ordering and slicing are request modifiers]]
/// The answer limit to pass to the underlying query run:
/// - `ASK`: `Some(1)`
/// - `LIMIT k` with `OFFSET o` and no `ORDER BY`: `Some(o + k)`
/// - Otherwise (`ORDER BY`, or no `LIMIT`): `None`
pub fn answer_limit_for_run(compiled: &Compiled) -> Option<usize> {
    if is_ask(compiled) {
        return Some(1);
    }
    if compiled.modifiers.order.is_empty() {
        compiled
            .modifiers
            .limit
            .map(|k| compiled.modifiers.offset.saturating_add(k))
    } else {
        None
    }
}

fn cell_rank(lang: Lang, cell: &Option<ElTerm>) -> u8 {
    match (lang, cell) {
        (Lang::Sparql, None) => 0,
        (Lang::Sparql, Some(ElTerm::Ref(_))) => 1,
        (Lang::Sparql, Some(ElTerm::Val(_))) => 2,
        (Lang::Cypher, Some(ElTerm::Ref(_))) => 0,
        (Lang::Cypher, Some(ElTerm::Val(_))) => 1,
        (Lang::Cypher, None) => 2,
    }
}

/// Compare two cells in `lang`'s result order (mirrors Lean `Order.cmpCell`).
pub fn cmp_cell(lang: Lang, a: &Option<ElTerm>, b: &Option<ElTerm>) -> Ordering {
    match cell_rank(lang, a).cmp(&cell_rank(lang, b)) {
        Ordering::Equal => match (a, b) {
            (Some(ElTerm::Ref(x)), Some(ElTerm::Ref(y))) => x.0.cmp(&y.0),
            (Some(ElTerm::Val(u)), Some(ElTerm::Val(v))) => u.cmp(v),
            _ => Ordering::Equal,
        },
        ord => ord,
    }
}

// @tg: implements:: [[openspec:frontends#Result order]]
/// Compare two rows: sort keys in their direction, then every column in order ascending
/// (mirrors Lean `Order.cmpRow`).
pub fn cmp_row(shape: &ResultShape, modifiers: &Modifiers, a: &ResultRow, b: &ResultRow) -> Ordering {
    let lang = shape.lang;
    for &(col, dir) in &modifiers.order {
        let ca = a.get(col).and_then(|c| c.as_ref()).cloned();
        let cb = b.get(col).and_then(|c| c.as_ref()).cloned();
        let ord = cmp_cell(lang, &ca, &cb);
        let ord = match dir {
            Dir::Asc => ord,
            Dir::Desc => ord.reverse(),
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    let len = a.len().max(b.len());
    for i in 0..len {
        let ord = match (a.get(i), b.get(i)) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some(ca), Some(cb)) => cmp_cell(lang, ca, cb),
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

// @tg: implements:: [[openspec:frontends#Ordering and slicing are request modifiers]]
// @tg: implements:: [[openspec:frontends#Front-end limits]]
/// Apply `ORDER BY`, `OFFSET` and `LIMIT` to assembled rows, enforcing `sorted_rows`.
pub fn apply_modifiers(
    shape: &ResultShape,
    modifiers: &Modifiers,
    mut rows: Vec<ResultRow>,
    max_sorted_rows: usize,
) -> Result<Vec<ResultRow>, RunError> {
    if !modifiers.order.is_empty() {
        if rows.len() > max_sorted_rows {
            return Err(RunError {
                kind: RunErrorKind::Limit,
                outcome: None,
                limit: Some(("sorted-rows".to_string(), max_sorted_rows)),
                message: format!(
                    "ORDER BY received {} rows, exceeding sorted-rows limit {}",
                    rows.len(),
                    max_sorted_rows
                ),
            });
        }
        rows.sort_by(|a, b| cmp_row(shape, modifiers, a, b));
    }
    let iter = rows.into_iter().skip(modifiers.offset);
    let out: Vec<ResultRow> = match modifiers.limit {
        Some(k) => iter.take(k).collect(),
        None => iter.collect(),
    };
    Ok(out)
}

// @tg: implements:: [[openspec:frontends#Results carry the run outcome]]
// @tg: implements:: [[openspec:frontends#Other outcomes are run errors]]
/// Check whether a run outcome may be serialised as rows / an `ASK` boolean.
/// Only `Complete`, or `Truncated` when the front-end itself set the answer limit
/// (`o + k` or `1` for `ASK`), succeeds; everything else is a `RunError` of kind `Outcome`.
pub fn check_outcome(outcome: &Outcome, frontend_set_limit: bool) -> Result<(), RunError> {
    match outcome {
        Outcome::Complete => Ok(()),
        Outcome::Truncated if frontend_set_limit => Ok(()),
        Outcome::Truncated => Err(RunError {
            kind: RunErrorKind::Outcome,
            outcome: Some("truncated".into()),
            limit: None,
            message: "run truncated at caller answer limit".into(),
        }),
        Outcome::Exhausted => Err(RunError {
            kind: RunErrorKind::Outcome,
            outcome: Some("exhausted".into()),
            limit: None,
            message: "run exhausted budget".into(),
        }),
        Outcome::Cancelled => Err(RunError {
            kind: RunErrorKind::Outcome,
            outcome: Some("cancelled".into()),
            limit: None,
            message: "run cancelled".into(),
        }),
        Outcome::Failed(e) => Err(RunError {
            kind: RunErrorKind::Outcome,
            outcome: Some("failed".into()),
            limit: None,
            message: format!("store fault: {e:?}"),
        }),
    }
}

// @tg: implements:: [[openspec:frontends#Result rows are streamed]]
/// Streaming row assembler for runs without `ORDER BY` (design D2, D6):
/// pulls Answers one at a time from `inner`, drops `offset`, stops after `limit`,
/// and yields each assembled [`ResultRow`] before the underlying iterator finishes.
pub struct RowStream<I> {
    inner: I,
    shape: ResultShape,
    skip: usize,
    remaining: Option<usize>,
}

impl<I> RowStream<I> {
    pub fn new(inner: I, shape: ResultShape, offset: usize, limit: Option<usize>) -> Self {
        Self { inner, shape, skip: offset, remaining: limit }
    }
}

impl<I> Iterator for RowStream<I>
where
    I: Iterator<Item = Vec<ElTerm>>,
{
    type Item = Option<ResultRow>;

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(0) = self.remaining {
            return None;
        }
        while self.skip > 0 {
            self.inner.next()?;
            self.skip -= 1;
        }
        let ans = self.inner.next()?;
        if let Some(rem) = self.remaining.as_mut() {
            *rem -= 1;
        }
        Some(assemble_row(&self.shape, &ans))
    }
}

// @tg: implements:: [[openspec:frontends#Multi-valued properties are noted]]
// @tg: implements:: [[openspec:frontends#Cypher properties are Attribute links]]
/// An advisory note attached to a front-end run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrontendNote {
    /// `multi-valued-property`: `subject` is the first Element by id with several
    /// Values (`count`) for the accessed property key `attr`.
    MultiValuedProperty { subject: Id, attr: Id, count: usize },
}

impl FrontendNote {
    /// The spec name of the note.
    pub fn name(&self) -> &'static str {
        match self {
            FrontendNote::MultiValuedProperty { .. } => "multi-valued-property",
        }
    }
}

/// The property keys a Cypher query accesses as `v.k`, in id order. The translator writes
/// an access as `k V K, K =< K` in one clause, so a key is accessed where a Match of
/// constant type k has a variable object K, the clause has the goal `K =< K`, and no Atom
/// Match makes K a node (`MATCH (a)-[:k]->(b) WHERE b <= b`). A property map fixes the
/// Value, and SPARQL has no property access: neither gives a key.
pub fn accessed_keys(compiled: &Compiled) -> Vec<Id> {
    let mut keys = BTreeSet::new();
    if compiled.shape.lang == Lang::Cypher {
        for clause in &compiled.program.clauses {
            keys_of(&clause.body, &mut keys);
        }
    }
    keys.into_iter().collect()
}

fn keys_of(goals: &[Goal], keys: &mut BTreeSet<Id>) {
    let is_value = |k: u32| {
        goals.iter().any(|g| {
            matches!(g, Goal::Call(p, args)
                if *p == builtin::LE && matches!(args[..], [QTerm::Var(a), QTerm::Var(b)] if a == k && b == k))
        })
    };
    let is_node = |k: u32| {
        goals.iter().any(|g| {
            matches!(g, Goal::Match(m) if m.shape == Some(QShape::Atom) && m.id == Some(Slot::Var(k)))
        })
    };
    for g in goals {
        match g {
            Goal::Match(MatchPat { ty: Some(Slot::Const(key)), object: Some(Slot::Var(k)), with_subtypes: true, .. })
                if is_value(*k) && !is_node(*k) =>
            {
                keys.insert(*key);
            }
            Goal::Not(gs) | Goal::Within(_, gs) | Goal::Pi(_, gs) | Goal::Sigma(_, gs) | Goal::Hyp(_, gs) => {
                keys_of(gs, keys)
            }
            Goal::Or(l, r) => {
                keys_of(l, keys);
                keys_of(r, keys);
            }
            _ => {}
        }
    }
}

// @tg: implements:: [[openspec:frontends#Multi-valued properties are noted]]
/// For each of `keys`, the note on the first Element by id with several distinct Values
/// for it in `view` and `scope`; a Link of a subtype of the key counts, as it does for an
/// access. `receive` is called for each version read and may end the scan.
pub fn multi_valued_properties(
    view: &dyn ReadView,
    scope: Scope,
    keys: &[Id],
    receive: &mut dyn FnMut() -> Result<(), Outcome>,
) -> Result<Vec<FrontendNote>, Outcome> {
    let member_of = match scope {
        Scope::All => None,
        Scope::Ctx(c) => Some(c),
    };
    let mut notes = Vec::new();
    for &attr in keys {
        let pat = ScanPattern {
            shape: Some(ElShape::Link),
            ty: Some(TyFilter::WithSubtypes(attr)),
            member_of,
            ..Default::default()
        };
        let mut by_subj: BTreeMap<Id, HashSet<Value>> = BTreeMap::new();
        for el in view.scan(&pat) {
            let el = el.map_err(Outcome::Failed)?;
            receive()?;
            if let Some((subj, ElTerm::Val(v))) = el.link {
                by_subj.entry(subj).or_default().insert(v);
            }
        }
        if let Some((subject, vals)) = by_subj.into_iter().find(|(_, vals)| vals.len() > 1) {
            notes.push(FrontendNote::MultiValuedProperty { subject, attr, count: vals.len() });
        }
    }
    Ok(notes)
}

/// Check the `program-clauses` limit against a caller-supplied [`crate::Limits`].
pub fn check_clause_limit(compiled: &Compiled, max_clauses: usize) -> Result<(), RunError> {
    if compiled.program.clauses.len() > max_clauses {
        Err(RunError {
            kind: RunErrorKind::Limit,
            outcome: None,
            limit: Some(("program-clauses".to_string(), max_clauses)),
            message: format!(
                "compiled program has {} clauses, exceeding limit {max_clauses}",
                compiled.program.clauses.len()
            ),
        })
    } else {
        Ok(())
    }
}
