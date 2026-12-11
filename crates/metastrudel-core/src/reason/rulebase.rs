//! Rule bases (design D3): the clauses of every `q:Pred` a goal reaches
//! through Calls, each read from its predicate's home through the codec's
//! `clauses_of` ([[tg.md/adr/0051-predicate-clauses-are-homed-with-their-predicate]],
//! [[tg.md/adr/0078-hypothetical-clauses-are-not-rules]]), in rounds, as
//! `ruleBaseV` of `lean/Metastrudel/Datalog/Route.lean`. Rust never reads the
//! `q:` metagraph itself (ADR 0043): it scans the Elements homed in a home,
//! asks [`Codec::clause_heads`] what each stored clause's head Calls, and hands
//! [`Codec::clauses_of`] the Elements without the clauses of other heads, so a
//! clause whose head Calls `of` or another home's predicate is never decoded.

use super::fragment::{lower, DClause};
use super::ReasonError;
use crate::query::engine::builtin;
use crate::query::{Clause, Codec, CodecFailure, ErrorAt, Goal};
use crate::store::{ReadView, StoreError};
use crate::types::{Element, Id, Interval, ScanPattern, TyFilter};
use crate::vocab::{Q_CLAUSE, Q_PRED};
use std::collections::BTreeMap;

/// A decoded clause with the home `clauses_of` read it from.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct RClause {
    pub home: Id,
    pub clause: Clause,
}

/// A stored clause the rule base leaves out without decoding it, named by its
/// `q:Clause` id: its home and the predicate its head Calls.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Skipped {
    pub home: Id,
    pub pred: Id,
    pub clause: Id,
}

/// The root goal (a decoded clause), the clauses of every predicate it
/// reaches, what the router reports about clauses it did not collect, and the
/// stored Elements the clauses were decoded from (lean-elpi decodes them in Lean).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct RuleBase {
    pub goal: Clause,
    pub clauses: Vec<RClause>,
    /// Clauses whose head Calls a collected predicate but that are homed elsewhere.
    pub foreign: Vec<Skipped>,
    /// Clauses whose head Calls `of`, in a home the rule base reads.
    pub typing: Vec<Skipped>,
    /// The live Elements of the homes the clauses were read from, by id.
    pub elements: Vec<Element>,
}

impl RuleBase {
    /// A rule base a caller supplies itself (a checker's typing clauses, not
    /// reached from a stored goal; design D12): no foreign or typing clauses
    /// and no stored Elements.
    pub fn from_clauses(goal: Clause, clauses: Vec<RClause>) -> RuleBase {
        RuleBase { goal, clauses, ..RuleBase::default() }
    }

    /// The clauses that lower, for the Datalog semantics (`RuleBase.program`).
    pub fn program(&self) -> Vec<DClause> {
        self.clauses.iter().filter_map(|rc| lower(rc.home, &rc.clause).ok()).collect()
    }
}

/// Why a rule base was not collected: a store fault (the solve ends
/// `failed`), or an error (`engine` for a clause that does not decode).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CollectFailure {
    Failed(StoreError),
    Error(ReasonError),
}

impl From<StoreError> for CollectFailure {
    fn from(e: StoreError) -> Self {
        CollectFailure::Failed(e)
    }
}

/* ---------- the predicates a clause Calls ---------- */

fn goal_calls(g: &Goal, out: &mut Vec<Id>) {
    match g {
        Goal::Match(_) => {}
        Goal::Call(p, _) => out.push(*p),
        Goal::Or(l, r) => {
            goals_calls(l, out);
            goals_calls(r, out);
        }
        Goal::Not(b) | Goal::Pi(_, b) | Goal::Sigma(_, b) | Goal::Within(_, b) => goals_calls(b, out),
        Goal::Hyp(a, b) => {
            a.iter().for_each(|c| goals_calls(&c.body, out));
            goals_calls(b, out);
        }
    }
}

fn goals_calls(gs: &[Goal], out: &mut Vec<Id>) {
    gs.iter().for_each(|g| goal_calls(g, out));
}

/// The predicates a clause's body Calls, assumed clauses' bodies included (`clauseCalls`).
pub fn clause_calls(c: &Clause) -> Vec<Id> {
    let mut out = Vec::new();
    goals_calls(&c.body, &mut out);
    out
}

/* ---------- collection ---------- */

/// A codec failure as a reasoning error: a stored clause that does not decode
/// is `engine`, with the codec error code and the offending id.
fn codec_error(pred: Id, f: CodecFailure) -> ReasonError {
    match f {
        CodecFailure::Codec(e) => {
            let at = match e.at {
                ErrorAt::Id(x) => format!(" at {x:?}"),
                ErrorAt::Pos { line, col } => format!(" at {line}:{col}"),
                ErrorAt::None => String::new(),
            };
            ReasonError::Engine(format!("{}{at} in the clauses of {pred:?}: {}", e.code.name(), e.detail))
        }
        CodecFailure::MalformedRequest => {
            ReasonError::Engine(format!("malformed codec request for the clauses of {pred:?}"))
        }
        CodecFailure::NotReady => ReasonError::Runtime("the Lean runtime is not ready".into()),
        CodecFailure::Internal => ReasonError::Runtime("internal codec failure".into()),
    }
}

/// Reads homes, and the heads of their stored clauses, once each.
struct Homes<'v> {
    view: &'v dyn ReadView,
    codec: &'v dyn Codec,
    read: BTreeMap<Id, Vec<Element>>,
    heads: BTreeMap<Id, Vec<(Id, Id)>>,
}

/// A version as a query reads it (`Eval.observe`): live, whatever its
/// intervals, so the codec, which reads only live Elements, decodes the
/// clauses visible in a view as of the past (`ruleBase` reads `Eval.View`).
fn observe(e: Element) -> Element {
    let open = Interval { start: 0, end: None };
    Element { valid: open, tx: open, ..e }
}

impl Homes<'_> {
    fn elements(&mut self, h: Id) -> Result<&[Element], StoreError> {
        if !self.read.contains_key(&h) {
            let mut es: Vec<Element> =
                self.view.scan_all(&ScanPattern { home: Some(h), ..ScanPattern::default() })?.into_iter().map(observe).collect();
            es.sort_by_key(|e| e.id);
            self.read.insert(h, es);
        }
        Ok(&self.read[&h])
    }

    /// The stored clauses of `h` whose head reads, with the predicate it Calls
    /// (`clauseHeads`); a codec failure is `engine`, naming `pred`.
    fn heads(&mut self, h: Id, pred: Id) -> Result<&[(Id, Id)], CollectFailure> {
        if !self.heads.contains_key(&h) {
            let codec = self.codec;
            let hs = codec.clause_heads(h, self.elements(h)?).map_err(|f| CollectFailure::Error(codec_error(pred, f)))?;
            self.heads.insert(h, hs);
        }
        Ok(&self.heads[&h])
    }

    /// The clauses of `p` in its home `h` (`clausesOfPred`): `clauses_of` over
    /// the Elements of `h` without the stored clauses whose head Calls anything
    /// but `p`, so only a clause of `p`, or one whose head does not read, is decoded.
    fn clauses_of_pred(&mut self, h: Id, p: Id) -> Result<Vec<Clause>, CollectFailure> {
        let others: Vec<Id> = self.heads(h, p)?.iter().filter(|(_, q)| *q != p).map(|(x, _)| *x).collect();
        let codec = self.codec;
        let es: Vec<Element> = self.elements(h)?.iter().filter(|e| !others.contains(&e.id)).cloned().collect();
        codec.clauses_of(h, p, &es).map_err(|f| CollectFailure::Error(codec_error(p, f)))
    }
}

/// The rule base of `goal` in `view` (`ruleBaseV`); [`rule_base_with`] with
/// no supplied clauses.
pub fn rule_base(view: &dyn ReadView, codec: &dyn Codec, goal: Clause) -> Result<RuleBase, CollectFailure> {
    rule_base_with(view, codec, goal, &[])
}

/// A supplied clause has no stored id: its notes name [`SUPPLIED`].
pub const SUPPLIED: Id = Id(0);

/// The rule base of `goal` in `view` together with `supplied`, decoded
/// clauses that are in no view ([[tg.md/adr/0089-front-end-queries-run-unstored]]):
/// rounds of `clauses_of` over the `q:Pred` predicates not yet read, each from
/// its home, after the heads of the home's stored clauses are read; the first
/// codec error ends it. A predicate that is no stored `q:Pred` but heads a
/// supplied clause is homed with its first supplied clause. A predicate's
/// clauses are its stored ones, then its supplied ones homed with it, in the
/// order given. Then, by their heads alone and never decoded, the clauses of
/// the collected predicates homed elsewhere (`foreign`) and the clauses whose
/// head Calls `of` in their homes (`typing`), for the router's notes; a
/// supplied clause among them is named [`SUPPLIED`]. Nothing is committed.
///
/// Homes holding a `q:Clause` are visited in id order, where Lean visits them
/// in view order.
// @tg: implements:: [[openspec:reasoning#Predicate definitions are homed with their predicate]]
// @tg: implements:: [[openspec:reasoning#Hypothetical clauses are not rules]] {confidence: partial}
// @tg: implements:: [[openspec:reasoning#Undecodable clauses fail the solve]]
// @tg: implements:: [[openspec:reasoning#Typing clauses do not extend the typing predicate]] {confidence: partial}
// @tg: implements:: [[openspec:reasoning#Solves over supplied clauses]]
pub fn rule_base_with(
    view: &dyn ReadView,
    codec: &dyn Codec,
    goal: Clause,
    supplied: &[RClause],
) -> Result<RuleBase, CollectFailure> {
    let mut homes = Homes { view, codec, read: BTreeMap::new(), heads: BTreeMap::new() };
    let mut home_of: BTreeMap<Id, Id> = BTreeMap::new();
    let mut stored: Vec<Id> = Vec::new();
    let mut done: Vec<Id> = Vec::new();
    let mut clauses: Vec<RClause> = Vec::new();
    let mut todo = clause_calls(&goal);
    loop {
        let mut round: Vec<Id> = Vec::new();
        for p in todo {
            if p == builtin::OF || done.contains(&p) || round.contains(&p) {
                continue;
            }
            match view.get(p)? {
                Some(e) if e.ty == Q_PRED => {
                    home_of.insert(p, e.home);
                    stored.push(p);
                    round.push(p);
                }
                _ => {
                    if let Some(rc) = supplied.iter().find(|rc| rc.clause.pred == p) {
                        home_of.insert(p, rc.home);
                        round.push(p);
                    }
                }
            }
        }
        if round.is_empty() {
            break;
        }
        let mut cs: Vec<RClause> = Vec::new();
        for &p in &round {
            let h = home_of[&p];
            if stored.contains(&p) {
                let got = homes.clauses_of_pred(h, p)?;
                cs.extend(got.into_iter().map(|clause| RClause { home: h, clause }));
            }
            cs.extend(supplied.iter().filter(|rc| rc.clause.pred == p && rc.home == h).cloned());
        }
        todo = cs.iter().flat_map(|rc| clause_calls(&rc.clause)).collect();
        done.extend(round);
        clauses.extend(cs);
    }
    let mut clause_homes: Vec<Id> = view
        .scan_all(&ScanPattern { ty: Some(TyFilter::Exact(Q_CLAUSE)), ..ScanPattern::default() })?
        .into_iter()
        .map(|e| e.home)
        .collect();
    clause_homes.sort();
    clause_homes.dedup();
    let mut foreign = Vec::new();
    for &p in &done {
        for &h in &clause_homes {
            if home_of.get(&p) == Some(&h) {
                continue;
            }
            let hs = homes.heads(h, p)?;
            foreign.extend(hs.iter().filter(|(_, q)| *q == p).map(|&(clause, _)| Skipped { home: h, pred: p, clause }));
        }
    }
    for &p in &done {
        let h = home_of[&p];
        foreign.extend(
            supplied.iter().filter(|rc| rc.clause.pred == p && rc.home != h).map(|rc| Skipped { home: rc.home, pred: p, clause: SUPPLIED }),
        );
    }
    let mut pred_homes: Vec<Id> = Vec::new();
    for p in &done {
        let h = home_of[p];
        if !pred_homes.contains(&h) {
            pred_homes.push(h);
        }
    }
    let mut typing = Vec::new();
    for &h in &pred_homes {
        let hs = homes.heads(h, builtin::OF)?;
        typing.extend(hs.iter().filter(|(_, q)| *q == builtin::OF).map(|&(clause, _)| Skipped { home: h, pred: builtin::OF, clause }));
    }
    typing.extend(
        supplied
            .iter()
            .filter(|rc| rc.clause.pred == builtin::OF && pred_homes.contains(&rc.home))
            .map(|rc| Skipped { home: rc.home, pred: builtin::OF, clause: SUPPLIED }),
    );
    let mut elements: Vec<Element> = pred_homes
        .iter()
        .flat_map(|h| homes.read.get(h).cloned().unwrap_or_default())
        .collect();
    elements.sort_by_key(|e| e.id);
    Ok(RuleBase { goal, clauses, foreign, typing, elements })
}

#[cfg(test)]
mod tests {
    use super::super::fragment::tests::*;
    use super::*;
    use crate::query::{CodecError, CodecErrorCode, Hints, Local, NameEntry, Program, QueryGraph};
    use crate::store::{IndexKey, Scan, Stats};
    use crate::query::Term;
    use crate::types::{AsOf, Interval, NewElement};

    /// A view over a list of Elements (all visible).
    pub struct ListView(pub Vec<Element>);

    impl Stats for ListView {
        fn versions(&self) -> u64 {
            self.0.len() as u64
        }
        fn estimate(&self, _: &ScanPattern) -> u64 {
            self.0.len() as u64
        }
        fn distinct(&self, _: IndexKey) -> u64 {
            1
        }
    }

    impl ReadView for ListView {
        fn as_of(&self) -> AsOf {
            AsOf::Tx(0)
        }
        fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
            Ok(self.0.iter().find(|e| e.id == id).cloned())
        }
        fn scan<'a>(&'a self, p: &ScanPattern) -> Scan<'a> {
            let p = p.clone();
            Box::new(
                self.0
                    .iter()
                    .filter(move |e| {
                        p.home.is_none_or(|h| e.home == h)
                            && match p.ty {
                                Some(TyFilter::Exact(t)) => e.ty == t,
                                _ => true,
                            }
                    })
                    .cloned()
                    .map(Ok),
            )
        }
    }

    pub fn el(id: Id, home: Id, ty: Id) -> Element {
        Element { id, home, ty, link: None, valid: Interval::ALWAYS, tx: Interval::ALWAYS }
    }

    /// A codec over a fixed table: the clauses of `(home, pred)` are those
    /// listed for it whose stored Element (`q:Clause` id) is among the
    /// Elements passed in; an entry with an error fails.
    struct TableCodec(Vec<(Id, Id, Id, Result<Clause, CodecError>)>);

    impl Codec for TableCodec {
        fn parse(&self, _: &str, _: &[NameEntry], _: Id) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
            unimplemented!()
        }
        fn print(&self, _: &Program, _: &[NameEntry], _: Id, _: &[Local], _: &[Option<String>]) -> Result<String, CodecFailure> {
            unimplemented!()
        }
        fn encode(&self, _: Id, _: &Program, _: &[Local]) -> Result<Vec<NewElement>, CodecFailure> {
            unimplemented!()
        }
        fn decode(&self, _: &QueryGraph) -> Result<(Program, Vec<Local>), CodecFailure> {
            unimplemented!()
        }
        fn clauses_of(&self, home: Id, pred: Id, elements: &[Element]) -> Result<Vec<Clause>, CodecFailure> {
            let mut out = Vec::new();
            for (h, p, id, c) in &self.0 {
                if *h == home && elements.iter().any(|e| e.id == *id && e.ty == Q_CLAUSE) {
                    match c {
                        Err(e) => return Err(CodecFailure::Codec(e.clone())),
                        Ok(c) if *p == pred => out.push(c.clone()),
                        Ok(_) => {}
                    }
                }
            }
            Ok(out)
        }
        fn clause_heads(&self, home: Id, elements: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure> {
            let mut out: Vec<(Id, Id)> = self
                .0
                .iter()
                .filter(|(h, _, id, _)| *h == home && elements.iter().any(|e| e.id == *id && e.ty == Q_CLAUSE))
                .map(|(_, p, id, _)| (*id, *p))
                .collect();
            out.sort();
            Ok(out)
        }
        fn retract_program(&self, _: Id, _: Id, _: &[Element]) -> Result<crate::kernel::Delta, CodecFailure> {
            unimplemented!()
        }
    }

    const L2: Id = Id(70400);
    const STEP: Id = Id(70401);
    const OTHER: Id = Id(70402);

    /// reach, step and other homed in LIB; reach's two clauses and other's in
    /// LIB, a third reach clause in L2, a typing clause in LIB.
    fn fixture() -> (ListView, TableCodec) {
        let preds = [REACH, STEP, OTHER].map(|p| el(p, LIB, Q_PRED));
        let mut es: Vec<Element> = preds.to_vec();
        for (i, h) in [(80001, LIB), (80002, LIB), (80003, L2), (80004, LIB), (80005, LIB), (80006, LIB)] {
            es.push(el(Id(i), h, Q_CLAUSE));
        }
        let step_c = cl(STEP, vec![v(0), v(1)], vec![link(DEPENDS_ON, Slot::Var(0), Slot::Var(1))]);
        let reach_a = cl(REACH, vec![v(0), v(1)], vec![call(STEP, vec![v(0), v(1)])]);
        let of_c = cl(builtin::OF, vec![v(0), v(1), v(2)], vec![]);
        let codec = TableCodec(vec![
            (LIB, REACH, Id(80001), Ok(reach_a)),
            (LIB, REACH, Id(80002), Ok(reach2())),
            (L2, REACH, Id(80003), Ok(reach1())),
            (LIB, STEP, Id(80004), Ok(step_c)),
            (LIB, OTHER, Id(80005), Ok(cl(OTHER, vec![], vec![]))),
            (LIB, builtin::OF, Id(80006), Ok(of_c)),
        ]);
        (ListView(es), codec)
    }

    fn goal_reach() -> Clause {
        cl(Id(0), vec![v(0)], vec![call(REACH, vec![Term::Const(ALICE), v(0)])])
    }

    use crate::query::Slot;

    // @tg: verifies:: [[openspec:reasoning#Predicate definitions are homed with their predicate#A clause in another library is ignored]] {level: unit}
    #[test]
    fn a_clause_in_another_library_is_ignored() {
        let (view, codec) = fixture();
        let rb = rule_base(&view, &codec, goal_reach()).unwrap();
        let reach: Vec<&RClause> = rb.clauses.iter().filter(|c| c.clause.pred == REACH).collect();
        assert_eq!(reach.len(), 2);
        assert!(reach.iter().all(|c| c.home == LIB));
        assert_eq!(rb.foreign, vec![Skipped { home: L2, pred: REACH, clause: Id(80003) }]);
        let notes = super::super::route::notes(&rb);
        assert!(notes.contains(&super::super::Note::ForeignClause { home: L2, pred: REACH, clause: Id(80003) }));
        assert!(notes.iter().any(|n| n.name() == "typing-clause-ignored"));
    }

    // @tg: verifies:: [[openspec:reasoning#Predicate definitions are homed with their predicate#Reachable predicates only]] {level: unit}
    #[test]
    fn reachable_predicates_only() {
        let (view, codec) = fixture();
        let rb = rule_base(&view, &codec, goal_reach()).unwrap();
        let mut preds: Vec<Id> = rb.clauses.iter().map(|c| c.clause.pred).collect();
        preds.dedup();
        assert_eq!(preds, vec![REACH, STEP]);
        assert!(rb.clauses.iter().all(|c| c.clause.pred != OTHER));
        // `of` clauses are never collected, only reported
        assert_eq!(rb.typing, vec![Skipped { home: LIB, pred: builtin::OF, clause: Id(80006) }]);
        assert!(rb.elements.iter().all(|e| e.home == LIB));
    }

    // @tg: verifies:: [[openspec:reasoning#Undecodable clauses fail the solve#Corrupt stored clause]] {level: unit}
    #[test]
    fn corrupt_stored_clause() {
        let (mut view, mut codec) = fixture();
        view.0.push(el(Id(80009), LIB, Q_CLAUSE));
        codec.0.push((
            LIB,
            STEP,
            Id(80009),
            Err(CodecError { code: CodecErrorCode::MalformedNode, at: ErrorAt::Id(Id(80009)), detail: "pos".into() }),
        ));
        match rule_base(&view, &codec, goal_reach()) {
            Err(CollectFailure::Error(ReasonError::Engine(m))) => {
                assert!(m.starts_with("malformed-node at "), "{m}");
                assert!(m.contains(&format!("{:?}", Id(80009))), "{m}");
            }
            other => panic!("{other:?}"),
        }
    }

    /// Heads are read before decoding: a clause that does not decode but whose
    /// head Calls `of`, a collected predicate from another home, or a predicate
    /// the goal does not reach is left out (with its note) and fails nothing.
    #[test]
    fn clauses_of_other_heads_are_never_decoded() {
        let (mut view, mut codec) = fixture();
        let bad = |x: u128| Err(CodecError { code: CodecErrorCode::MalformedNode, at: ErrorAt::Id(Id(x)), detail: "head".into() });
        for (x, h, p) in [(80010, LIB, builtin::OF), (80011, L2, REACH), (80012, LIB, OTHER)] {
            view.0.push(el(Id(x), h, Q_CLAUSE));
            codec.0.push((h, p, Id(x), bad(x)));
        }
        let rb = rule_base(&view, &codec, goal_reach()).unwrap();
        assert_eq!(rb.clauses.len(), 3);
        assert!(rb.foreign.contains(&Skipped { home: L2, pred: REACH, clause: Id(80011) }));
        assert!(rb.typing.contains(&Skipped { home: LIB, pred: builtin::OF, clause: Id(80010) }));
        let notes = super::super::route::notes(&rb);
        assert!(notes.contains(&super::super::Note::TypingClauseIgnored { home: LIB, clause: Id(80010) }));
    }

    #[test]
    fn a_store_fault_is_not_an_error() {
        struct Faulty;
        impl Stats for Faulty {
            fn versions(&self) -> u64 {
                0
            }
            fn estimate(&self, _: &ScanPattern) -> u64 {
                0
            }
            fn distinct(&self, _: IndexKey) -> u64 {
                1
            }
        }
        impl ReadView for Faulty {
            fn as_of(&self) -> AsOf {
                AsOf::Tx(0)
            }
            fn get(&self, _: Id) -> Result<Option<Element>, StoreError> {
                Err(StoreError::Poisoned)
            }
            fn scan<'a>(&'a self, _: &ScanPattern) -> Scan<'a> {
                Box::new(std::iter::once(Err(StoreError::Poisoned)))
            }
        }
        let (_, codec) = fixture();
        assert_eq!(rule_base(&Faulty, &codec, goal_reach()), Err(CollectFailure::Failed(StoreError::Poisoned)));
    }

    #[test]
    fn non_predicates_are_not_collected() {
        let (view, codec) = fixture();
        // a Call of an element that is not a `q:Pred` (here: no element at all) reads nothing
        let rb = rule_base(&view, &codec, cl(Id(0), vec![], vec![call(Id(99999), vec![])])).unwrap();
        assert!(rb.clauses.is_empty() && rb.foreign.is_empty() && rb.typing.is_empty());
        let rb = RuleBase::from_clauses(goal_reach(), vec![RClause { home: LIB, clause: reach1() }]);
        assert_eq!(rb.program().len(), 1);
    }

    #[test]
    fn supplied_clauses_join_the_rule_base() {
        let (view, codec) = fixture();
        // an unstored predicate, defined only by supplied clauses, that Calls a stored one
        let entry = Id(70001);
        let goal = cl(Id(0), vec![v(0)], vec![call(entry, vec![v(0)])]);
        let e1 = cl(entry, vec![v(0)], vec![call(REACH, vec![Term::Const(ALICE), v(0)])]);
        let extra_reach = cl(REACH, vec![v(0), v(1)], vec![]);
        let supplied = vec![
            RClause { home: LIB, clause: e1.clone() },
            // homed with its stored predicate: collected after the stored clauses
            RClause { home: LIB, clause: extra_reach.clone() },
            // homed elsewhere: foreign
            RClause { home: L2, clause: extra_reach.clone() },
            // `of`-headed in a home the rule base reads: a typing note
            RClause { home: LIB, clause: cl(builtin::OF, vec![v(0), v(1), v(2)], vec![]) },
        ];
        let rb = rule_base_with(&view, &codec, goal.clone(), &supplied).unwrap();
        let preds: Vec<Id> = rb.clauses.iter().map(|c| c.clause.pred).collect();
        assert_eq!(preds, vec![entry, REACH, REACH, REACH, STEP]);
        assert_eq!(rb.clauses[0], RClause { home: LIB, clause: e1 });
        assert_eq!(rb.clauses[3], RClause { home: LIB, clause: extra_reach });
        assert!(rb.foreign.contains(&Skipped { home: L2, pred: REACH, clause: SUPPLIED }));
        assert!(rb.foreign.contains(&Skipped { home: L2, pred: REACH, clause: Id(80003) }));
        assert!(rb.typing.contains(&Skipped { home: LIB, pred: builtin::OF, clause: SUPPLIED }));
        assert!(rb.clauses.iter().all(|c| c.clause.pred != builtin::OF));
        // no supplied clauses: the plain rule base
        assert_eq!(rule_base_with(&view, &codec, goal_reach(), &[]).unwrap(), rule_base(&view, &codec, goal_reach()).unwrap());
        // an unreached supplied clause is not collected
        let rb = rule_base_with(&view, &codec, goal_reach(), &supplied[..1]).unwrap();
        assert!(rb.clauses.iter().all(|c| c.clause.pred != entry));
    }

    use std::cell::RefCell;

    // the tests below kill the mutants of the first `metastrudel-core` run (add-reasoning 5.4)
    fn step_of(p: Id) -> Clause {
        cl(p, vec![], vec![])
    }

    // kills `from_clauses` without the goal
    #[test]
    fn from_clauses_keeps_the_goal() {
        let g = goal_reach();
        let rb = RuleBase::from_clauses(g.clone(), vec![]);
        assert_eq!(rb.goal, g);
    }

    // kills `observe` without `valid` or `tx`: a version is read as live whatever its intervals
    #[test]
    fn observe_opens_both_intervals() {
        let closed = Interval { start: 5, end: Some(9) };
        let e = Element { valid: closed, tx: closed, ..el(Id(80100), LIB, Q_CLAUSE) };
        let o = observe(e.clone());
        let open = Interval { start: 0, end: None };
        assert_eq!((o.valid, o.tx), (open, open));
        assert_eq!((o.id, o.home, o.ty), (e.id, e.home, e.ty));
    }

    // kills the guard `e.ty == Q_PRED` → true, and `rc.clause.pred == p` → `!=` in the supplied lookup:
    // a supplied clause is homed where it was supplied
    #[test]
    fn a_supplied_clause_keeps_its_home() {
        let codec = TableCodec(vec![]);
        // REACH is an Element of another type in another home: not a stored predicate
        let view = ListView(vec![el(REACH, L2, Id(70405))]);
        let supplied = [RClause { home: LIB, clause: reach1() }];
        let rb = rule_base_with(&view, &codec, goal_reach(), &supplied).unwrap();
        assert_eq!(rb.clauses.len(), 1);
        assert_eq!((rb.clauses[0].home, rb.clauses[0].clause.pred), (LIB, REACH));
        // the first supplied clause is of another predicate and another home
        let supplied = [RClause { home: L2, clause: step_of(STEP) }, RClause { home: LIB, clause: reach1() }];
        let rb = rule_base_with(&ListView(vec![]), &codec, goal_reach(), &supplied).unwrap();
        assert_eq!(rb.clauses.iter().map(|c| (c.home, c.clause.pred)).collect::<Vec<_>>(), vec![(LIB, REACH)]);
        assert!(rb.foreign.is_empty());
    }

    // kills the foreign filter `&&` → `||`: only a clause of the same predicate in another home is foreign
    #[test]
    fn only_a_supplied_clause_of_the_same_predicate_is_foreign() {
        let codec = TableCodec(vec![]);
        let view = ListView(vec![]);
        let supplied = [
            RClause { home: LIB, clause: reach1() },
            RClause { home: L2, clause: step_of(OTHER) },
            RClause { home: L2, clause: reach2() },
        ];
        let rb = rule_base_with(&view, &codec, goal_reach(), &supplied).unwrap();
        assert_eq!(rb.foreign, vec![Skipped { home: L2, pred: REACH, clause: SUPPLIED }]);
    }

    // kills the typing filter `&&` → `||` and `==` → `!=`: a supplied `of` clause in a home the rule base reads
    #[test]
    fn only_a_supplied_of_clause_in_a_read_home_is_typing() {
        let codec = TableCodec(vec![]);
        let of_c = || cl(builtin::OF, vec![v(0), v(1), v(2)], vec![]);
        let supplied = [
            RClause { home: LIB, clause: reach1() },
            RClause { home: LIB, clause: reach2() },
            RClause { home: LIB, clause: of_c() },
            RClause { home: L2, clause: of_c() },
        ];
        let rb = rule_base_with(&ListView(vec![]), &codec, goal_reach(), &supplied).unwrap();
        assert_eq!(rb.typing, vec![Skipped { home: LIB, pred: builtin::OF, clause: SUPPLIED }]);
        assert!(rb.clauses.iter().all(|c| c.clause.pred != builtin::OF));
    }

    /// A codec that records the homes whose clause heads it is asked for.
    struct Recording(TableCodec, RefCell<Vec<Id>>);

    impl Codec for Recording {
        fn parse(&self, a: &str, b: &[crate::query::NameEntry], c: Id) -> Result<(crate::query::Program, Vec<crate::query::Local>, crate::query::Hints), CodecFailure> {
            self.0.parse(a, b, c)
        }
        fn print(&self, a: &crate::query::Program, b: &[crate::query::NameEntry], c: Id, d: &[crate::query::Local], e: &[Option<String>]) -> Result<String, CodecFailure> {
            self.0.print(a, b, c, d, e)
        }
        fn encode(&self, a: Id, b: &crate::query::Program, c: &[crate::query::Local]) -> Result<Vec<crate::types::NewElement>, CodecFailure> {
            self.0.encode(a, b, c)
        }
        fn decode(&self, a: &crate::query::QueryGraph) -> Result<(crate::query::Program, Vec<crate::query::Local>), CodecFailure> {
            self.0.decode(a)
        }
        fn clauses_of(&self, home: Id, pred: Id, elements: &[Element]) -> Result<Vec<Clause>, CodecFailure> {
            self.0.clauses_of(home, pred, elements)
        }
        fn clause_heads(&self, home: Id, elements: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure> {
            self.1.borrow_mut().push(home);
            self.0.clause_heads(home, elements)
        }
        fn retract_program(&self, a: Id, b: Id, c: &[Element]) -> Result<crate::kernel::Delta, CodecFailure> {
            self.0.retract_program(a, b, c)
        }
    }

    // kills the clause-home scan without its `ty`: only a home holding a `q:Clause` is read for foreign heads
    #[test]
    fn only_homes_with_clauses_are_read_for_foreign_heads() {
        let (mut view, codec) = fixture();
        let quiet = Id(70500);
        view.0.push(el(Id(80020), quiet, Id(70406)));
        let rec = Recording(codec, RefCell::new(vec![]));
        rule_base(&view, &rec, goal_reach()).unwrap();
        let seen = rec.1.borrow();
        assert!(!seen.is_empty() && seen.iter().all(|h| *h == LIB || *h == L2), "{seen:?}");
    }
}
