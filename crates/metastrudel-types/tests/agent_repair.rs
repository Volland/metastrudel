//! End-to-end tests of closed-context schema introspection, JSON Schema export,
//! zero-commit `dry_run_view`, and actionable `RepairDiagnostic` feedback over
//! the multi-agent `TeamMemory<Agent>` scenario from `docs/paper/agent-memory/`.

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{
    self, commit_graph, dry_run_view, live_set, Op, Present, Rule, RuleId, TypingRuleId,
};
use metastrudel_core::prelude as p;
use metastrudel_core::store::{CommitError, IndexKey, ReadView, Scan, Stats, StoreError};
use metastrudel_core::{AsOf, Dec, Element, Id, NewElement, ScanPattern, Term, Value};
use metastrudel_types::repair::{
    diagnose, diagnostics_to_json, format_diagnostics_prompt, SuggestedAction,
};
use metastrudel_types::schema::{inspect_context_schema, NameMap};
use metastrudel_types::sig::Ps;
use metastrudel_types::FastChecker;

struct SliceView(Vec<Element>);

impl Stats for SliceView {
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

impl ReadView for SliceView {
    fn as_of(&self) -> AsOf {
        AsOf::Tx(500)
    }
    fn get(&self, id: Id) -> Result<Option<Element>, StoreError> {
        Ok(self.0.iter().find(|e| e.id == id).cloned())
    }
    fn scan<'a>(&'a self, pat: &ScanPattern) -> Scan<'a> {
        let v = Present::new(self.0.clone());
        let rows: Vec<Element> = self
            .0
            .iter()
            .filter(|e| kernel::matches(&v, pat, e))
            .cloned()
            .collect();
        Box::new(rows.into_iter().map(Ok))
    }
}

fn atom(id: Id, home: Id, ty: Id) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: None,
        valid: None,
    })
}

fn link(id: Id, home: Id, ty: Id, subj: Id, obj: Term) -> Op {
    Op::Assert(NewElement {
        id,
        home,
        ty,
        link: Some((subj, obj)),
        valid: None,
    })
}

struct TeamFixture {
    graph: Vec<Element>,
    names: NameMap,
    sig: Id,
    person: Id,
    bot: Id,
    task: Id,
    agent: Id,
    assignee: Id,
    status: Id,
    confidence: Id,
    claimed_by: Id,
    status_ty: Id,
    confidence_ty: Id,
    humans: Id,
    planner: Id,
    alice: Id,
    planner_bot: Id,
    coder_bot: Id,
    t1: Id,
    t2: Id,
    t3: Id,
    a1: Id,
    a1_conf: Id,
    next_id: u128,
}

impl TeamFixture {
    fn new() -> Self {
        let mut next = 80_000u128;
        let mut names = NameMap::with_builtins();
        let mut mk = |label: &str| {
            next += 1;
            let id = Id(next);
            names.insert(id, label);
            id
        };

        let sig = mk("TeamMemory");
        let person = mk("Person");
        let bot = mk("Bot");
        let task = mk("Task");
        let agent = mk("Agent");
        let assignee = mk("assignee");
        let status = mk("status");
        let confidence = mk("confidence");
        let claimed_by = mk("claimed_by");
        let status_ty = mk("Status");
        let confidence_ty = mk("Confidence");
        let team = mk("team");
        let humans = mk("humans");
        let planner = mk("planner");
        let alice = mk("alice");
        let planner_bot = mk("planner_bot");
        let coder_bot = mk("coder_bot");
        let t1 = mk("t1");
        let t2 = mk("t2");
        let t3 = mk("t3");

        let mut delta = vec![
            atom(sig, p::ROOT, p::SIGNATURE),
            atom(person, sig, p::TYPE),
            atom(bot, sig, p::TYPE),
            atom(task, sig, p::TYPE),
            atom(agent, sig, p::PARAMETER),
            atom(status_ty, sig, p::TYPE),
            link(
                mk("Status refines Str"),
                sig,
                p::REFINES,
                status_ty,
                Term::Ref(Id(24)),
            ),
            link(
                mk("Status one_of open"),
                sig,
                p::ONE_OF,
                status_ty,
                Term::Val(Value::str("open")),
            ),
            link(
                mk("Status one_of doing"),
                sig,
                p::ONE_OF,
                status_ty,
                Term::Val(Value::str("doing")),
            ),
            link(
                mk("Status one_of done"),
                sig,
                p::ONE_OF,
                status_ty,
                Term::Val(Value::str("done")),
            ),
            atom(confidence_ty, sig, p::TYPE),
            link(
                mk("Confidence refines Dec"),
                sig,
                p::REFINES,
                confidence_ty,
                Term::Ref(Id(23)),
            ),
            link(
                mk("Confidence >= 0"),
                sig,
                p::MIN_VALUE,
                confidence_ty,
                Term::Val(Value::Dec(Dec::new(0, 0))),
            ),
            link(
                mk("Confidence <= 1"),
                sig,
                p::MAX_VALUE,
                confidence_ty,
                Term::Val(Value::Dec(Dec::new(1, 0))),
            ),
            atom(assignee, sig, p::ROLE),
            link(
                mk("assignee domain Task"),
                sig,
                p::DOMAIN,
                assignee,
                Term::Ref(task),
            ),
            link(
                mk("assignee range Agent"),
                sig,
                p::RANGE,
                assignee,
                Term::Ref(agent),
            ),
            link(
                mk("assignee card 0..1"),
                sig,
                p::CARD,
                assignee,
                Term::Val(Value::str("0..1")),
            ),
            atom(status, sig, p::ATTRIBUTE),
            link(
                mk("status domain Task"),
                sig,
                p::DOMAIN,
                status,
                Term::Ref(task),
            ),
            link(
                mk("status range Status"),
                sig,
                p::RANGE,
                status,
                Term::Ref(status_ty),
            ),
            link(
                mk("status card 0..1"),
                sig,
                p::CARD,
                status,
                Term::Val(Value::str("0..1")),
            ),
            atom(confidence, sig, p::ATTRIBUTE),
            link(
                mk("confidence domain assignee"),
                sig,
                p::DOMAIN,
                confidence,
                Term::Ref(assignee),
            ),
            link(
                mk("confidence range Confidence"),
                sig,
                p::RANGE,
                confidence,
                Term::Ref(confidence_ty),
            ),
            link(
                mk("confidence card 0..1"),
                sig,
                p::CARD,
                confidence,
                Term::Val(Value::str("0..1")),
            ),
            atom(claimed_by, sig, p::ROLE),
            link(
                mk("claimed_by domain assignee"),
                sig,
                p::DOMAIN,
                claimed_by,
                Term::Ref(assignee),
            ),
            link(
                mk("claimed_by range Agent"),
                sig,
                p::RANGE,
                claimed_by,
                Term::Ref(agent),
            ),
        ];

        let (g1, _) = commit_graph(blake3, &metastrudel_core::vocab::base(), &delta, 100).unwrap();

        let c_humans = mk("humans conforms_to TeamMemory");
        let c_planner = mk("planner conforms_to TeamMemory");
        delta = vec![
            atom(team, p::ROOT, p::CONTEXT),
            atom(alice, team, person),
            atom(planner_bot, team, bot),
            atom(coder_bot, team, bot),
            atom(t1, team, task),
            atom(t2, team, task),
            atom(t3, team, task),
            atom(humans, p::ROOT, p::CONTEXT),
            link(c_humans, humans, p::CONFORMS_TO, humans, Term::Ref(sig)),
            link(
                mk("humans: Agent := Person"),
                humans,
                agent,
                c_humans,
                Term::Ref(person),
            ),
            atom(planner, p::ROOT, p::CONTEXT),
            link(c_planner, planner, p::CONFORMS_TO, planner, Term::Ref(sig)),
            link(
                mk("planner: Agent := Bot"),
                planner,
                agent,
                c_planner,
                Term::Ref(bot),
            ),
        ];
        let (g2, _) = commit_graph(blake3, &g1, &delta, 200).unwrap();

        let a1 = mk("planner: assignee t1 coder_bot");
        let a1_conf = mk("planner: confidence(a1) 0.9");
        let a1_src = mk("planner: claimed_by(a1) planner_bot");
        delta = vec![
            link(a1, planner, assignee, t1, Term::Ref(coder_bot)),
            link(
                a1_conf,
                planner,
                confidence,
                a1,
                Term::Val(Value::Dec(Dec::new(9, 1))),
            ),
            link(a1_src, planner, claimed_by, a1, Term::Ref(planner_bot)),
            link(
                mk("planner: status t1 doing"),
                planner,
                status,
                t1,
                Term::Val(Value::str("doing")),
            ),
        ];
        let (g3, _) = commit_graph(blake3, &g2, &delta, 300).unwrap();

        TeamFixture {
            graph: g3,
            names,
            sig,
            person,
            bot,
            task,
            agent,
            assignee,
            status,
            confidence,
            claimed_by,
            status_ty,
            confidence_ty,
            humans,
            planner,
            alice,
            planner_bot,
            coder_bot,
            t1,
            t2,
            t3,
            a1,
            a1_conf,
            next_id: next,
        }
    }

    fn fresh(&mut self, label: &str) -> Id {
        self.next_id += 1;
        let id = Id(self.next_id);
        self.names.insert(id, label);
        id
    }

    fn live_view(&self) -> SliceView {
        SliceView(live_set(&self.graph))
    }
}

#[test]
fn context_schema_resolves_parameters_and_exports_json_schema() {
    let f = TeamFixture::new();
    let present = Present::new(live_set(&f.graph));
    let ps = Ps::new(&present);

    let planner_schema = inspect_context_schema(&ps, f.planner, &f.names).expect("closed");
    let humans_schema = inspect_context_schema(&ps, f.humans, &f.names).expect("closed");

    // Same Signature, different resolved Parameter bindings
    assert_eq!(
        planner_schema.signatures,
        vec![(f.sig, "TeamMemory".into())]
    );
    assert_eq!(
        planner_schema.bindings,
        vec![(f.agent, "Agent".into(), f.bot, "Bot".into())]
    );
    assert_eq!(
        humans_schema.bindings,
        vec![(f.agent, "Agent".into(), f.person, "Person".into())]
    );

    let assignee_p = planner_schema
        .links
        .iter()
        .find(|l| l.id == f.assignee)
        .expect("assignee");
    assert_eq!(assignee_p.card, Some((0, Some(1))));
    assert_eq!(assignee_p.ranges[0].resolved_type, f.bot);
    assert!(assignee_p.ranges[0].is_parameter);

    let json = planner_schema.to_json_schema();
    assert!(
        json.contains("\"https://json-schema.org/draft/2020-12/schema\""),
        "{json}"
    );
    assert!(
        json.contains("\"enum\": [\"doing\", \"done\", \"open\"]"),
        "{json}"
    );
    assert!(json.contains("\"minimum\": 0"), "{json}");
    assert!(json.contains("\"maximum\": 1"), "{json}");
    assert!(json.contains("Agent (bound to Bot in planner)"), "{json}");

    let prompt = planner_schema.to_prompt_summary();
    assert!(prompt.contains("Agent := Bot"), "{prompt}");
    assert!(
        prompt.contains("assignee: Task -> Agent (bound to Bot in planner) (card 0..1)"),
        "{prompt}"
    );
}

#[test]
fn repair_diagnostics_cover_all_agent_failure_classes_and_enable_one_shot_card_repair() {
    let mut f = TeamFixture::new();
    let checker = FastChecker::without_cache();
    let view = f.live_view();
    let pre = Present::new(live_set(&f.graph));

    // 1. Range error with Parameter binding: assignee t2 -> alice in planner (Agent := Bot)
    let bad_alice = f.fresh("bad: planner assignee t2 alice");
    let d_alice = vec![link(
        bad_alice,
        f.planner,
        f.assignee,
        f.t2,
        Term::Ref(f.alice),
    )];
    let vs = match dry_run_view(&view, blake3, &d_alice, 400, &checker) {
        Err(CommitError::Violations(vs)) => vs,
        other => panic!("expected violations, got {other:?}"),
    };
    let diags = diagnose(&pre, &d_alice, &vs, &f.names);
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].rule, Rule::Typing(TypingRuleId::Range));
    assert!(
        diags[0].summary.contains("Agent (bound to Bot in planner)"),
        "{}",
        diags[0].summary
    );
    assert!(
        diags[0].summary.contains("alice (declared type Person)"),
        "{}",
        diags[0].summary
    );

    // 2. Refined enum error: status t2 = "finished"
    let bad_status = f.fresh("bad: status t2 finished");
    let d_status = vec![link(
        bad_status,
        f.planner,
        f.status,
        f.t2,
        Term::Val(Value::str("finished")),
    )];
    let vs = match dry_run_view(&view, blake3, &d_status, 400, &checker) {
        Err(CommitError::Violations(vs)) => vs,
        other => panic!("expected violations, got {other:?}"),
    };
    let diags = diagnose(&pre, &d_status, &vs, &f.names);
    assert!(
        diags[0].expected.as_deref().unwrap().contains("one_of:"),
        "{:?}",
        diags[0]
    );
    assert!(
        diags[0].expected.as_deref().unwrap().contains("\"done\""),
        "{:?}",
        diags[0]
    );

    // 3. Refined numeric range error: confidence(a1) = 1.7
    let bad_conf = f.fresh("bad: confidence(a1) 1.7");
    let d_conf = vec![
        Op::Retract(f.a1_conf),
        link(
            bad_conf,
            f.planner,
            f.confidence,
            f.a1,
            Term::Val(Value::Dec(Dec::new(17, 1))),
        ),
    ];
    let vs = match dry_run_view(&view, blake3, &d_conf, 400, &checker) {
        Err(CommitError::Violations(vs)) => vs,
        other => panic!("expected violations, got {other:?}"),
    };
    let diags = diagnose(&pre, &d_conf, &vs, &f.names);
    assert!(
        diags[0]
            .expected
            .as_deref()
            .unwrap()
            .contains("min_value: 0"),
        "{:?}",
        diags[0]
    );
    assert!(
        diags[0]
            .expected
            .as_deref()
            .unwrap()
            .contains("max_value: 1"),
        "{:?}",
        diags[0]
    );

    // 4. Domain error: confidence attached to Task t2 instead of an assignee link
    let bad_dom = f.fresh("bad: confidence(t2) 0.5");
    let d_dom = vec![link(
        bad_dom,
        f.planner,
        f.confidence,
        f.t2,
        Term::Val(Value::Dec(Dec::new(5, 1))),
    )];
    let vs = match dry_run_view(&view, blake3, &d_dom, 400, &checker) {
        Err(CommitError::Violations(vs)) => vs,
        other => panic!("expected violations, got {other:?}"),
    };
    let diags = diagnose(&pre, &d_dom, &vs, &f.names);
    assert_eq!(diags[0].rule, Rule::Typing(TypingRuleId::Domain));
    assert!(matches!(
        diags[0].suggestions.first(),
        Some(SuggestedAction::ChangeSubject { .. })
    ));

    // 5. Dangling reference: assignee t2 -> ghost
    let ghost = Id(999_999);
    let bad_ghost = f.fresh("bad: assignee t2 ghost");
    let d_ghost = vec![link(
        bad_ghost,
        f.planner,
        f.assignee,
        f.t2,
        Term::Ref(ghost),
    )];
    let vs = match dry_run_view(&view, blake3, &d_ghost, 400, &checker) {
        Err(CommitError::Violations(vs)) => vs,
        other => panic!("expected violations, got {other:?}"),
    };
    let diags = diagnose(&pre, &d_ghost, &vs, &f.names);
    assert_eq!(diags[0].rule, Rule::Kernel(RuleId::DanglingRef));
    assert!(matches!(
        diags[0].suggestions.first(),
        Some(SuggestedAction::ResolveOrCreateEntity { missing_ids, .. }) if missing_ids == &vec![ghost]
    ));

    // 6. Cardinality contradiction: second assignee for t1 in planner -> repair in 1 shot!
    let revised = f.fresh("planner: assignee t1 planner_bot");
    let d_dup = vec![link(
        revised,
        f.planner,
        f.assignee,
        f.t1,
        Term::Ref(f.planner_bot),
    )];
    let vs = match dry_run_view(&view, blake3, &d_dup, 400, &checker) {
        Err(CommitError::Violations(vs)) => vs,
        other => panic!("expected violations, got {other:?}"),
    };
    let diags = diagnose(&pre, &d_dup, &vs, &f.names);
    assert_eq!(diags[0].rule, Rule::Typing(TypingRuleId::Card));
    assert_eq!(
        diags[0].conflicts.len(),
        2,
        "must list both existing and proposed links"
    );
    let retract_ids = match diags[0].suggestions.first() {
        Some(SuggestedAction::RetractAndReplace { retract_ids, .. }) => retract_ids.clone(),
        other => panic!("expected RetractAndReplace, got {other:?}"),
    };
    assert_eq!(retract_ids, vec![f.a1]);

    // Apply the suggested repair atomically via dry_run_view -> succeeds with 0 mutations!
    let mut repaired = Vec::new();
    for id in retract_ids {
        repaired.push(Op::Retract(id));
    }
    repaired.push(link(
        revised,
        f.planner,
        f.assignee,
        f.t1,
        Term::Ref(f.planner_bot),
    ));
    let preview =
        dry_run_view(&view, blake3, &repaired, 400, &checker).expect("repaired delta passes");
    assert_eq!(preview.result().asserted, vec![revised]);
    // Cascade retracted a1 + its confidence + its claimed_by (3 elements)
    assert_eq!(preview.result().retracted.len(), 3);
    // Original live view still has a1 untouched!
    assert!(view.get(f.a1).unwrap().is_some());
    assert!(preview.view().get(f.a1).unwrap().is_none());
    assert!(preview.view().get(revised).unwrap().is_some());

    // Formatting sanity checks (prompt text + valid-shaped JSON)
    let prompt_txt = format_diagnostics_prompt(&diags);
    assert!(prompt_txt.contains("WRITE REJECTED"), "{prompt_txt}");
    assert!(prompt_txt.contains("RETRACT"), "{prompt_txt}");
    let json_txt = diagnostics_to_json(&diags);
    assert!(
        json_txt.contains("\"action\": \"retract_and_replace\""),
        "{json_txt}"
    );

    // 7. Zero-commit consistent what-if hypothesis via dry_run_view
    let whatif = f.fresh("whatif");
    let c_whatif = f.fresh("whatif conforms_to TeamMemory");
    let b_whatif = f.fresh("whatif: Agent := Bot");
    let m_whatif = f.fresh("whatif has member a1");
    let w3 = f.fresh("whatif: assignee t3 coder_bot");
    let w3_claim = f.fresh("whatif: claimed_by(w3) planner_bot");
    let d_whatif = vec![
        atom(whatif, p::ROOT, p::CONTEXT),
        link(c_whatif, whatif, p::CONFORMS_TO, whatif, Term::Ref(f.sig)),
        link(b_whatif, whatif, f.agent, c_whatif, Term::Ref(f.bot)),
        link(m_whatif, whatif, p::MEMBERSHIP, whatif, Term::Ref(f.a1)),
        link(w3, whatif, f.assignee, f.t3, Term::Ref(f.coder_bot)),
        link(w3_claim, whatif, f.claimed_by, w3, Term::Ref(f.planner_bot)),
    ];
    let hyp = dry_run_view(&view, blake3, &d_whatif, 400, &checker).expect("consistent whatif");
    assert!(hyp.view().get(w3).unwrap().is_some());
    assert!(
        view.get(whatif).unwrap().is_none(),
        "dry_run_view must not persist whatif"
    );
    assert_eq!(f.names.label(f.task), "Task");
    assert_eq!(f.names.label(f.status_ty), "Status");
    assert_eq!(f.names.label(f.confidence_ty), "Confidence");
}
