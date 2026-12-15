//! Actionable [`RepairDiagnostic`] rendering for LLM agent write–reject–repair
//! loops.
//!
//! Turns raw kernel and FastChecker [`Violation`] values into structured,
//! human- and model-readable diagnostics:
//!
//! - Resolves Element ids via [`NameMap`] (prelude, `q:Name`, and app labels).
//! - Resolves Signature `Parameter` bindings inside the violated Context (e.g.
//!   `Agent` bound to `Bot` in `planner`).
//! - Surfaces value refinement constraints (`one_of`, `min_value`, `max_value`,
//!   `length`, `pattern`).
//! - For `card` and `member-card` violations, finds and returns the exact live
//!   conflicting Element ids so an agent can emit `[retract(old), assert(new)]`
//!   in a single retry.
//! - For `dangling-ref`, identifies the exact missing Element id(s).

use crate::schema::{format_card, format_term, json_fmt::Json, NameMap, ValueRefinement};
use crate::sig::{allowed, binding_of, conformances, descends, is_param, member_fast, Ps};
use metastrudel_core::kernel::{
    parse_card, Delta, Op, Present, Rule, RuleId, Source, TypingRuleId, Violation,
};
use metastrudel_core::{Element, Id, ReadView, ScanPattern, StoreError, Term};
use std::collections::{HashMap, HashSet};

/// Summary of one Link's endpoints.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LinkBrief {
    pub subject: Id,
    pub subject_name: Option<String>,
    pub object: Term,
    pub object_display: String,
}

/// Summary of an Element referenced by a diagnostic (either already live in the
/// store or proposed in the rejected delta).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ElementBrief {
    pub id: Id,
    pub name: Option<String>,
    pub declared_type: Option<Id>,
    pub declared_type_name: Option<String>,
    pub home: Option<Id>,
    pub home_name: Option<String>,
    pub link: Option<LinkBrief>,
    /// True when the Element came from the rejected delta rather than the store.
    pub from_delta: bool,
}

/// One live or proposed Element participating in a cardinality conflict.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ConflictBrief {
    pub id: Id,
    pub name: Option<String>,
    pub ty: Id,
    pub ty_name: String,
    pub home: Id,
    pub home_name: String,
    pub subject: Option<Id>,
    pub object_display: Option<String>,
    /// True if this Element already exists live in the store (so retracting it
    /// resolves the conflict).
    pub existing_in_store: bool,
}

/// Machine-readable repair hint for an agent retry loop.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SuggestedAction {
    /// Retract the listed existing live element(s) in the same delta to replace
    /// a conflicting belief without violating cardinality.
    RetractAndReplace {
        retract_ids: Vec<Id>,
        reason: String,
    },
    /// Resolve or create missing entity id(s) before referencing them.
    ResolveOrCreateEntity {
        missing_ids: Vec<Id>,
        reason: String,
    },
    /// Change the link's object to satisfy the expected range type/constraints.
    ChangeObject {
        link_id: Id,
        expected_type: String,
        constraints: Vec<String>,
    },
    /// Change the link's subject to an element satisfying the expected domain type.
    ChangeSubject { link_id: Id, expected_type: String },
    /// Move the write to another context or use an allowed member type.
    ChangeContextOrType {
        element_id: Id,
        allowed_types: Vec<String>,
    },
    /// Adjust the delta itself (e.g. remove a duplicate or forbidden operation).
    FixDelta { reason: String },
}

/// Enriched diagnostic for one [`Violation`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RepairDiagnostic {
    pub rule: Rule,
    pub source: Source,
    pub context: Option<Id>,
    pub context_name: Option<String>,
    pub primary: Option<ElementBrief>,
    pub rule_element: Option<ElementBrief>,
    pub summary: String,
    pub expected: Option<String>,
    pub actual: Option<String>,
    pub conflicts: Vec<ConflictBrief>,
    pub suggestions: Vec<SuggestedAction>,
}

/// Unified lookup over pre-delta live elements and proposed delta assertions.
struct DeltaView<'a> {
    pre: &'a Present,
    ps: Ps<'a>,
    asserted: HashMap<Id, Element>,
    retracted: HashSet<Id>,
}

impl<'a> DeltaView<'a> {
    fn new(pre: &'a Present, delta: &[Op]) -> DeltaView<'a> {
        let mut asserted = HashMap::new();
        let mut retracted = HashSet::new();
        for op in delta {
            match op {
                Op::Assert(ne) => {
                    asserted.insert(
                        ne.id,
                        Element {
                            id: ne.id,
                            home: ne.home,
                            ty: ne.ty,
                            link: ne.link.clone(),
                            valid: ne.valid.unwrap_or(metastrudel_core::Interval::ALWAYS),
                            tx: metastrudel_core::Interval::ALWAYS,
                        },
                    );
                }
                Op::Retract(id) => {
                    retracted.insert(*id);
                }
            }
        }
        DeltaView {
            pre,
            ps: Ps::new(pre),
            asserted,
            retracted,
        }
    }

    fn find(&self, id: Id) -> Option<(&Element, bool)> {
        if let Some(e) = self.asserted.get(&id) {
            Some((e, true))
        } else {
            self.pre.find(id).map(|e| (e, false))
        }
    }

    fn exists(&self, id: Id) -> bool {
        self.asserted.contains_key(&id)
            || (self.pre.find(id).is_some() && !self.retracted.contains(&id))
    }

    fn brief(&self, id: Id, names: &NameMap) -> ElementBrief {
        match self.find(id) {
            Some((e, from_delta)) => ElementBrief {
                id,
                name: names.get(id).map(str::to_string),
                declared_type: Some(e.ty),
                declared_type_name: Some(names.label(e.ty)),
                home: Some(e.home),
                home_name: Some(names.label(e.home)),
                link: e.link.as_ref().map(|(subj, obj)| LinkBrief {
                    subject: *subj,
                    subject_name: names.get(*subj).map(str::to_string),
                    object: obj.clone(),
                    object_display: format_term(obj, names),
                }),
                from_delta,
            },
            None => ElementBrief {
                id,
                name: names.get(id).map(str::to_string),
                declared_type: None,
                declared_type_name: None,
                home: None,
                home_name: None,
                link: None,
                from_delta: false,
            },
        }
    }

    /// Resolve a Signature type (which may be a Parameter) in `ctx`, returning
    /// `(resolved_type_id, human_description, refinement_constraints)`.
    fn resolve_target(
        &self,
        ctx: Option<Id>,
        raw_ty: Id,
        names: &NameMap,
    ) -> (Id, String, Vec<String>) {
        let mut resolved = raw_ty;
        let mut is_bound_param = false;
        if let Some(m) = ctx {
            if is_param(&self.ps, raw_ty) {
                for &(c, _) in conformances(&self.ps, m).iter() {
                    if let Some(bound) = binding_of(&self.ps, c, raw_ty) {
                        resolved = bound;
                        is_bound_param = true;
                        break;
                    }
                }
            }
        }
        if let Some(vr) = ValueRefinement::inspect(&self.ps, resolved, names) {
            let desc = vr.describe();
            let cs = vr.constraint_list();
            return (resolved, desc, cs);
        }
        let desc = if is_bound_param {
            let ctx_lbl = ctx.map(|m| names.label(m)).unwrap_or_default();
            format!(
                "{} (bound to {} in {})",
                names.label(raw_ty),
                names.label(resolved),
                ctx_lbl
            )
        } else {
            names.label(resolved)
        };
        (resolved, desc, Vec::new())
    }

    /// Find all live (unretracted) and proposed links in `ctx` with subject `subj`
    /// whose declared type descends from `lt`.
    fn conflicting_links(&self, ctx: Id, lt: Id, subj: Id, names: &NameMap) -> Vec<ConflictBrief> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();

        // 1. Existing live links in `pre` (not retracted in `delta`)
        for e in &self.pre.elems {
            if self.retracted.contains(&e.id) {
                continue;
            }
            if let Some((s, o)) = &e.link {
                if *s == subj
                    && descends(&self.ps, e.ty, lt)
                    && member_fast(&self.ps, ctx, e.id)
                    && seen.insert(e.id)
                {
                    out.push(ConflictBrief {
                        id: e.id,
                        name: names.get(e.id).map(str::to_string),
                        ty: e.ty,
                        ty_name: names.label(e.ty),
                        home: e.home,
                        home_name: names.label(e.home),
                        subject: Some(*s),
                        object_display: Some(format_term(o, names)),
                        existing_in_store: true,
                    });
                }
            }
        }

        // 2. Also include pre-existing links adopted into `ctx` via Membership in `delta`
        let adopted: HashSet<Id> = self
            .asserted
            .values()
            .filter_map(|e| match &e.link {
                Some((s, Term::Ref(obj))) if *s == ctx && self.pre.is_membership_type(e.ty) => {
                    Some(*obj)
                }
                _ => None,
            })
            .collect();
        for &aid in &adopted {
            if self.retracted.contains(&aid) || !seen.insert(aid) {
                continue;
            }
            if let Some((e, from_delta)) = self.find(aid) {
                if let Some((s, o)) = &e.link {
                    if *s == subj && (e.ty == lt || descends(&self.ps, e.ty, lt)) {
                        out.push(ConflictBrief {
                            id: e.id,
                            name: names.get(e.id).map(str::to_string),
                            ty: e.ty,
                            ty_name: names.label(e.ty),
                            home: e.home,
                            home_name: names.label(e.home),
                            subject: Some(*s),
                            object_display: Some(format_term(o, names)),
                            existing_in_store: !from_delta,
                        });
                    }
                }
            }
        }

        // 3. Proposed new links in `delta` homed in `ctx`
        let mut proposed: Vec<&Element> = self.asserted.values().collect();
        proposed.sort_by_key(|e| e.id);
        for e in proposed {
            if let Some((s, o)) = &e.link {
                if e.home == ctx
                    && *s == subj
                    && (e.ty == lt || descends(&self.ps, e.ty, lt))
                    && seen.insert(e.id)
                {
                    out.push(ConflictBrief {
                        id: e.id,
                        name: names.get(e.id).map(str::to_string),
                        ty: e.ty,
                        ty_name: names.label(e.ty),
                        home: e.home,
                        home_name: names.label(e.home),
                        subject: Some(*s),
                        object_display: Some(format_term(o, names)),
                        existing_in_store: false,
                    });
                }
            }
        }

        out
    }
}

/// Produce rich [`RepairDiagnostic`] records for a rejected commit or dry run.
// @tg: implements:: [[decisions#Schema export and repair diagnostics stay in metastrudel-types]]
pub fn diagnose(
    pre: &Present,
    delta: &Delta,
    violations: &[Violation],
    names: &NameMap,
) -> Vec<RepairDiagnostic> {
    let dv = DeltaView::new(pre, delta);
    violations
        .iter()
        .map(|v| diagnose_one(&dv, v, names))
        .collect()
}

/// Convenience wrapper over any [`ReadView`].
pub fn diagnose_view(
    view: &dyn ReadView,
    delta: &Delta,
    violations: &[Violation],
    names: &NameMap,
) -> Result<Vec<RepairDiagnostic>, StoreError> {
    let mut elems = view.scan_all(&ScanPattern::default())?;
    elems.sort_by_key(|e| e.id);
    let pre = Present::new(elems);
    Ok(diagnose(&pre, delta, violations, names))
}

fn diagnose_one(dv: &DeltaView<'_>, v: &Violation, names: &NameMap) -> RepairDiagnostic {
    let primary_id = v.elements.first().copied();
    let rule_el_id = v.elements.get(1).copied();
    let primary = primary_id.map(|id| dv.brief(id, names));
    let rule_element = rule_el_id.map(|id| dv.brief(id, names));
    let context_name = v.context.map(|c| names.label(c));

    let mut diag = RepairDiagnostic {
        rule: v.rule,
        source: v.source.clone(),
        context: v.context,
        context_name: context_name.clone(),
        primary: primary.clone(),
        rule_element: rule_element.clone(),
        summary: String::new(),
        expected: None,
        actual: None,
        conflicts: Vec::new(),
        suggestions: Vec::new(),
    };

    match v.rule {
        Rule::Typing(TypingRuleId::Range) => {
            let link_id = primary_id.unwrap_or_default();
            let link_lbl = names.label(link_id);
            let ctx_lbl = context_name.clone().unwrap_or_else(|| "context".into());
            let rule_target = rule_el_id
                .and_then(|rid| dv.find(rid))
                .and_then(|(re, _)| re.object_ref());
            let (expected_desc, constraints) = match rule_target {
                Some(rt) => {
                    let (_, desc, cs) = dv.resolve_target(v.context, rt, names);
                    (desc, cs)
                }
                None => ("expected range type".into(), Vec::new()),
            };
            let actual_desc = match primary.as_ref().and_then(|b| b.link.as_ref()) {
                Some(lb) => match &lb.object {
                    Term::Ref(oid) => {
                        let oty = dv
                            .find(*oid)
                            .map(|(e, _)| names.label(e.ty))
                            .unwrap_or_else(|| "unknown".into());
                        format!("{} (declared type {})", names.label(*oid), oty)
                    }
                    Term::Val(val) => {
                        let pty = names.label(crate::typed::prim_type(val));
                        format!("{} ({})", lb.object_display, pty)
                    }
                },
                None => "unknown object".into(),
            };
            let lt_lbl = primary
                .as_ref()
                .and_then(|b| b.declared_type_name.as_deref())
                .unwrap_or("link");
            diag.summary = format!(
                "Link '{}' ({}) in context '{}' has object {}, which does not satisfy range {}.",
                link_lbl, lt_lbl, ctx_lbl, actual_desc, expected_desc
            );
            diag.expected = Some(expected_desc.clone());
            diag.actual = Some(actual_desc);
            diag.suggestions.push(SuggestedAction::ChangeObject {
                link_id,
                expected_type: expected_desc,
                constraints,
            });
        }

        Rule::Typing(TypingRuleId::Domain) => {
            let link_id = primary_id.unwrap_or_default();
            let link_lbl = names.label(link_id);
            let ctx_lbl = context_name.clone().unwrap_or_else(|| "context".into());
            let rule_target = rule_el_id
                .and_then(|rid| dv.find(rid))
                .and_then(|(re, _)| re.object_ref());
            let expected_desc = match rule_target {
                Some(rt) => dv.resolve_target(v.context, rt, names).1,
                None => "expected domain type".into(),
            };
            let actual_desc = match primary.as_ref().and_then(|b| b.link.as_ref()) {
                Some(lb) => {
                    let sty = dv
                        .find(lb.subject)
                        .map(|(e, _)| names.label(e.ty))
                        .unwrap_or_else(|| "unknown".into());
                    format!("{} (declared type {})", names.label(lb.subject), sty)
                }
                None => "unknown subject".into(),
            };
            let lt_lbl = primary
                .as_ref()
                .and_then(|b| b.declared_type_name.as_deref())
                .unwrap_or("link");
            diag.summary = format!(
                "Link '{}' ({}) in context '{}' has subject {}, which does not satisfy domain {}.",
                link_lbl, lt_lbl, ctx_lbl, actual_desc, expected_desc
            );
            diag.expected = Some(expected_desc.clone());
            diag.actual = Some(actual_desc);
            diag.suggestions.push(SuggestedAction::ChangeSubject {
                link_id,
                expected_type: expected_desc,
            });
        }

        Rule::Typing(TypingRuleId::Card) => {
            let subj_id = primary_id.unwrap_or_default();
            let subj_lbl = names.label(subj_id);
            let ctx_lbl = context_name.clone().unwrap_or_else(|| "context".into());
            let rule_el = rule_el_id.and_then(|rid| dv.find(rid)).map(|(e, _)| e);
            let lt_id = rule_el.and_then(|e| e.subject());
            let card_bounds = rule_el.and_then(|e| e.object()).and_then(|t| match t {
                Term::Val(val) => parse_card(val),
                Term::Ref(_) => None,
            });
            let lt_lbl = lt_id
                .map(|id| names.label(id))
                .unwrap_or_else(|| "link".into());
            let card_str = card_bounds
                .map(|(lo, hi)| format_card(lo, hi))
                .unwrap_or_else(|| "card".into());

            if let (Some(ctx), Some(lt)) = (v.context, lt_id) {
                diag.conflicts = dv.conflicting_links(ctx, lt, subj_id, names);
            }
            let count = diag.conflicts.len() as u128;
            diag.summary = format!(
                "Subject '{}' in context '{}' would have {} '{}' link(s), violating cardinality {}.",
                subj_lbl, ctx_lbl, count, lt_lbl, card_str
            );
            diag.expected = Some(format!("cardinality {} on '{}'", card_str, lt_lbl));
            diag.actual = Some(format!("{} '{}' link(s)", count, lt_lbl));

            let existing_ids: Vec<Id> = diag
                .conflicts
                .iter()
                .filter(|c| c.existing_in_store)
                .map(|c| c.id)
                .collect();
            let too_many = card_bounds.is_some_and(|(_, hi)| hi.is_some_and(|h| count > h));
            if too_many && !existing_ids.is_empty() {
                let desc_list: Vec<String> = diag
                    .conflicts
                    .iter()
                    .filter(|c| c.existing_in_store)
                    .map(|c| {
                        format!(
                            "{} (#{:x}: {} --{}--> {})",
                            c.name.as_deref().unwrap_or("link"),
                            c.id.0,
                            subj_lbl,
                            c.ty_name,
                            c.object_display.as_deref().unwrap_or("?")
                        )
                    })
                    .collect();
                diag.suggestions.push(SuggestedAction::RetractAndReplace {
                    retract_ids: existing_ids,
                    reason: format!(
                        "Retract existing link(s) [{}] in the same delta to replace the belief within card {}.",
                        desc_list.join(", "),
                        card_str
                    ),
                });
            } else if too_many {
                diag.suggestions.push(SuggestedAction::FixDelta {
                    reason: format!(
                        "The delta itself asserts too many '{}' links on '{}' for card {}; keep at most {}.",
                        lt_lbl,
                        subj_lbl,
                        card_str,
                        card_bounds.and_then(|(_, hi)| hi).unwrap_or(0)
                    ),
                });
            } else {
                diag.suggestions.push(SuggestedAction::FixDelta {
                    reason: format!(
                        "Assert at least {} '{}' link(s) on '{}' in '{}' to satisfy card {}.",
                        card_bounds.map(|(lo, _)| lo).unwrap_or(1),
                        lt_lbl,
                        subj_lbl,
                        ctx_lbl,
                        card_str
                    ),
                });
            }
        }

        Rule::Typing(TypingRuleId::AllowedType) => {
            let el_id = primary_id.unwrap_or_default();
            let el_lbl = names.label(el_id);
            let ctx_lbl = context_name.clone().unwrap_or_else(|| "context".into());
            let actual_ty = primary
                .as_ref()
                .and_then(|b| b.declared_type_name.clone())
                .unwrap_or_else(|| "unknown".into());
            let mut allowed_names: Vec<String> = Vec::new();
            if let Some(ctx) = v.context {
                for &(c, _) in conformances(&dv.ps, ctx).iter() {
                    for t in allowed(&dv.ps, ctx, c) {
                        let lbl = names.label(t);
                        if !allowed_names.contains(&lbl) {
                            allowed_names.push(lbl);
                        }
                    }
                }
            }
            diag.summary = format!(
                "Element '{}' (type {}) is not an allowed member type in closed context '{}'.",
                el_lbl, actual_ty, ctx_lbl
            );
            diag.expected = Some(format!("one of [{}]", allowed_names.join(", ")));
            diag.actual = Some(actual_ty);
            diag.suggestions.push(SuggestedAction::ChangeContextOrType {
                element_id: el_id,
                allowed_types: allowed_names,
            });
        }

        Rule::Typing(TypingRuleId::MemberCard) => {
            let ctx_lbl = context_name.clone().unwrap_or_else(|| "context".into());
            diag.summary = format!(
                "Closed context '{}' violates member cardinality rule '{}'.",
                ctx_lbl,
                rule_el_id
                    .map(|id| names.label(id))
                    .unwrap_or_else(|| "card".into())
            );
            diag.suggestions.push(SuggestedAction::FixDelta {
                reason: format!(
                    "Adjust the number of members in '{}' to satisfy the signature's member cardinality.",
                    ctx_lbl
                ),
            });
        }

        Rule::Kernel(RuleId::DanglingRef) => {
            let el_id = primary_id.unwrap_or_default();
            let el_lbl = names.label(el_id);
            let mut missing = Vec::new();
            if let Some((e, _)) = dv.find(el_id) {
                for cand in [Some(e.home), Some(e.ty), e.subject(), e.object_ref()]
                    .into_iter()
                    .flatten()
                {
                    if !dv.exists(cand) && !missing.contains(&cand) {
                        missing.push(cand);
                    }
                }
            }
            for &extra in v.elements.iter().skip(1) {
                if !dv.exists(extra) && !missing.contains(&extra) {
                    missing.push(extra);
                }
            }
            let missing_desc: Vec<String> = missing
                .iter()
                .map(|&id| format!("{} (#{:x})", names.label(id), id.0))
                .collect();
            diag.summary = if missing_desc.is_empty() {
                format!(
                    "Element '{}' references an element that does not exist.",
                    el_lbl
                )
            } else {
                format!(
                    "Element '{}' references missing element(s): {}.",
                    el_lbl,
                    missing_desc.join(", ")
                )
            };
            diag.expected =
                Some("all referenced element ids must exist live in the store or delta".into());
            diag.actual = Some(missing_desc.join(", "));
            diag.suggestions.push(SuggestedAction::ResolveOrCreateEntity {
                missing_ids: missing,
                reason: "Look up an existing entity id or assert the missing entity before referencing it.".into(),
            });
        }

        Rule::Kernel(RuleId::UnknownId) => {
            let id = primary_id.unwrap_or_default();
            diag.summary = format!(
                "Cannot retract '{}' (#{:x}): no live element with that id exists.",
                names.label(id),
                id.0
            );
            diag.suggestions.push(SuggestedAction::FixDelta {
                reason: "Remove the retract for the non-live id or query live ids first.".into(),
            });
        }

        Rule::Kernel(RuleId::DuplicateId) => {
            let id = primary_id.unwrap_or_default();
            diag.summary = format!(
                "Element '{}' (#{:x}) already exists live or is asserted twice in the delta.",
                names.label(id),
                id.0
            );
            diag.suggestions.push(SuggestedAction::FixDelta {
                reason: "Mint a fresh id for a new element, or retract the existing id in the same delta.".into(),
            });
        }

        Rule::Kernel(RuleId::NoUpdate) => {
            let id = primary_id.unwrap_or_default();
            diag.summary = format!(
                "Element '{}' (#{:x}) is immutable: re-asserting an id cannot change its home, type, subject, or object.",
                names.label(id),
                id.0
            );
            diag.suggestions.push(SuggestedAction::FixDelta {
                reason: "Retract the old element and assert a new element with a fresh id.".into(),
            });
        }

        _ => {
            let elems: Vec<String> = v.elements.iter().map(|&id| names.label(id)).collect();
            let ctx_suffix = context_name
                .as_deref()
                .map(|c| format!(" in context '{c}'"))
                .unwrap_or_default();
            diag.summary = format!(
                "Rule '{}' violated{} on [{}].",
                v.rule.name(),
                ctx_suffix,
                elems.join(", ")
            );
            diag.suggestions.push(SuggestedAction::FixDelta {
                reason: format!(
                    "Satisfy rule '{}' on [{}].",
                    v.rule.name(),
                    elems.join(", ")
                ),
            });
        }
    }

    diag
}

/// Format a slice of [`RepairDiagnostic`]s as a concise, structured text block
/// ready to feed back to an LLM agent on a retry turn.
pub fn format_diagnostics_prompt(diags: &[RepairDiagnostic]) -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "WRITE REJECTED ({} violation(s); store unchanged):\n",
        diags.len()
    ));
    for (i, d) in diags.iter().enumerate() {
        out.push_str(&format!("{}. [{}] {}\n", i + 1, d.rule.name(), d.summary));
        if let Some(exp) = &d.expected {
            out.push_str(&format!("   Expected: {exp}\n"));
        }
        if let Some(act) = &d.actual {
            out.push_str(&format!("   Actual:   {act}\n"));
        }
        if !d.conflicts.is_empty() {
            out.push_str("   Conflicting elements:\n");
            for c in &d.conflicts {
                let tag = if c.existing_in_store {
                    "EXISTING"
                } else {
                    "PROPOSED"
                };
                let lbl = c.name.as_deref().unwrap_or("unnamed");
                out.push_str(&format!(
                    "     - [{tag}] id=#{:x} ({lbl}): {} -> {}\n",
                    c.id.0,
                    c.ty_name,
                    c.object_display.as_deref().unwrap_or("-")
                ));
            }
        }
        for s in &d.suggestions {
            match s {
                SuggestedAction::RetractAndReplace {
                    retract_ids,
                    reason,
                } => {
                    let ids: Vec<String> = retract_ids
                        .iter()
                        .map(|id| format!("#{:x}", id.0))
                        .collect();
                    out.push_str(&format!(
                        "   Repair: RETRACT [{}] — {reason}\n",
                        ids.join(", ")
                    ));
                }
                SuggestedAction::ResolveOrCreateEntity {
                    missing_ids,
                    reason,
                } => {
                    let ids: Vec<String> = missing_ids
                        .iter()
                        .map(|id| format!("#{:x}", id.0))
                        .collect();
                    out.push_str(&format!(
                        "   Repair: RESOLVE/CREATE [{}] — {reason}\n",
                        ids.join(", ")
                    ));
                }
                SuggestedAction::ChangeObject {
                    expected_type,
                    constraints,
                    ..
                } => {
                    let cs = if constraints.is_empty() {
                        String::new()
                    } else {
                        format!(" ({})", constraints.join("; "))
                    };
                    out.push_str(&format!(
                        "   Repair: CHANGE OBJECT to {expected_type}{cs}\n"
                    ));
                }
                SuggestedAction::ChangeSubject { expected_type, .. } => {
                    out.push_str(&format!("   Repair: CHANGE SUBJECT to {expected_type}\n"));
                }
                SuggestedAction::ChangeContextOrType { allowed_types, .. } => {
                    out.push_str(&format!(
                        "   Repair: USE ALLOWED TYPE [{}] or write to a matching context\n",
                        allowed_types.join(", ")
                    ));
                }
                SuggestedAction::FixDelta { reason } => {
                    out.push_str(&format!("   Repair: {reason}\n"));
                }
            }
        }
    }
    out
}

/// Serialise [`RepairDiagnostic`]s as structured JSON for tool-response payloads.
pub fn diagnostics_to_json(diags: &[RepairDiagnostic]) -> String {
    let items: Vec<Json> = diags.iter().map(diag_to_json).collect();
    Json::Obj(vec![
        ("status".into(), Json::str("rejected")),
        ("count".into(), Json::Int(diags.len() as i128)),
        ("diagnostics".into(), Json::Arr(items)),
    ])
    .encode()
}

fn diag_to_json(d: &RepairDiagnostic) -> Json {
    let source = match &d.source {
        Source::Kernel => "kernel".to_string(),
        Source::Checker(c) => format!("checker:{c}"),
    };
    let conflicts: Vec<Json> = d
        .conflicts
        .iter()
        .map(|c| {
            Json::Obj(vec![
                ("id".into(), Json::str(NameMap::hex(c.id))),
                ("name".into(), c.name.as_ref().map_or(Json::Null, Json::str)),
                ("type".into(), Json::str(&c.ty_name)),
                ("home".into(), Json::str(&c.home_name)),
                (
                    "object".into(),
                    c.object_display.as_ref().map_or(Json::Null, Json::str),
                ),
                ("existing_in_store".into(), Json::Bool(c.existing_in_store)),
            ])
        })
        .collect();
    let suggestions: Vec<Json> = d
        .suggestions
        .iter()
        .map(|s| match s {
            SuggestedAction::RetractAndReplace {
                retract_ids,
                reason,
            } => Json::Obj(vec![
                ("action".into(), Json::str("retract_and_replace")),
                (
                    "retract_ids".into(),
                    Json::Arr(
                        retract_ids
                            .iter()
                            .map(|id| Json::str(NameMap::hex(*id)))
                            .collect(),
                    ),
                ),
                ("reason".into(), Json::str(reason)),
            ]),
            SuggestedAction::ResolveOrCreateEntity {
                missing_ids,
                reason,
            } => Json::Obj(vec![
                ("action".into(), Json::str("resolve_or_create_entity")),
                (
                    "missing_ids".into(),
                    Json::Arr(
                        missing_ids
                            .iter()
                            .map(|id| Json::str(NameMap::hex(*id)))
                            .collect(),
                    ),
                ),
                ("reason".into(), Json::str(reason)),
            ]),
            SuggestedAction::ChangeObject {
                link_id,
                expected_type,
                constraints,
            } => Json::Obj(vec![
                ("action".into(), Json::str("change_object")),
                ("link_id".into(), Json::str(NameMap::hex(*link_id))),
                ("expected_type".into(), Json::str(expected_type)),
                (
                    "constraints".into(),
                    Json::Arr(constraints.iter().map(Json::str).collect()),
                ),
            ]),
            SuggestedAction::ChangeSubject {
                link_id,
                expected_type,
            } => Json::Obj(vec![
                ("action".into(), Json::str("change_subject")),
                ("link_id".into(), Json::str(NameMap::hex(*link_id))),
                ("expected_type".into(), Json::str(expected_type)),
            ]),
            SuggestedAction::ChangeContextOrType {
                element_id,
                allowed_types,
            } => Json::Obj(vec![
                ("action".into(), Json::str("change_context_or_type")),
                ("element_id".into(), Json::str(NameMap::hex(*element_id))),
                (
                    "allowed_types".into(),
                    Json::Arr(allowed_types.iter().map(Json::str).collect()),
                ),
            ]),
            SuggestedAction::FixDelta { reason } => Json::Obj(vec![
                ("action".into(), Json::str("fix_delta")),
                ("reason".into(), Json::str(reason)),
            ]),
        })
        .collect();

    Json::Obj(vec![
        ("rule".into(), Json::str(d.rule.name())),
        ("source".into(), Json::str(source)),
        (
            "context".into(),
            d.context.map_or(Json::Null, |c| Json::str(NameMap::hex(c))),
        ),
        (
            "context_name".into(),
            d.context_name.as_ref().map_or(Json::Null, Json::str),
        ),
        ("summary".into(), Json::str(&d.summary)),
        (
            "expected".into(),
            d.expected.as_ref().map_or(Json::Null, Json::str),
        ),
        (
            "actual".into(),
            d.actual.as_ref().map_or(Json::Null, Json::str),
        ),
        ("conflicts".into(), Json::Arr(conflicts)),
        ("suggestions".into(), Json::Arr(suggestions)),
    ])
}
