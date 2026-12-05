//! Metastrudel typing: the FastChecker (checker `fast`) of milestone M1.
//!
//! Mirrors `lean/Metastrudel/{Sig,Typing,FastCheck}.lean` Bool function for
//! Bool function (add-typing design D7; the Lean source is normative, ADR
//! 0027): `sig` (the signature view and rule tables), `typed` (derived typing
//! with an explicit External judgment and carrier), `rules` (one module per
//! typing rule id of `tg.md/typing-rules.md`), `affected` (the affected
//! Contexts of a candidate), `fast` (`fast_check`, `full_check`,
//! `fast_check_after`, `deferred` and [`FastChecker`]) and `cache` (the
//! rule-table cache of design D9). Depends on `metastrudel-core` only.

pub mod affected;
pub mod cache;
pub mod fast;
pub mod fixture;
pub mod repair;
pub mod rules;
pub mod schema;
pub mod sig;
pub mod typed;
pub mod typer;

pub use affected::{affected, ref_touched, touched, Cv};
pub use cache::{CacheInfo, RuleCache};
pub use fast::{
    deferred, fast_check, fast_check_after, full_check, full_check_s, judged, typing_violations,
    FastChecker, FAST,
};
pub use repair::{
    diagnose, diagnose_view, diagnostics_to_json, format_diagnostics_prompt, ConflictBrief,
    ElementBrief, LinkBrief, RepairDiagnostic, SuggestedAction,
};
pub use schema::{
    inspect_context_schema, inspect_context_schema_view, ContextSchema, LinkSpec, MemberCardSpec,
    NameMap, TypeSlot, ValueRefinement,
};
pub use sig::Ps;
pub use typed::{holds_all, holds_none, typed, ExtJudge, ExtMode, Obligation};
pub use typer::{external_under_negation, has_external, ViewTyper};
