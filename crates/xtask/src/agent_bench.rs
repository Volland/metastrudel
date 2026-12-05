//! `cargo xtask agent-bench-serve`: a lightweight, zero-Lean JSON-lines server
//! over durable `SqliteStore` + `FastChecker` + `kernel::dry_run` +
//! `ContextSchema` + `RepairDiagnostic` for `docs/paper/agent-memory/bench.py`.
//!
//! Protocol: one JSON request per stdin line, one JSON reply per stdout line.
//! Commands:
//! - `{"cmd": "reset", "checker": "fast" | "none"}`
//! - `{"cmd": "schema", "context": "planner"}`
//! - `{"cmd": "entities"}`
//! - `{"cmd": "write", "context": "planner", "ops": [...], "dry_run": false}`
//! - `{"cmd": "beliefs", "context": "planner" | "All", "as_of_tx": null}`

use metastrudel_core::identity::blake3;
use metastrudel_core::kernel::{self, Op, Present};
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::OpenOptions;
use metastrudel_core::store::{
    Checker, Clock, CommitError, NoopChecker, ReadView, Store, WriteTx,
};
use metastrudel_core::{AsOf, Dec, Id, NewElement, ScanPattern, Term, Timestamp, Value};
use metastrudel_store_sqlite::SqliteStore;
use metastrudel_types::repair::{
    diagnose_view, diagnostics_to_json, format_diagnostics_prompt,
};
use metastrudel_types::schema::{inspect_context_schema_view, NameMap};
use metastrudel_types::FastChecker;
use serde_json::{json, Value as JVal};
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::str::FromStr;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::Arc;
use std::time::Instant;
use tempfile::TempDir;

struct StepClock(AtomicI64);

impl StepClock {
    fn new(start: i64) -> Self {
        Self(AtomicI64::new(start))
    }
}

impl Clock for StepClock {
    fn now(&self) -> Timestamp {
        self.0.fetch_add(100, Ordering::SeqCst)
    }
}

struct Session {
    _dir: TempDir,
    store: SqliteStore,
    use_fast_checker: bool,
    checker: FastChecker,
    names: NameMap,
    by_name: HashMap<String, Id>,
    next_id: u128,
}

impl Session {
    fn new(use_fast_checker: bool) -> Result<Self, String> {
        let dir = TempDir::new().map_err(|e| format!("tempdir: {e}"))?;
        let path = dir.path().join("agent-memory.sqlite");
        let clock = Arc::new(StepClock::new(100));
        let (store, _) =
            SqliteStore::open_with_hook(&path, clock, blake3, OpenOptions::default(), None)
                .map_err(|e| format!("open sqlite: {e}"))?;

        let mut sess = Session {
            _dir: dir,
            store,
            use_fast_checker,
            checker: FastChecker::new(),
            names: NameMap::with_builtins(),
            by_name: HashMap::new(),
            next_id: 80_000,
        };
        sess.seed_team_memory()?;
        Ok(sess)
    }

    fn fresh(&mut self, label: &str) -> Id {
        self.next_id += 1;
        let id = Id(self.next_id);
        self.names.insert(id, label);
        self.by_name.insert(label.to_string(), id);
        id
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

    fn commit_ops(&self, ops: &[Op]) -> Result<metastrudel_core::CommitResult, CommitError> {
        let mut tx = self.store.write().map_err(CommitError::Storage)?;
        for op in ops {
            match op {
                Op::Assert(ne) => tx.put(ne.clone()),
                Op::Retract(id) => tx.retract(*id),
            }
        }
        let chk: &dyn Checker = if self.use_fast_checker {
            &self.checker
        } else {
            &NoopChecker
        };
        kernel::commit(tx, chk)
    }

    fn seed_team_memory(&mut self) -> Result<(), String> {
        let sig = self.fresh("TeamMemory");
        let person = self.fresh("Person");
        let bot = self.fresh("Bot");
        let task = self.fresh("Task");
        let agent = self.fresh("Agent");
        let assignee = self.fresh("assignee");
        let status = self.fresh("status");
        let confidence = self.fresh("confidence");
        let claimed_by = self.fresh("claimed_by");
        let status_ty = self.fresh("Status");
        let confidence_ty = self.fresh("Confidence");

        let team = self.fresh("team");
        let humans = self.fresh("humans");
        let planner = self.fresh("planner");
        let coder = self.fresh("coder");

        let alice = self.fresh("alice");
        let bob = self.fresh("bob");
        let planner_bot = self.fresh("planner_bot");
        let coder_bot = self.fresh("coder_bot");
        let reviewer_bot = self.fresh("reviewer_bot");
        let t1 = self.fresh("t1");
        let t2 = self.fresh("t2");
        let t3 = self.fresh("t3");

        let schema_ops = vec![
            Self::atom(sig, p::ROOT, p::SIGNATURE),
            Self::atom(person, sig, p::TYPE),
            Self::atom(bot, sig, p::TYPE),
            Self::atom(task, sig, p::TYPE),
            Self::atom(agent, sig, p::PARAMETER),
            Self::atom(status_ty, sig, p::TYPE),
            Self::link(self.fresh("Status refines Str"), sig, p::REFINES, status_ty, Term::Ref(Id(24))),
            Self::link(self.fresh("Status one_of open"), sig, p::ONE_OF, status_ty, Term::Val(Value::str("open"))),
            Self::link(self.fresh("Status one_of doing"), sig, p::ONE_OF, status_ty, Term::Val(Value::str("doing"))),
            Self::link(self.fresh("Status one_of done"), sig, p::ONE_OF, status_ty, Term::Val(Value::str("done"))),
            Self::atom(confidence_ty, sig, p::TYPE),
            Self::link(self.fresh("Confidence refines Dec"), sig, p::REFINES, confidence_ty, Term::Ref(Id(23))),
            Self::link(self.fresh("Confidence >= 0"), sig, p::MIN_VALUE, confidence_ty, Term::Val(Value::Dec(Dec::new(0, 0)))),
            Self::link(self.fresh("Confidence <= 1"), sig, p::MAX_VALUE, confidence_ty, Term::Val(Value::Dec(Dec::new(1, 0)))),
            Self::atom(assignee, sig, p::ROLE),
            Self::link(self.fresh("assignee domain Task"), sig, p::DOMAIN, assignee, Term::Ref(task)),
            Self::link(self.fresh("assignee range Agent"), sig, p::RANGE, assignee, Term::Ref(agent)),
            Self::link(self.fresh("assignee card 0..1"), sig, p::CARD, assignee, Term::Val(Value::str("0..1"))),
            Self::atom(status, sig, p::ATTRIBUTE),
            Self::link(self.fresh("status domain Task"), sig, p::DOMAIN, status, Term::Ref(task)),
            Self::link(self.fresh("status range Status"), sig, p::RANGE, status, Term::Ref(status_ty)),
            Self::link(self.fresh("status card 0..1"), sig, p::CARD, status, Term::Val(Value::str("0..1"))),
            Self::atom(confidence, sig, p::ATTRIBUTE),
            Self::link(self.fresh("confidence domain assignee"), sig, p::DOMAIN, confidence, Term::Ref(assignee)),
            Self::link(self.fresh("confidence range Confidence"), sig, p::RANGE, confidence, Term::Ref(confidence_ty)),
            Self::link(self.fresh("confidence card 0..1"), sig, p::CARD, confidence, Term::Val(Value::str("0..1"))),
            Self::atom(claimed_by, sig, p::ROLE),
            Self::link(self.fresh("claimed_by domain assignee"), sig, p::DOMAIN, claimed_by, Term::Ref(assignee)),
            Self::link(self.fresh("claimed_by range Agent"), sig, p::RANGE, claimed_by, Term::Ref(agent)),
        ];
        self.commit_ops(&schema_ops)
            .map_err(|e| format!("seed schema: {e}"))?;

        let c_humans = self.fresh("humans conforms_to TeamMemory");
        let c_planner = self.fresh("planner conforms_to TeamMemory");
        let c_coder = self.fresh("coder conforms_to TeamMemory");
        let world_ops = vec![
            Self::atom(team, p::ROOT, p::CONTEXT),
            Self::atom(alice, team, person),
            Self::atom(bob, team, person),
            Self::atom(planner_bot, team, bot),
            Self::atom(coder_bot, team, bot),
            Self::atom(reviewer_bot, team, bot),
            Self::atom(t1, team, task),
            Self::atom(t2, team, task),
            Self::atom(t3, team, task),
            Self::atom(humans, p::ROOT, p::CONTEXT),
            Self::link(c_humans, humans, p::CONFORMS_TO, humans, Term::Ref(sig)),
            Self::link(self.fresh("humans: Agent := Person"), humans, agent, c_humans, Term::Ref(person)),
            Self::atom(planner, p::ROOT, p::CONTEXT),
            Self::link(c_planner, planner, p::CONFORMS_TO, planner, Term::Ref(sig)),
            Self::link(self.fresh("planner: Agent := Bot"), planner, agent, c_planner, Term::Ref(bot)),
            Self::atom(coder, p::ROOT, p::CONTEXT),
            Self::link(c_coder, coder, p::CONFORMS_TO, coder, Term::Ref(sig)),
            Self::link(self.fresh("coder: Agent := Bot"), coder, agent, c_coder, Term::Ref(bot)),
        ];
        self.commit_ops(&world_ops)
            .map_err(|e| format!("seed world: {e}"))?;

        let a1 = self.fresh("a1");
        let a1_conf = self.fresh("a1_conf");
        let a1_src = self.fresh("a1_src");
        let s1 = self.fresh("s1");
        let belief_ops = vec![
            Self::link(a1, planner, assignee, t1, Term::Ref(coder_bot)),
            Self::link(a1_conf, planner, confidence, a1, Term::Val(Value::Dec(Dec::new(9, 1)))),
            Self::link(a1_src, planner, claimed_by, a1, Term::Ref(planner_bot)),
            Self::link(s1, planner, status, t1, Term::Val(Value::str("doing"))),
        ];
        self.commit_ops(&belief_ops)
            .map_err(|e| format!("seed belief: {e}"))?;

        Ok(())
    }

    fn resolve_id(&mut self, token: &str, local: &HashMap<String, Id>) -> Id {
        if let Some(&id) = local.get(token) {
            return id;
        }
        if let Some(&id) = self.by_name.get(token) {
            return id;
        }
        let hex = token.trim_start_matches('#');
        if let Ok(n) = u128::from_str_radix(hex, 16) {
            return Id(n);
        }
        // Unresolved hallucinated entity name -> deterministic non-existent id
        let h = blake3(token.as_bytes());
        let mut bytes = [0u8; 16];
        bytes.copy_from_slice(&h[..16]);
        let mut raw = u128::from_be_bytes(bytes) & !(1u128 << 127);
        if raw < Id::RESERVED_END {
            raw += 1_000_000;
        }
        let id = Id(raw);
        self.names.insert(id, token);
        id
    }

    fn parse_ops(&mut self, default_ctx: Id, ops_json: &[JVal]) -> Result<(Vec<Op>, Vec<(String, Id)>), String> {
        let mut local: HashMap<String, Id> = HashMap::new();
        let mut minted: Vec<(String, Id)> = Vec::new();
        let mut out = Vec::new();

        // First pass: allocate fresh ids for any labelled assertions so later meta-links
        // in the same delta (e.g. confidence on a newly asserted assignee) can reference them.
        for (idx, item) in ops_json.iter().enumerate() {
            let kind = item.get("op").and_then(JVal::as_str).unwrap_or("");
            if kind == "assert_link" || kind == "assert_atom" {
                let label = item
                    .get("id")
                    .and_then(JVal::as_str)
                    .map(str::to_string)
                    .unwrap_or_else(|| format!("op_{}_{}", self.next_id + 1, idx));
                self.next_id += 1;
                let id = Id(self.next_id);
                local.insert(label.clone(), id);
                minted.push((label, id));
            }
        }

        let mut mint_cursor = 0usize;
        for item in ops_json {
            let kind = item
                .get("op")
                .and_then(JVal::as_str)
                .ok_or_else(|| "op missing 'op' field".to_string())?;
            match kind {
                "retract" => {
                    let target = item
                        .get("id")
                        .and_then(JVal::as_str)
                        .ok_or_else(|| "retract missing 'id'".to_string())?;
                    let id = self.resolve_id(target, &local);
                    out.push(Op::Retract(id));
                }
                "assert_atom" => {
                    let (_, id) = minted[mint_cursor].clone();
                    mint_cursor += 1;
                    let home = item
                        .get("home")
                        .and_then(JVal::as_str)
                        .map(|h| self.resolve_id(h, &local))
                        .unwrap_or(default_ctx);
                    let ty_str = item
                        .get("type")
                        .and_then(JVal::as_str)
                        .ok_or_else(|| "assert_atom missing 'type'".to_string())?;
                    let ty = self.resolve_id(ty_str, &local);
                    out.push(Self::atom(id, home, ty));
                }
                "assert_link" => {
                    let (_, id) = minted[mint_cursor].clone();
                    mint_cursor += 1;
                    let home = item
                        .get("home")
                        .and_then(JVal::as_str)
                        .map(|h| self.resolve_id(h, &local))
                        .unwrap_or(default_ctx);
                    let lt_str = item
                        .get("link_type")
                        .and_then(JVal::as_str)
                        .ok_or_else(|| "assert_link missing 'link_type'".to_string())?;
                    let lt = self.resolve_id(lt_str, &local);
                    let subj_str = item
                        .get("subject")
                        .and_then(JVal::as_str)
                        .ok_or_else(|| "assert_link missing 'subject'".to_string())?;
                    let subj = self.resolve_id(subj_str, &local);
                    let obj_val = item
                        .get("object")
                        .ok_or_else(|| "assert_link missing 'object'".to_string())?;
                    let obj = self.parse_object(lt, obj_val, &local)?;
                    out.push(Self::link(id, home, lt, subj, obj));
                }
                other => return Err(format!("unsupported op kind '{other}'")),
            }
        }
        Ok((out, minted))
    }

    fn parse_object(
        &mut self,
        lt: Id,
        v: &JVal,
        local: &HashMap<String, Id>,
    ) -> Result<Term, String> {
        let is_attr = self
            .store
            .view(AsOf::Now)
            .ok()
            .and_then(|vw| vw.get(lt).ok().flatten())
            .is_some_and(|e| e.ty == p::ATTRIBUTE);
        match v {
            JVal::Bool(b) => Ok(Term::Val(Value::Bool(*b))),
            JVal::Number(n) => {
                if let Some(d) = rust_decimal::Decimal::from_str(&n.to_string()).ok() {
                    Ok(Term::Val(Value::Dec(Dec::from_decimal(d))))
                } else if let Some(i) = n.as_i64() {
                    Ok(Term::Val(Value::Int(i)))
                } else {
                    Err(format!("invalid numeric literal {n}"))
                }
            }
            JVal::String(s) => {
                if is_attr && !s.starts_with('#') && !self.by_name.contains_key(s) && !local.contains_key(s) {
                    Ok(Term::Val(Value::str(s)))
                } else if !is_attr {
                    Ok(Term::Ref(self.resolve_id(s, local)))
                } else {
                    Ok(Term::Val(Value::str(s)))
                }
            }
            JVal::Object(map) => {
                if let Some(r) = map.get("ref").and_then(JVal::as_str) {
                    Ok(Term::Ref(self.resolve_id(r, local)))
                } else if let Some(s) = map.get("str").and_then(JVal::as_str) {
                    Ok(Term::Val(Value::str(s)))
                } else if let Some(n) = map.get("dec") {
                    let d = rust_decimal::Decimal::from_str(&n.to_string())
                        .map_err(|e| format!("bad dec: {e}"))?;
                    Ok(Term::Val(Value::Dec(Dec::from_decimal(d))))
                } else {
                    Err("unsupported object JSON".into())
                }
            }
            _ => Err(format!("unsupported object value {v}")),
        }
    }

    fn handle(&mut self, req: &JVal) -> JVal {
        let cmd = req.get("cmd").and_then(JVal::as_str).unwrap_or("");
        match cmd {
            "schema" => {
                let ctx_name = req.get("context").and_then(JVal::as_str).unwrap_or("planner");
                let Some(&ctx_id) = self.by_name.get(ctx_name) else {
                    return json!({"error": format!("unknown context {ctx_name}")});
                };
                let view = match self.store.view(AsOf::Now) {
                    Ok(v) => v,
                    Err(e) => return json!({"error": e.to_string()}),
                };
                match inspect_context_schema_view(&view, ctx_id, &self.names) {
                    Ok(Some(cs)) => {
                        let schema_json: JVal =
                            serde_json::from_str(&cs.to_json_schema()).unwrap_or(JVal::Null);
                        json!({
                            "ok": true,
                            "context": ctx_name,
                            "prompt_summary": cs.to_prompt_summary(),
                            "json_schema": schema_json
                        })
                    }
                    Ok(None) => json!({"error": format!("context {ctx_name} is open")}),
                    Err(e) => json!({"error": e.to_string()}),
                }
            }
            "entities" => {
                let view = match self.store.view(AsOf::Now) {
                    Ok(v) => v,
                    Err(e) => return json!({"error": e.to_string()}),
                };
                let elems = view.scan_all(&ScanPattern::default()).unwrap_or_default();
                let mut rows = Vec::new();
                for (name, &id) in &self.by_name {
                    if let Some(el) = elems.iter().find(|e| e.id == id) {
                        if el.is_atom() {
                            rows.push(json!({
                                "name": name,
                                "id": NameMap::hex(id),
                                "type": self.names.label(el.ty),
                                "home": self.names.label(el.home)
                            }));
                        }
                    }
                }
                rows.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
                json!({"ok": true, "entities": rows})
            }
            "write" => {
                let t0 = Instant::now();
                let ctx_name = req.get("context").and_then(JVal::as_str).unwrap_or("planner");
                let Some(&ctx_id) = self.by_name.get(ctx_name) else {
                    return json!({"error": format!("unknown context {ctx_name}")});
                };
                let dry = req.get("dry_run").and_then(JVal::as_bool).unwrap_or(false);
                let ops_arr = req
                    .get("ops")
                    .and_then(JVal::as_array)
                    .cloned()
                    .unwrap_or_default();
                let (ops, minted) = match self.parse_ops(ctx_id, &ops_arr) {
                    Ok(p) => p,
                    Err(e) => return json!({"ok": false, "parse_error": e}),
                };
                // Temporarily register labels for diagnostic readability
                for (lbl, id) in &minted {
                    self.names.insert(*id, lbl.clone());
                }

                let res = if dry {
                    let view = match self.store.view(AsOf::Now) {
                        Ok(v) => v,
                        Err(e) => return json!({"error": e.to_string()}),
                    };
                    let chk: &dyn Checker = if self.use_fast_checker {
                        &FastChecker::without_cache()
                    } else {
                        &NoopChecker
                    };
                    kernel::dry_run_view(&view, blake3, &ops, self.store.last_commit() + 100, chk)
                        .map(|d| d.result().clone())
                } else {
                    self.commit_ops(&ops)
                };
                let latency_us = t0.elapsed().as_micros() as u64;

                match res {
                    Ok(cr) => {
                        if !dry {
                            for (lbl, id) in minted {
                                self.by_name.insert(lbl, id);
                            }
                        }
                        json!({
                            "ok": true,
                            "accepted": true,
                            "dry_run": dry,
                            "tx": cr.tx,
                            "asserted": cr.asserted.iter().map(|i| self.names.label(*i)).collect::<Vec<_>>(),
                            "retracted": cr.retracted.iter().map(|i| self.names.label(*i)).collect::<Vec<_>>(),
                            "latency_us": latency_us
                        })
                    }
                    Err(CommitError::Violations(vs)) => {
                        let view = self.store.view(AsOf::Now).expect("view");
                        let diags = diagnose_view(&view, &ops, &vs, &self.names).unwrap_or_default();
                        let raw: Vec<JVal> = vs
                            .iter()
                            .map(|v| {
                                json!({
                                    "rule": v.rule.name(),
                                    "context": v.context.map(NameMap::hex),
                                    "elements": v.elements.iter().copied().map(NameMap::hex).collect::<Vec<_>>()
                                })
                            })
                            .collect();
                        let diag_json: JVal =
                            serde_json::from_str(&diagnostics_to_json(&diags)).unwrap_or(JVal::Null);
                        json!({
                            "ok": true,
                            "accepted": false,
                            "dry_run": dry,
                            "latency_us": latency_us,
                            "raw_violations": raw,
                            "repair_prompt": format_diagnostics_prompt(&diags),
                            "repair_json": diag_json
                        })
                    }
                    Err(e) => json!({"ok": false, "error": e.to_string(), "latency_us": latency_us}),
                }
            }
            "beliefs" => {
                let ctx_name = req.get("context").and_then(JVal::as_str).unwrap_or("planner");
                let as_of = match req.get("as_of_tx").and_then(JVal::as_i64) {
                    Some(t) => AsOf::Tx(t),
                    None => AsOf::Now,
                };
                let view = match self.store.view(as_of) {
                    Ok(v) => v,
                    Err(e) => return json!({"error": e.to_string()}),
                };
                let elems = view.scan_all(&ScanPattern::default()).unwrap_or_default();
                let present = Present::new(elems.clone());
                let scope_id = if ctx_name == "All" {
                    None
                } else {
                    self.by_name.get(ctx_name).copied()
                };
                let mut links = Vec::new();
                for e in &elems {
                    if let Some((s, o)) = &e.link {
                        if e.home == p::ROOT || self.names.label(e.home) == "TeamMemory" {
                            continue;
                        }
                        if e.ty == p::CONFORMS_TO || e.ty == p::MEMBERSHIP {
                            continue;
                        }
                        if let Some(m) = scope_id {
                            if !kernel::member(&present, m, e.id) {
                                continue;
                            }
                        }
                        links.push(json!({
                            "id": NameMap::hex(e.id),
                            "name": self.names.label(e.id),
                            "home": self.names.label(e.home),
                            "link_type": self.names.label(e.ty),
                            "subject": self.names.label(*s),
                            "object": metastrudel_types::schema::format_term(o, &self.names)
                        }));
                    }
                }
                // Check post-hoc typing health (especially informative for the untyped baseline!)
                let health_violations = metastrudel_types::typing_violations(&present);
                json!({
                    "ok": true,
                    "context": ctx_name,
                    "links": links,
                    "stored_typing_violations": health_violations.len(),
                    "violation_rules": health_violations.iter().map(|v| v.rule.name()).collect::<Vec<_>>()
                })
            }
            other => json!({"error": format!("unknown cmd '{other}'")}),
        }
    }
}

pub fn serve() {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    let mut out = stdout.lock();
    let mut sess: Option<Session> = None;

    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let req: JVal = match serde_json::from_str(line) {
            Ok(v) => v,
            Err(e) => {
                let _ = writeln!(out, "{}", json!({"error": format!("bad json: {e}")}));
                let _ = out.flush();
                continue;
            }
        };
        let reply = if req.get("cmd").and_then(JVal::as_str) == Some("reset") {
            let fast = req
                .get("checker")
                .and_then(JVal::as_str)
                .unwrap_or("fast")
                != "none";
            match Session::new(fast) {
                Ok(s) => {
                    let last = s.store.last_commit();
                    sess = Some(s);
                    json!({"ok": true, "checker": if fast { "fast" } else { "none" }, "last_tx": last})
                }
                Err(e) => json!({"error": e}),
            }
        } else if let Some(s) = sess.as_mut() {
            s.handle(&req)
        } else {
            json!({"error": "call reset before other commands"})
        };
        let _ = writeln!(out, "{reply}");
        let _ = out.flush();
    }
}
