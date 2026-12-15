//! The step runner shared by the vector replays and the generated differential: it executes the steps
//! of a `history` request (the reference's `metastrudel-ref serve`, `Check/RefServe.lean`) on the
//! in-memory store with the Rust checkers, and answers each as the reference does.
#![allow(dead_code)]

use metastrudel_codec::LeanCodec;
use metastrudel_core::check::{FrameView, Mode, Obligation, Outcome};
use metastrudel_core::kernel::{view, Delta, Present};
use metastrudel_core::{
    AsOf, CommitResult, Element, Interval, ReadView, ScanPattern, Store, Timestamp, Violation,
    WriteTx,
};
use metastrudel_reason_elpi::checker::ElpiChecker;
use metastrudel_store_conformance::suite::Harness;
use metastrudel_store_conformance::vectors::{
    element_j, id_j, op_j, parse_request, term_j, violation_j,
};
use metastrudel_store_mem::MemStore;
use metastrudel_tx::ledger::{drain, list_verdicts, pending, Judgement, VOutcome, VerdictFilter};
use metastrudel_tx::obligations::live_obligations;
use metastrudel_tx::{TxChecker, Writer};
use serde_json::{json, Value as J};
use std::sync::Arc;

pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

pub fn mode_s(o: &Obligation) -> String {
    match o.mode {
        Mode::Commit(n) => format!("commit {n}"),
        Mode::Offline(n) => format!("offline {n}"),
    }
}

pub fn ob_j(o: &Obligation) -> J {
    json!({ "pred": id_j(o.pred), "mode": mode_s(o), "ctx": id_j(o.ctx), "carrier": id_j(o.carrier),
            "subject": term_j(&o.subject), "refined": id_j(o.refined) })
}

fn outcome_s(o: Outcome) -> &'static str {
    match o {
        Outcome::Holds => "holds",
        Outcome::Fails => "fails",
        Outcome::Budget => "budget",
        Outcome::Error => "error",
    }
}

/// A store holding the commits of a serve request, written through the kernel only (a commit the
/// kernel rejects leaves the graph, as in the reference).
pub fn base(serve: &J) -> Harness<MemStore> {
    let h = Harness::new(&|clock| MemStore::new(clock));
    let r = parse_request(serve).expect("the base request");
    for (d, clock) in &r.commits {
        let _ = h.commit(d, *clock);
    }
    h
}

pub fn one_commit(j: &J) -> (Delta, Timestamp) {
    let r = parse_request(j).expect("the commit request");
    assert_eq!(r.commits.len(), 1, "a commit step has one commit");
    r.commits.into_iter().next().unwrap()
}

pub fn reply(r: Result<CommitResult, Vec<Violation>>) -> J {
    match r {
        Ok(res) => json!({ "ok": true, "lastTx": res.tx }),
        Err(vs) => {
            json!({ "ok": false, "violations": vs.iter().map(violation_j).collect::<Vec<_>>() })
        }
    }
}

/// How the commit-mode judgments run: the slice size and the number of Lean workers must change
/// neither an outcome nor the steps used.
#[derive(Clone, Copy, Default, Debug)]
pub struct Config {
    pub slice: Option<u64>,
    pub workers: Option<usize>,
}

pub struct Runner {
    pub h: Harness<MemStore>,
    pub codec: LeanCodec,
    pub cfg: Config,
}

impl Runner {
    pub fn new(codec: LeanCodec, base_request: &J, cfg: Config) -> Runner {
        Runner {
            h: base(base_request),
            codec,
            cfg,
        }
    }

    pub fn elpi(&self) -> ElpiChecker {
        let mut e = ElpiChecker::new(Box::new(self.codec)).expect("the reasoner starts");
        if let Some(s) = self.cfg.slice {
            e = e.with_slice(s);
        }
        if let Some(w) = self.cfg.workers {
            e = e.with_workers(w);
        }
        e
    }

    fn tx(&self, w: Writer, reasoner: bool) -> TxChecker {
        let c = Arc::new(self.codec);
        if reasoner {
            TxChecker::with_elpi(w, c, Some(self.elpi()))
        } else {
            TxChecker::without_reasoner(w, c)
        }
    }

    pub fn live(&self) -> (Present, i64) {
        let g = self.h.store.write().unwrap().snapshot().unwrap();
        (
            Present::new(view(&g, AsOf::Now)),
            self.h.store.last_commit(),
        )
    }

    /// Execute one step and answer as the reference does.
    pub fn exec(&self, s: &J) -> J {
        if let Some(c) = s.get("commit") {
            let tx = self.tx(Writer::Client, s["reasoner"] != json!(false));
            let (d, clock) = one_commit(c);
            reply(self.h.commit_with(&d, clock, &tx))
        } else if let Some(c) = s.get("ledger") {
            let tx = self.tx(Writer::Ledger, true);
            let (d, clock) = one_commit(c);
            reply(self.h.commit_with(&d, clock, &tx))
        } else if let Some(t) = s.get("drain") {
            self.drain(t.as_i64().unwrap())
        } else if let Some(h) = s.get("compact") {
            let h = h.as_i64().unwrap();
            if h > self.h.store.last_commit() {
                json!({ "ok": false, "refused": "future-horizon" })
            } else {
                self.h.store.compact(h).expect("a compaction");
                json!({ "ok": true })
            }
        } else if s.get("obligations").is_some() {
            let (live, _) = self.live();
            json!({ "obligations": live_obligations(&live).iter().map(ob_j).collect::<Vec<_>>() })
        } else if s.get("pending").is_some() {
            let (live, last) = self.live();
            let p = pending(&live, &self.codec, AsOf::Tx(last)).unwrap();
            json!({ "pending": p.iter().map(ob_j).collect::<Vec<_>>() })
        } else if s.get("verdicts").is_some() {
            let (live, last) = self.live();
            let rows = list_verdicts(
                &live,
                &self.codec,
                AsOf::Tx(last),
                &VerdictFilter::default(),
            )
            .unwrap();
            let vs: Vec<J> = rows
                .iter()
                .map(|r| {
                    let v = &r.verdict;
                    let mut o = json!({ "obligation": ob_j(&v.ob), "outcome": v.outcome.name(), "judgedAt": v.judged_at,
                        "limit": v.limit, "engine": v.engine, "current": r.current });
                    if let Some(c) = &v.cert {
                        o["certificate"] = json!(hex(c));
                    }
                    if let Some(n) = &v.note {
                        o["note"] = json!(n);
                    }
                    o
                })
                .collect();
            json!({ "verdicts": vs })
        } else if s.get("judge").is_some() {
            let (live, last) = self.live();
            let e = self.elpi();
            let js: Vec<J> = live_obligations(&live)
                .iter()
                .map(|o| {
                    let (out, steps) = e.judge_one(&live, AsOf::Tx(last), o).expect("a judgment");
                    let d = FrameView::build(&live, &self.codec, o, AsOf::Tx(last)).unwrap().digest();
                    json!({ "obligation": ob_j(o), "outcome": outcome_s(out), "steps": steps, "frameDigest": hex(&d) })
                })
                .collect();
            json!({ "judged": js })
        } else if s.get("frames").is_some() {
            let (live, last) = self.live();
            let fs: Vec<J> = live_obligations(&live)
                .iter()
                .map(|o| {
                    let f = FrameView::build(&live, &self.codec, o, AsOf::Tx(last)).unwrap();
                    let els: Vec<J> = f
                        .elements()
                        .iter()
                        .map(|e| element_j(&Element { tx: Interval { start: 0, end: None }, ..e.clone() }))
                        .collect();
                    // what scans of the view answer, in the All scope and in the Context of the obligation:
                    // checked against the elements the reference lists (`rustScans` is not a reply field)
                    let ids = |pat: &ScanPattern| -> Vec<J> {
                        f.scan(pat).map(|e| id_j(e.expect("a frame scan").id)).collect()
                    };
                    let scans = json!({ "all": ids(&ScanPattern::default()),
                        "ctx": ids(&ScanPattern { member_of: Some(o.ctx), ..ScanPattern::default() }) });
                    json!({ "obligation": ob_j(o), "frameDigest": hex(&f.digest()), "elements": els, "rustScans": scans })
                })
                .collect();
            json!({ "frames": fs })
        } else {
            panic!("unknown step {s}");
        }
    }

    fn drain(&self, t: i64) -> J {
        let ledger = self.tx(Writer::Ledger, false);
        let (live, last) = self.live();
        let e = self.elpi();
        // the judge records no steps, as the reference does (the steps of a Verdict are checked apart)
        let mut judge = |o: &Obligation| {
            let (out, _) = e.judge_one(&live, AsOf::Tx(last), o)?;
            Ok(Judgement {
                outcome: VOutcome::of_outcome(out),
                steps: 0,
                engine: "lean-elpi".into(),
                cert: None,
                note: None,
            })
        };
        let delta = drain(&live, &self.codec, AsOf::Tx(last), t, &mut judge).expect("a drain");
        let ops: Vec<J> = delta.iter().map(op_j).collect();
        match self.h.commit_with(&delta, t, &ledger) {
            Ok(_) => json!({ "ok": true, "delta": ops }),
            Err(vs) => {
                json!({ "ok": false, "violations": vs.iter().map(violation_j).collect::<Vec<_>>() })
            }
        }
    }
}

/// A step's result with its list-valued replies sorted: the order of a list is not part of a reply.
pub fn normalised(step: &J) -> J {
    let mut s = step.clone();
    if let Some(fs) = s.get_mut("frames").and_then(|f| f.as_array_mut()) {
        for f in fs {
            if let Some(o) = f.as_object_mut() {
                o.remove("rustScans");
            }
        }
    }
    for k in [
        "obligations",
        "pending",
        "verdicts",
        "delta",
        "judged",
        "frames",
    ] {
        if let Some(a) = s.get(k).and_then(|a| a.as_array()) {
            let mut strs: Vec<String> = a.iter().map(|j| j.to_string()).collect();
            strs.sort();
            s[k] = json!(strs);
        }
    }
    s
}
