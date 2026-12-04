//! Child processes for the durable tests (design D8): the test binary runs
//! itself again with `METASTRUDEL_DURABLE_CHILD=<job>\n<dir>`, and the child
//! enters `run_all_durable`, which hands it here. A child prints
//! `child: ok <what>` after each step it finishes and never returns.
use crate::durable::DurableFixture;
use crate::suite::{atom, ScriptedClock, PERSON};
use metastrudel_core::identity::blake3;
use metastrudel_core::prelude as p;
use metastrudel_core::store::durable::OpenDurable;
use metastrudel_core::*;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::mpsc::{channel, Receiver};
use std::sync::OnceLock;
use std::time::Duration;

/// The environment variable that makes a test binary a child.
pub const CHILD_ENV: &str = "METASTRUDEL_DURABLE_CHILD";

static TEST_NAME: OnceLock<Option<String>> = OnceLock::new();

/// Remember the name of the test that runs the suite (the thread's name under libtest).
pub fn remember_test_name() {
    TEST_NAME.get_or_init(|| std::thread::current().name().filter(|n| *n != "main").map(str::to_string));
}

/// The id of the n-th Atom a child commits.
pub fn child_atom(n: u64) -> Id {
    Id(90_000 + n as u128)
}

/// Commit `d` at `at` with no checker.
pub fn commit_ops<S: Store>(s: &S, clock: &ScriptedClock, d: &[Op], at: Timestamp) -> Result<CommitResult, CommitError> {
    clock.set(at);
    let mut tx = s.write().map_err(CommitError::Storage)?;
    for op in d {
        match op {
            Op::Assert(n) => tx.put(n.clone()),
            Op::Retract(x) => tx.retract(*x),
        }
    }
    kernel::commit(tx, &store::NoopChecker)
}

fn say(m: &str) {
    println!("child: ok {m}");
    let _ = std::io::stdout().flush();
}

/// Run a child's job; never returns.
pub fn child_main<F: DurableFixture>(f: &F, spec: &str) -> ! {
    let (job, dir) = spec.split_once('\n').expect("child spec");
    let dir = Path::new(dir);
    let clock = ScriptedClock::new(0);
    let opts = match job {
        "retain" => metastrudel_core::store::durable::OpenOptions {
            retention: crate::durable_retention::policy_crash_policy(),
            ..Default::default()
        },
        _ => Default::default(),
    };
    let (s, _) = f.open_with(dir, clock.clone(), blake3, opts).unwrap_or_else(|e| panic!("child open: {e}"));
    say("open");
    match job {
        "hold" => {}
        "commits" => {
            commit_ops(&s, &clock, &[atom(PERSON, p::ROOT, p::TYPE)], 10).unwrap();
            say("schema");
            for n in 0.. {
                commit_ops(&s, &clock, &[atom(child_atom(n), p::ROOT, PERSON)], 20 + n as Timestamp).unwrap();
                say(&n.to_string());
            }
        }
        "retain" => {
            clock.set(3);
            let _ = s.apply_retention();
            say("done");
        }
        "script" => crate::crash::child_script(&s, &clock, &crate::crash::script(), say),
        "compaction" => crate::crash::child_script(&s, &clock, &crate::crash::compaction_script(), say),
        other => panic!("unknown child job {other}"),
    }
    loop {
        std::thread::sleep(Duration::from_secs(1));
    }
}

/// A running child process.
pub struct Child {
    proc: std::process::Child,
    lines: Receiver<String>,
}

impl Child {
    /// Start a child on `dir`, or `None` when the suite does not run from a
    /// named test (the caller skips with a message).
    pub fn spawn(job: &str, dir: &Path) -> Option<Child> {
        let name = TEST_NAME.get().cloned().flatten()?;
        let mut proc = Command::new(std::env::current_exe().ok()?)
            .args([name.as_str(), "--exact", "--nocapture", "--test-threads=1"])
            .env(CHILD_ENV, format!("{job}\n{}", dir.display()))
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .ok()?;
        let out = proc.stdout.take()?;
        let (tx, lines) = channel();
        std::thread::spawn(move || {
            for l in BufReader::new(out).lines().map_while(Result::ok) {
                // libtest's "test <name> ... " has no newline, so the first one is mid-line
                if let Some(m) = l.split_once("child: ok ").map(|(_, m)| m) {
                    if tx.send(m.to_string()).is_err() {
                        break;
                    }
                }
            }
        });
        Some(Child { proc, lines })
    }

    /// Wait for the child's next acknowledgement.
    pub fn next(&self) -> String {
        self.lines.recv_timeout(Duration::from_secs(120)).expect("the child acknowledges")
    }

    /// Wait until the child acknowledges `what`; returns every acknowledgement seen.
    pub fn wait_for(&self, what: &str) -> Vec<String> {
        let mut seen = Vec::new();
        loop {
            let m = self.next();
            seen.push(m.clone());
            if m == what {
                return seen;
            }
        }
    }

    /// Kill the child (SIGKILL on Unix) and reap it; returns the
    /// acknowledgements it printed before it died.
    pub fn kill(mut self) -> Vec<String> {
        let _ = self.proc.kill();
        let _ = self.proc.wait();
        self.lines.try_iter().collect()
    }
}

impl Drop for Child {
    fn drop(&mut self) {
        let _ = self.proc.kill();
        let _ = self.proc.wait();
    }
}
