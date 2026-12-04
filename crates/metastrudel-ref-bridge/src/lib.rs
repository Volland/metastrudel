//! Dev-only bridge to the Lean reference: one `metastrudel-ref serve` process
//! per test binary, line-delimited JSON (format 1, design D9).

pub mod diff;
pub mod gen;
pub mod reason_diff;

use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, OnceLock};

/// A `metastrudel-ref serve` process of its own: tests that ask from several
/// threads at once start one per thread. The process ends when it is dropped.
pub struct RefProcess {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl RefProcess {
    /// Start `metastrudel-ref serve` ([`ref_binary`]).
    pub fn start() -> RefProcess {
        let bin = ref_binary();
        let mut child = Command::new(&bin)
            .arg("serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("cannot start {} (run `lake build` in lean/): {e}", bin.display()));
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        RefProcess { child, stdin, stdout }
    }

    /// Send one request and return its reply.
    pub fn ask(&mut self, request: &serde_json::Value) -> serde_json::Value {
        writeln!(self.stdin, "{}", request).unwrap();
        self.stdin.flush().unwrap();
        let mut line = String::new();
        self.stdout.read_line(&mut line).unwrap();
        serde_json::from_str(&line).unwrap_or_else(|e| panic!("bad reply from metastrudel-ref: {e}: {line}"))
    }
}

impl Drop for RefProcess {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

static SERVE: OnceLock<Mutex<RefProcess>> = OnceLock::new();

/// The reference binary: `$METASTRUDEL_REF`, or the one `lake build` produces in this repository.
pub fn ref_binary() -> PathBuf {
    std::env::var_os("METASTRUDEL_REF")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../lean/.lake/build/bin/metastrudel-ref")
        })
}

fn serve() -> &'static Mutex<RefProcess> {
    SERVE.get_or_init(|| Mutex::new(RefProcess::start()))
}

/// Send one request to `metastrudel-ref serve` and return its reply.
// @tg: implements:: [[openspec:store#Generated differential testing]]
pub fn ask(request: &serde_json::Value) -> serde_json::Value {
    serve().lock().unwrap_or_else(|e| e.into_inner()).ask(request)
}
