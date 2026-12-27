//! The Lean worker pool (design D9, ADR 0088): every call into Lean runs on a
//! pool worker while the Rust caller blocks.
//!
//! The pool has `min(4, cores)` workers by default, each on a 64 MiB stack. The
//! first is the reserved worker: it calls `metastrudel_init` before anything
//! else, and then serves only [`Lane::Reserved`] (commit-path checks and codec
//! calls), so that work never waits behind an offline solve. The others serve
//! [`Lane::Offline`]. With one worker in total, both lanes share it.
//!
//! The pool checks `metastrudel_abi_version() = ABI_VERSION` before `init` and
//! refuses to start otherwise. A worker registers with the Lean runtime on its
//! first call (`ensure_thread` in the C shim). A panic inside a job is caught on
//! the worker and returned as [`CallError::Internal`], so it never unwinds into
//! Lean or past the pool.
//!
//! A job may call the pool again: a host callback runs on the worker of its
//! solve, and may need the codec. Such a call runs at once on that worker,
//! whatever its lane, because the worker would otherwise wait for itself.

use crate::{
    call_raw, metastrudel_init, EntryPoint, ABI_VERSION, STATUS_CODEC_ERROR, STATUS_FRONTEND_ERROR,
    STATUS_MALFORMED, STATUS_NOT_READY, STATUS_OK,
};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, AtomicU8, Ordering};
use std::sync::mpsc::{channel, sync_channel, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;

/// The stack of every pool worker: deep terms recurse in Lean.
pub const WORKER_STACK: usize = 64 * 1024 * 1024;

/// Which workers may run a job.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lane {
    /// Commit-path checks and codec calls: the reserved worker.
    // @tg: implements:: [[openspec:reasoning#Commit path has a reserved worker]]
    Reserved,
    /// Solves and offline judgments: the other workers.
    Offline,
}

/// Why a call through the pool failed: the statuses 1–4 of the codec ABI.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CallError {
    /// Status 1: the codec rejected the input; the buffer holds the error payload.
    Codec(Vec<u8>),
    /// Status 2: the request was malformed or over a limit.
    Malformed,
    /// Status 3: the Lean runtime is not ready.
    NotReady,
    /// Status 4, any unknown status, or a panic inside the job.
    Internal,
    /// Status 5: a front-end compile or render error; the buffer holds the error payloads.
    Frontend(Vec<u8>),
}

impl CallError {
    /// The response of an entry point as a result.
    pub fn from_status(status: i32, bytes: Vec<u8>) -> Result<Vec<u8>, CallError> {
        match status {
            STATUS_OK => Ok(bytes),
            STATUS_CODEC_ERROR => Err(CallError::Codec(bytes)),
            STATUS_MALFORMED => Err(CallError::Malformed),
            STATUS_NOT_READY => Err(CallError::NotReady),
            STATUS_FRONTEND_ERROR => Err(CallError::Frontend(bytes)),
            _ => Err(CallError::Internal),
        }
    }
}

/// Why the pool did not start.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum StartError {
    /// The linked library has another ABI version; `init` was not called.
    AbiMismatch { found: u32 },
    /// `metastrudel_init` returned this status (3 once finalised, 4 on a failing initialiser).
    Init(i32),
    /// A worker thread could not be spawned.
    Spawn,
}

/// How to start a pool.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Workers in total, the reserved one included (at least 1).
    pub workers: usize,
    /// The ABI version probe; a stub can stand in for the library's.
    pub abi_version: fn() -> u32,
}

impl Default for Config {
    fn default() -> Self {
        let cores = thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
        Config { workers: cores.min(4), abi_version: crate::abi_version }
    }
}

type Job = Box<dyn FnOnce() + Send>;

thread_local! {
    /// The pool this thread is a worker of; 0 on every other thread.
    static WORKER_OF: Cell<u64> = const { Cell::new(0) };
}

static NEXT_POOL: AtomicU64 = AtomicU64::new(1);

/// The Lean worker pool. Dropping it closes the queues, and idle workers exit.
pub struct Pool {
    id: u64,
    reserved: Sender<Job>,
    offline: Sender<Job>,
    offline_workers: usize,
}

impl Pool {
    /// Checks the ABI version, starts the reserved worker, which initialises the
    /// runtime, then the offline workers.
    pub fn start(config: Config) -> Result<Pool, StartError> {
        let found = (config.abi_version)();
        if found != ABI_VERSION {
            return Err(StartError::AbiMismatch { found });
        }
        let workers = config.workers.max(1);
        let id = NEXT_POOL.fetch_add(1, Ordering::Relaxed);
        let (reserved_tx, reserved_rx) = channel::<Job>();
        let (offline_tx, offline_rx) = channel::<Job>();
        let offline_rx = Arc::new(Mutex::new(offline_rx));

        // The reserved worker initialises the runtime, then serves its lane
        // (and the offline lane too when it is the only worker).
        let (init_tx, init_rx) = sync_channel::<i32>(1);
        let shared = (workers == 1).then(|| offline_rx.clone());
        spawn(id, "metastrudel-lean-reserved", move || {
            // SAFETY: init is safe in every state; it serialises on the shim's mutex.
            let rc = unsafe { metastrudel_init() };
            let _ = init_tx.send(rc);
            if rc != STATUS_OK {
                return;
            }
            match shared {
                None => serve(&reserved_rx),
                Some(off) => serve_both(&reserved_rx, &off),
            }
        })?;
        match init_rx.recv() {
            Ok(STATUS_OK) => {}
            Ok(rc) => return Err(StartError::Init(rc)),
            Err(_) => return Err(StartError::Init(crate::STATUS_INTERNAL)),
        }

        let offline_workers = workers - 1;
        for i in 0..offline_workers {
            let rx = offline_rx.clone();
            spawn(id, &format!("metastrudel-lean-{i}"), move || loop {
                let job = match rx.lock() {
                    Ok(r) => r.recv(),
                    Err(_) => return,
                };
                match job {
                    Ok(job) => job(),
                    Err(_) => return,
                }
            })?;
        }
        Ok(Pool { id, reserved: reserved_tx, offline: offline_tx, offline_workers })
    }

    /// Workers that serve the offline lane (the reserved one is not counted).
    pub fn offline_workers(&self) -> usize {
        self.offline_workers
    }

    /// Whether the calling thread is a worker of this pool: a job is calling back.
    // @tg: implements:: [[decisions#A pool worker runs its own nested calls]]
    fn on_worker(&self) -> bool {
        WORKER_OF.get() == self.id
    }

    /// Runs `f` on a worker of `lane` and blocks until it returns. A panic in `f`
    /// is [`CallError::Internal`]. Called from a job of this pool, it runs `f` there.
    pub fn run<R, F>(&self, lane: Lane, f: F) -> Result<R, CallError>
    where
        R: Send + 'static,
        F: FnOnce() -> R + Send + 'static,
    {
        if self.on_worker() {
            return catch_unwind(AssertUnwindSafe(f)).map_err(|_| CallError::Internal);
        }
        let (tx, rx) = sync_channel::<Result<R, CallError>>(1);
        let job: Job = Box::new(move || {
            let r = catch_unwind(AssertUnwindSafe(f)).map_err(|_| CallError::Internal);
            let _ = tx.send(r);
        });
        let queue = match lane {
            Lane::Reserved => &self.reserved,
            Lane::Offline => &self.offline,
        };
        queue.send(job).map_err(|_| CallError::Internal)?;
        rx.recv().unwrap_or(Err(CallError::Internal))
    }

    /// Like [`Pool::run`], but the wait for a worker can be given up: while the job is still
    /// queued, `give_up` is asked every few milliseconds, and when it says yes the job is
    /// withdrawn (it will never run) and `Ok(None)` comes back. A job that a worker has
    /// started is waited for to the end, however `give_up` answers: a running slice is
    /// bounded by its step grant. A panic in `f` is [`CallError::Internal`].
    // @tg: implements:: [[openspec:reasoning#Lean runtime threading]]
    pub fn run_until<R, F>(&self, lane: Lane, give_up: &dyn Fn() -> bool, f: F) -> Result<Option<R>, CallError>
    where
        R: Send + 'static,
        F: FnOnce() -> R + Send + 'static,
    {
        if self.on_worker() {
            return self.run(lane, f).map(Some);
        }
        const QUEUED: u8 = 0;
        const STARTED: u8 = 1;
        const WITHDRAWN: u8 = 2;
        let state = Arc::new(AtomicU8::new(QUEUED));
        let (tx, rx) = sync_channel::<Result<R, CallError>>(1);
        let st = state.clone();
        let job: Job = Box::new(move || {
            // a withdrawn job never runs
            if st.compare_exchange(QUEUED, STARTED, Ordering::AcqRel, Ordering::Acquire).is_err() {
                return;
            }
            let r = catch_unwind(AssertUnwindSafe(f)).map_err(|_| CallError::Internal);
            let _ = tx.send(r);
        });
        let queue = match lane {
            Lane::Reserved => &self.reserved,
            Lane::Offline => &self.offline,
        };
        queue.send(job).map_err(|_| CallError::Internal)?;
        loop {
            match rx.recv_timeout(std::time::Duration::from_millis(2)) {
                Ok(r) => return r.map(Some),
                Err(RecvTimeoutError::Timeout) => {
                    if give_up() && state.compare_exchange(QUEUED, WITHDRAWN, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                        return Ok(None);
                    }
                }
                Err(RecvTimeoutError::Disconnected) => return Err(CallError::Internal),
            }
        }
    }

    /// Calls a codec entry point on a worker of `lane` and maps its status.
    pub fn call(&self, lane: Lane, f: EntryPoint, req: Vec<u8>) -> Result<Vec<u8>, CallError> {
        // SAFETY: `f` is an entry point of the shim (or a stub with its signature),
        // and `req` lives until the call returns.
        let (status, bytes) = self.run(lane, move || unsafe { call_raw(f, &req) })?;
        CallError::from_status(status, bytes)
    }
}

fn spawn(pool: u64, name: &str, f: impl FnOnce() + Send + 'static) -> Result<(), StartError> {
    thread::Builder::new()
        .name(name.to_string())
        .stack_size(WORKER_STACK)
        .spawn(move || {
            WORKER_OF.set(pool);
            f()
        })
        .map(|_| ())
        .map_err(|_| StartError::Spawn)
}

fn serve(rx: &Receiver<Job>) {
    while let Ok(job) = rx.recv() {
        job();
    }
}

/// The single worker of a one-worker pool: reserved jobs first, then offline ones.
fn serve_both(reserved: &Receiver<Job>, offline: &Mutex<Receiver<Job>>) {
    use std::sync::mpsc::RecvTimeoutError;
    use std::time::Duration;
    loop {
        while let Ok(job) = reserved.try_recv() {
            job();
        }
        let next = match offline.lock() {
            Ok(r) => r.recv_timeout(Duration::from_millis(1)),
            Err(_) => return,
        };
        match next {
            Ok(job) => job(),
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => {
                serve(reserved);
                return;
            }
        }
    }
}

static GLOBAL: OnceLock<Result<Pool, StartError>> = OnceLock::new();

/// The process-wide pool, started on first use with [`Config::default`].
pub fn pool() -> Result<&'static Pool, StartError> {
    GLOBAL.get_or_init(|| Pool::start(Config::default())).as_ref().map_err(Clone::clone)
}
