//! `metastrudel query` (add-query-frontends task 7.4): run a SPARQL or Cypher query over a
//! durable store, in a scope and as of a time given by the request, and print the result as
//! SPARQL Results JSON or Cypher row JSON. The query text never selects a time
//! ([[tg.md/adr/0047-query-time-is-a-run-parameter]]).

use metastrudel_core::identity::blake3;
use metastrudel_core::store::{OpenDurable, Store};
use metastrudel_core::types::{AsOf, Id, Scope, Timestamp};
use metastrudel_engine::frontend::{explain, run_frontend, FrontendRunError, FrontendRunOptions};
use metastrudel_engine::frontend_config::{parse_lang, FrontendConfig};
use metastrudel_frontends::{CypherFrontend, Lang, SparqlFrontend};
use metastrudel_id::SystemClock;
use metastrudel_store_redb::RedbStore;
use std::path::PathBuf;
use std::sync::Arc;

pub const USAGE: &str = "usage: metastrudel query [--lang sparql|cypher] [--config FILE] \
--store PATH --home ID [--scope all|ID] [--as-of-tx T [--valid V]] [--explain] (QUERY | --file FILE)";

/// A failed command: the message for stderr and the process exit code.
#[derive(Debug)]
pub struct CliError {
    pub code: i32,
    pub message: String,
}

fn usage(msg: impl Into<String>) -> CliError {
    CliError { code: 2, message: format!("{}\n{USAGE}", msg.into()) }
}

fn fail(msg: impl Into<String>) -> CliError {
    CliError { code: 1, message: msg.into() }
}

/// What the command line asks for.
#[derive(Debug)]
pub struct QueryArgs {
    pub lang: Option<Lang>,
    pub config: Option<PathBuf>,
    pub store: PathBuf,
    pub home: Id,
    pub scope: Scope,
    pub as_of: AsOf,
    pub explain: bool,
    pub source: String,
}

fn parse_id(s: &str) -> Result<Id, CliError> {
    let r = match s.strip_prefix("0x") {
        Some(h) => u128::from_str_radix(h, 16),
        None => s.parse::<u128>(),
    };
    r.map(Id).map_err(|_| usage(format!("not an id: `{s}` (decimal or 0x hex)")))
}

fn parse_time(s: &str) -> Result<Timestamp, CliError> {
    s.parse::<Timestamp>().map_err(|_| usage(format!("not a timestamp: `{s}`")))
}

/// Parse `query` and its arguments (the program name and the word `query` already dropped).
pub fn parse_query_args(args: &[String]) -> Result<QueryArgs, CliError> {
    let (mut lang, mut config, mut store, mut home) = (None, None, None, None);
    let (mut scope, mut tx, mut valid, mut explain_flag) = (Scope::All, None, None, false);
    let (mut file, mut text): (Option<PathBuf>, Option<String>) = (None, None);
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut value = |name: &str| -> Result<String, CliError> {
            it.next().cloned().ok_or_else(|| usage(format!("{name} needs a value")))
        };
        match a.as_str() {
            "--lang" => lang = Some(parse_lang(&value("--lang")?).map_err(|e| usage(e.0))?),
            "--config" => config = Some(PathBuf::from(value("--config")?)),
            "--store" => store = Some(PathBuf::from(value("--store")?)),
            "--home" => home = Some(parse_id(&value("--home")?)?),
            "--scope" => {
                let v = value("--scope")?;
                scope = if v == "all" { Scope::All } else { Scope::Ctx(parse_id(&v)?) };
            }
            "--as-of-tx" => tx = Some(parse_time(&value("--as-of-tx")?)?),
            "--valid" => valid = Some(parse_time(&value("--valid")?)?),
            "--explain" => explain_flag = true,
            "--file" => file = Some(PathBuf::from(value("--file")?)),
            s if s.starts_with("--") => return Err(usage(format!("unknown option `{s}`"))),
            _ => {
                if text.replace(a.clone()).is_some() {
                    return Err(usage("more than one query text"));
                }
            }
        }
    }
    let as_of = match (tx, valid) {
        (None, None) => AsOf::Now,
        (Some(t), None) => AsOf::Tx(t),
        (Some(t), Some(v)) => AsOf::Bitemporal { valid: v, tx: t },
        (None, Some(_)) => return Err(usage("--valid needs --as-of-tx")),
    };
    let source = match (file, text) {
        (Some(_), Some(_)) => return Err(usage("give the query as text or as --file, not both")),
        (Some(f), None) => std::fs::read_to_string(&f)
            .map_err(|e| fail(format!("{}: {e}", f.display())))?,
        (None, Some(t)) => t,
        (None, None) => return Err(usage("no query")),
    };
    Ok(QueryArgs {
        lang,
        config,
        store: store.ok_or_else(|| usage("--store is required"))?,
        home: home.ok_or_else(|| usage("--home is required"))?,
        scope,
        as_of,
        explain: explain_flag,
        source,
    })
}

/// The language of a request: `--lang`, else `[frontend] impl` of the configuration file.
pub fn resolve_lang(a: &QueryArgs) -> Result<Lang, CliError> {
    if let Some(l) = a.lang {
        return Ok(l);
    }
    if let Some(p) = &a.config {
        let text = std::fs::read_to_string(p).map_err(|e| fail(format!("{}: {e}", p.display())))?;
        if let Some(c) = FrontendConfig::from_toml(&text).map_err(|e| fail(e.0))? {
            return Ok(c.lang);
        }
    }
    Err(usage("no language: give --lang or a config with `[frontend] impl`"))
}

/// Run the whole command line (without the program name) and return what to print.
pub fn run(args: &[String]) -> Result<String, CliError> {
    match args.first().map(String::as_str) {
        Some("query") => run_query(&parse_query_args(&args[1..])?),
        _ => Err(usage("unknown command")),
    }
}

// @tg: implements:: [[openspec:frontends#Requests carry scope and time]]
pub fn run_query(a: &QueryArgs) -> Result<String, CliError> {
    let lang = resolve_lang(a)?;
    if !a.store.exists() {
        return Err(fail(format!("{}: no such store", a.store.display())));
    }
    let (store, _) = RedbStore::open(&a.store, Arc::new(SystemClock), blake3)
        .map_err(|e| fail(format!("{}: {e:?}", a.store.display())))?;
    let view = store.view(a.as_of).map_err(|e| fail(format!("view: {e:?}")))?;
    if a.explain {
        let not_ready = || fail("front-end is not ready");
        let compiled = match lang {
            Lang::Sparql => SparqlFrontend::new().map_err(|_| not_ready())?.compile_request(&a.source, a.home, &view),
            Lang::Cypher => CypherFrontend::new().map_err(|_| not_ready())?.compile_request(&a.source, a.home, &view),
        }
        .map_err(|e| fail(format!("{e:?}")))?;
        return Ok(explain(&compiled, a.home));
    }
    let out = run_frontend(lang, &a.source, a.home, a.scope, &view, FrontendRunOptions::default())
        .map_err(|e| match e {
            FrontendRunError::Compile(e) => fail(format!("compile error: {e:?}")),
            FrontendRunError::Engine(e) => fail(format!("engine error: {e:?}")),
            FrontendRunError::Run(e) => fail(format!("run error: {e:?}")),
        })?;
    Ok(out.to_json().to_string())
}
