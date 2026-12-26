//! The SPARQL and Cypher front-ends (`add-query-frontends`, design D2).
//!
//! A front-end is a read-only translator into a Metastrudel DSL program
//! (ADR 0065). Lexers, parsers, `translate`, `lift`, the projections and the
//! reference evaluators are total Lean functions in `lean/Metastrudel/Frontend/`;
//! this crate marshals byte buffers to and from the Lean exports, builds the
//! name table from a view, runs the Compiled program unstored (ADR 0089),
//! applies request modifiers and serialises results. It depends only on
//! `metastrudel-core`, `metastrudel-codec` and `metastrudel-lean-sys`.

pub mod ffi;
pub mod format;
pub mod rows;
pub mod types;

pub use types::{
    CompileError, Compiled, Construct, Dir, ErrorKind, FrontendError, Lang, Limits, Modifiers, Pos,
    ResultRow, ResultShape, RunError, RunErrorKind, Span,
};

use metastrudel_codec::LeanCodec;
use metastrudel_core::query::{
    Clause, Codec, CodecError, CodecErrorCode, CodecFailure, ErrorAt, Frontend, Goal, Hints, Local,
    NameEntry, Program, QueryGraph, Term as QTerm,
};
use metastrudel_core::store::ReadView;
use metastrudel_core::types::{Id, NewElement};
use metastrudel_lean_sys::{self as sys, Pool};

/// Map a [`CompileError`] into [`CodecFailure`] for the M2 [`Frontend`] trait.
fn to_codec_failure(err: CompileError) -> CodecFailure {
    match err {
        CompileError::Codec(f) => f,
        CompileError::Store(_) => CodecFailure::Internal,
        CompileError::Frontend(e) => {
            let code = match e.kind {
                ErrorKind::Syntax => CodecErrorCode::ParseError,
                ErrorKind::Unsupported | ErrorKind::ReadOnly | ErrorKind::NotExpressible => {
                    CodecErrorCode::UnsupportedConstruct
                }
                ErrorKind::UnknownName => CodecErrorCode::UnknownName,
                ErrorKind::AmbiguousName => CodecErrorCode::AmbiguousName,
                ErrorKind::UnsupportedLiteral | ErrorKind::LiteralOutOfBounds => {
                    CodecErrorCode::BadValue
                }
                ErrorKind::Limit => CodecErrorCode::TooLarge,
                ErrorKind::ValueClass
                | ErrorKind::NotWellDesigned
                | ErrorKind::OptionalVarInAbsence
                | ErrorKind::UndefinedVariable
                | ErrorKind::OrderByUnprojected => CodecErrorCode::UnsupportedConstruct,
            };
            CodecFailure::Codec(CodecError {
                code,
                at: ErrorAt::Pos { line: e.span.start.line, col: e.span.start.col },
                detail: e.message,
            })
        }
    }
}

/// Shared implementation behind [`SparqlFrontend`] and [`CypherFrontend`].
#[derive(Clone, Copy)]
struct InnerFrontend {
    lang: Lang,
    pool: &'static Pool,
}

impl InnerFrontend {
    fn new(lang: Lang) -> Result<Self, sys::StartError> {
        Ok(Self { lang, pool: sys::pool()? })
    }

    fn with_pool(lang: Lang, pool: &'static Pool) -> Self {
        Self { lang, pool }
    }

    fn codec(&self) -> LeanCodec {
        LeanCodec::with_pool(self.pool)
    }

    // @tg: implements:: [[openspec:frontends#Front-ends translate into the DSL]]
    // @tg: implements:: [[openspec:frontends#Names resolve to one Element]]
    // @tg: implements:: [[openspec:frontends#Front-ends are read-only]]
    /// Compile a request against `view`, resolving `q:Name` atoms in `home` and
    /// value classes in `view` without committing anything.
    fn compile_request(
        &self,
        src: &str,
        home: Id,
        view: &impl ReadView,
    ) -> Result<Compiled, CompileError> {
        // Phase 1–2 check & name collection in Lean before reading the view.
        let _mentioned = ffi::names(self.pool, self.lang, src)?;
        let name_table = metastrudel_codec::names(view, home)?;
        let vcs = ffi::value_classes(view)?;
        ffi::compile(self.pool, self.lang, home, &name_table, &vcs, src)
    }

    // @tg: implements:: [[openspec:frontends#Storing a Compiled query is explicit]]
    /// Encode a [`Compiled`] query into `q:` Elements in `home` ready for one commit
    /// (storing is always an explicit request, ADR 0089).
    fn store_compiled(
        &self,
        compiled: &Compiled,
        home: Id,
    ) -> Result<(Id, Vec<NewElement>), CodecFailure> {
        let els = self.codec().encode(home, &compiled.program, &compiled.locals)?;
        let root = metastrudel_codec::root_of(&els).ok_or(CodecFailure::Internal)?;
        Ok((root, els))
    }

    fn compile_with_table(
        &self,
        src: &str,
        names: &[NameEntry],
        value_classes: &[Id],
        home: Id,
    ) -> Result<Compiled, CompileError> {
        ffi::compile(self.pool, self.lang, home, names, value_classes, src)
    }

    // @tg: implements:: [[openspec:frontends#Rendering outside the image]]
    // @tg: implements:: [[openspec:frontends#Printing back]]
    /// A text of the language that compiles in `home` to this very query.
    fn render_compiled(
        &self,
        compiled: &Compiled,
        home: Id,
        names: &[NameEntry],
    ) -> Result<String, CompileError> {
        ffi::render(self.pool, self.lang, home, names, compiled)
    }

    fn trait_parse(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        let c = self
            .compile_with_table(src, names, &[], home)
            .map_err(to_codec_failure)?;
        let hints = vec![String::new(); c.program.clauses.len()];
        Ok((c.program, c.locals, hints))
    }

    fn trait_compile(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Id, Vec<NewElement>, Hints), CodecFailure> {
        let (program, locals, hints) = self.trait_parse(src, names, home)?;
        let els = self.codec().encode(home, &program, &locals)?;
        let root = metastrudel_codec::root_of(&els).ok_or(CodecFailure::Internal)?;
        Ok((root, els, hints))
    }

    fn trait_render(&self, q: &QueryGraph, names: &[NameEntry]) -> Result<String, CodecFailure> {
        let (program, locals) = self.codec().decode(q)?;
        let entry = program
            .clauses
            .last()
            .map(|c| c.pred)
            .unwrap_or(Id(0));
        let arity = program
            .clauses
            .last()
            .map(|c| c.args.len())
            .unwrap_or(0);
        let ncols = arity / 2;
        let shape = ResultShape {
            columns: (0..ncols).map(|i| (format!("v{i}"), i)).collect(),
            lang: self.lang,
        };
        let compiled = Compiled {
            program,
            entry,
            locals,
            shape,
            modifiers: Modifiers::default(),
        };
        self.render_compiled(&compiled, q.home, names)
            .map_err(to_codec_failure)
    }
}

// @tg: implements:: [[openspec:frontends#Front-end queries run unstored]]
/// Build the single query clause `q(B1, V1, …, Bn, Vn) :- entry(B1, V1, …, Bn, Vn)`
/// for an unstored run over `compiled.program` as a supplied rule base (design D12, interface A10).
pub fn query_clause(compiled: &Compiled) -> Clause {
    let arity = 2 * compiled.shape.columns.len();
    let vars: Vec<QTerm> = (0..arity as u32).map(QTerm::Var).collect();
    Clause {
        pred: Id(0),
        args: vars.clone(),
        body: vec![Goal::Call(compiled.entry, vars)],
    }
}

/// The SPARQL 1.1 subset front-end (design D2).
#[derive(Clone, Copy)]
pub struct SparqlFrontend(InnerFrontend);

impl SparqlFrontend {
    pub fn new() -> Result<Self, sys::StartError> {
        Ok(Self(InnerFrontend::new(Lang::Sparql)?))
    }

    pub fn with_pool(pool: &'static Pool) -> Self {
        Self(InnerFrontend::with_pool(Lang::Sparql, pool))
    }

    pub fn compile_request(
        &self,
        src: &str,
        home: Id,
        view: &impl ReadView,
    ) -> Result<Compiled, CompileError> {
        self.0.compile_request(src, home, view)
    }

    pub fn compile_with_table(
        &self,
        src: &str,
        names: &[NameEntry],
        value_classes: &[Id],
        home: Id,
    ) -> Result<Compiled, CompileError> {
        self.0.compile_with_table(src, names, value_classes, home)
    }

    pub fn store_compiled(
        &self,
        compiled: &Compiled,
        home: Id,
    ) -> Result<(Id, Vec<NewElement>), CodecFailure> {
        self.0.store_compiled(compiled, home)
    }

    pub fn render_compiled(
        &self,
        compiled: &Compiled,
        home: Id,
        names: &[NameEntry],
    ) -> Result<String, CompileError> {
        self.0.render_compiled(compiled, home, names)
    }
}

impl Frontend for SparqlFrontend {
    fn parse(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        self.0.trait_parse(src, names, home)
    }

    fn compile(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Id, Vec<NewElement>, Hints), CodecFailure> {
        self.0.trait_compile(src, names, home)
    }

    fn render(&self, q: &QueryGraph, names: &[NameEntry]) -> Result<String, CodecFailure> {
        self.0.trait_render(q, names)
    }
}

/// The openCypher 9 subset front-end (design D2).
#[derive(Clone, Copy)]
pub struct CypherFrontend(InnerFrontend);

impl CypherFrontend {
    pub fn new() -> Result<Self, sys::StartError> {
        Ok(Self(InnerFrontend::new(Lang::Cypher)?))
    }

    pub fn with_pool(pool: &'static Pool) -> Self {
        Self(InnerFrontend::with_pool(Lang::Cypher, pool))
    }

    pub fn compile_request(
        &self,
        src: &str,
        home: Id,
        view: &impl ReadView,
    ) -> Result<Compiled, CompileError> {
        self.0.compile_request(src, home, view)
    }

    pub fn compile_with_table(
        &self,
        src: &str,
        names: &[NameEntry],
        value_classes: &[Id],
        home: Id,
    ) -> Result<Compiled, CompileError> {
        self.0.compile_with_table(src, names, value_classes, home)
    }

    pub fn store_compiled(
        &self,
        compiled: &Compiled,
        home: Id,
    ) -> Result<(Id, Vec<NewElement>), CodecFailure> {
        self.0.store_compiled(compiled, home)
    }

    pub fn render_compiled(
        &self,
        compiled: &Compiled,
        home: Id,
        names: &[NameEntry],
    ) -> Result<String, CompileError> {
        self.0.render_compiled(compiled, home, names)
    }
}

impl Frontend for CypherFrontend {
    fn parse(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        self.0.trait_parse(src, names, home)
    }

    fn compile(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Id, Vec<NewElement>, Hints), CodecFailure> {
        self.0.trait_compile(src, names, home)
    }

    fn render(&self, q: &QueryGraph, names: &[NameEntry]) -> Result<String, CodecFailure> {
        self.0.trait_render(q, names)
    }
}
