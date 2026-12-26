//! Mirror types of `lean/Metastrudel/Frontend/Common.lean`.

use metastrudel_core::query::{CodecFailure, Local, Program};
use metastrudel_core::store::StoreError;
use metastrudel_core::types::{Id, Term as ElTerm};
use std::fmt;

/// The source language of a front-end query (Lean `Frontend.Lang`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lang {
    /// The SPARQL 1.1 subset of the spec requirement SPARQL subset.
    Sparql,
    /// The openCypher 9 subset of the spec requirement Cypher subset.
    Cypher,
}

impl Lang {
    /// The tag the Lean exports use for the language.
    pub fn tag(self) -> u8 {
        match self {
            Lang::Sparql => 0,
            Lang::Cypher => 1,
        }
    }

    pub fn from_tag(tag: u128) -> Option<Lang> {
        match tag {
            0 => Some(Lang::Sparql),
            1 => Some(Lang::Cypher),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Lang::Sparql => "sparql",
            Lang::Cypher => "cypher",
        }
    }
}

// @tg: implements:: [[openspec:frontends#Compile errors]]
// @tg: implements:: [[openspec:frontends#Compile error kinds]]
/// The fourteen kinds of a compile failure (Lean `Frontend.ErrorKind`, in `ErrorKind.all` order).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorKind {
    Syntax,
    Unsupported,
    ReadOnly,
    UnknownName,
    AmbiguousName,
    ValueClass,
    UnsupportedLiteral,
    LiteralOutOfBounds,
    NotWellDesigned,
    OptionalVarInAbsence,
    UndefinedVariable,
    OrderByUnprojected,
    Limit,
    NotExpressible,
}

impl ErrorKind {
    pub const ALL: [ErrorKind; 14] = [
        ErrorKind::Syntax,
        ErrorKind::Unsupported,
        ErrorKind::ReadOnly,
        ErrorKind::UnknownName,
        ErrorKind::AmbiguousName,
        ErrorKind::ValueClass,
        ErrorKind::UnsupportedLiteral,
        ErrorKind::LiteralOutOfBounds,
        ErrorKind::NotWellDesigned,
        ErrorKind::OptionalVarInAbsence,
        ErrorKind::UndefinedVariable,
        ErrorKind::OrderByUnprojected,
        ErrorKind::Limit,
        ErrorKind::NotExpressible,
    ];

    pub fn from_index(i: usize) -> Option<ErrorKind> {
        Self::ALL.get(i).copied()
    }

    pub fn name(self) -> &'static str {
        match self {
            ErrorKind::Syntax => "syntax",
            ErrorKind::Unsupported => "unsupported",
            ErrorKind::ReadOnly => "read-only",
            ErrorKind::UnknownName => "unknown-name",
            ErrorKind::AmbiguousName => "ambiguous-name",
            ErrorKind::ValueClass => "value-class",
            ErrorKind::UnsupportedLiteral => "unsupported-literal",
            ErrorKind::LiteralOutOfBounds => "literal-out-of-bounds",
            ErrorKind::NotWellDesigned => "not-well-designed",
            ErrorKind::OptionalVarInAbsence => "optional-var-in-absence",
            ErrorKind::UndefinedVariable => "undefined-variable",
            ErrorKind::OrderByUnprojected => "order-by-unprojected",
            ErrorKind::Limit => "limit",
            ErrorKind::NotExpressible => "not-expressible",
        }
    }
}

/// The closed list of construct names of design D3 and D9, in Lean `Construct.all` order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Construct {
    // SPARQL Update (read-only)
    Insert,
    Delete,
    Load,
    Clear,
    Create,
    Drop,
    Copy,
    Move,
    Add,
    // SPARQL unsupported
    Construct,
    Describe,
    From,
    FromNamed,
    GroupBy,
    Having,
    SelectExpression,
    Aggregate,
    Bind,
    Values,
    Service,
    Subquery,
    PathStar,
    PathPlus,
    PathOpt,
    PathNeg,
    Collection,
    BlankPropertyList,
    Function,
    Arithmetic,
    UnaryMinus,
    In,
    OrderExpression,
    VariableClass,
    OptionalInMinus,
    QuotedTriple,
    // Cypher writes (read-only)
    Merge,
    Set,
    Detach,
    Remove,
    Foreach,
    LoadCsv,
    // Cypher unsupported
    With,
    Unwind,
    Call,
    Use,
    Explain,
    Profile,
    NamedPath,
    Count,
    Collect,
    Sum,
    Avg,
    Min,
    Max,
    VariableLength,
    ShortestPath,
    List,
    MapExpression,
    Case,
    StringPredicate,
    Regex,
    Parameter,
    Xor,
    ExistsSubquery,
    LabelExpression,
    ReturnExpression,
    // not-expressible (design D9)
    Recursion,
    Pi,
    Hypothetical,
    Cut,
    NonFlagEntry,
}

impl Construct {
    pub const ALL: [Construct; 71] = [
        Construct::Insert,
        Construct::Delete,
        Construct::Load,
        Construct::Clear,
        Construct::Create,
        Construct::Drop,
        Construct::Copy,
        Construct::Move,
        Construct::Add,
        Construct::Construct,
        Construct::Describe,
        Construct::From,
        Construct::FromNamed,
        Construct::GroupBy,
        Construct::Having,
        Construct::SelectExpression,
        Construct::Aggregate,
        Construct::Bind,
        Construct::Values,
        Construct::Service,
        Construct::Subquery,
        Construct::PathStar,
        Construct::PathPlus,
        Construct::PathOpt,
        Construct::PathNeg,
        Construct::Collection,
        Construct::BlankPropertyList,
        Construct::Function,
        Construct::Arithmetic,
        Construct::UnaryMinus,
        Construct::In,
        Construct::OrderExpression,
        Construct::VariableClass,
        Construct::OptionalInMinus,
        Construct::QuotedTriple,
        Construct::Merge,
        Construct::Set,
        Construct::Detach,
        Construct::Remove,
        Construct::Foreach,
        Construct::LoadCsv,
        Construct::With,
        Construct::Unwind,
        Construct::Call,
        Construct::Use,
        Construct::Explain,
        Construct::Profile,
        Construct::NamedPath,
        Construct::Count,
        Construct::Collect,
        Construct::Sum,
        Construct::Avg,
        Construct::Min,
        Construct::Max,
        Construct::VariableLength,
        Construct::ShortestPath,
        Construct::List,
        Construct::MapExpression,
        Construct::Case,
        Construct::StringPredicate,
        Construct::Regex,
        Construct::Parameter,
        Construct::Xor,
        Construct::ExistsSubquery,
        Construct::LabelExpression,
        Construct::ReturnExpression,
        Construct::Recursion,
        Construct::Pi,
        Construct::Hypothetical,
        Construct::Cut,
        Construct::NonFlagEntry,
    ];

    pub fn from_index(i: usize) -> Option<Construct> {
        Self::ALL.get(i).copied()
    }

    pub fn name(self) -> &'static str {
        match self {
            Construct::Insert => "INSERT",
            Construct::Delete => "DELETE",
            Construct::Load => "LOAD",
            Construct::Clear => "CLEAR",
            Construct::Create => "CREATE",
            Construct::Drop => "DROP",
            Construct::Copy => "COPY",
            Construct::Move => "MOVE",
            Construct::Add => "ADD",
            Construct::Construct => "CONSTRUCT",
            Construct::Describe => "DESCRIBE",
            Construct::From => "FROM",
            Construct::FromNamed => "FROM NAMED",
            Construct::GroupBy => "GROUP BY",
            Construct::Having => "HAVING",
            Construct::SelectExpression => "select-expression",
            Construct::Aggregate => "aggregate",
            Construct::Bind => "BIND",
            Construct::Values => "VALUES",
            Construct::Service => "SERVICE",
            Construct::Subquery => "subquery",
            Construct::PathStar => "path-*",
            Construct::PathPlus => "path-+",
            Construct::PathOpt => "path-?",
            Construct::PathNeg => "path-!",
            Construct::Collection => "collection",
            Construct::BlankPropertyList => "blank-property-list",
            Construct::Function => "function",
            Construct::Arithmetic => "arithmetic",
            Construct::UnaryMinus => "unary-minus",
            Construct::In => "IN",
            Construct::OrderExpression => "order-expression",
            Construct::VariableClass => "variable-class",
            Construct::OptionalInMinus => "optional-in-minus",
            Construct::QuotedTriple => "quoted-triple",
            Construct::Merge => "MERGE",
            Construct::Set => "SET",
            Construct::Detach => "DETACH",
            Construct::Remove => "REMOVE",
            Construct::Foreach => "FOREACH",
            Construct::LoadCsv => "LOAD CSV",
            Construct::With => "WITH",
            Construct::Unwind => "UNWIND",
            Construct::Call => "CALL",
            Construct::Use => "USE",
            Construct::Explain => "EXPLAIN",
            Construct::Profile => "PROFILE",
            Construct::NamedPath => "named-path",
            Construct::Count => "count",
            Construct::Collect => "collect",
            Construct::Sum => "sum",
            Construct::Avg => "avg",
            Construct::Min => "min",
            Construct::Max => "max",
            Construct::VariableLength => "variable-length",
            Construct::ShortestPath => "shortestPath",
            Construct::List => "list",
            Construct::MapExpression => "map-expression",
            Construct::Case => "CASE",
            Construct::StringPredicate => "string-predicate",
            Construct::Regex => "regex",
            Construct::Parameter => "parameter",
            Construct::Xor => "XOR",
            Construct::ExistsSubquery => "exists-subquery",
            Construct::LabelExpression => "label-expression",
            Construct::ReturnExpression => "return-expression",
            Construct::Recursion => "recursion",
            Construct::Pi => "pi",
            Construct::Hypothetical => "hypothetical",
            Construct::Cut => "cut",
            Construct::NonFlagEntry => "non-flag-entry",
        }
    }
}

/// A 1-based source position.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

/// A half-open source span `[start, stop)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: Pos,
    pub stop: Pos,
}

// @tg: implements:: [[openspec:frontends#Compile errors]]
/// Exactly one compile or render failure from a front-end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrontendError {
    pub lang: Lang,
    pub kind: ErrorKind,
    pub construct: Option<Construct>,
    pub limit: Option<(String, usize)>,
    pub subject: Option<String>,
    pub span: Span,
    pub message: String,
}

impl fmt::Display for FrontendError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} {} at {}:{}: {}",
            self.lang.name(),
            self.kind.name(),
            self.span.start.line,
            self.span.start.col,
            self.message
        )
    }
}

impl std::error::Error for FrontendError {}

/// Why compiling or rendering a front-end query failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompileError {
    Frontend(FrontendError),
    Store(StoreError),
    Codec(CodecFailure),
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CompileError::Frontend(e) => write!(f, "{e}"),
            CompileError::Store(e) => write!(f, "store error: {e:?}"),
            CompileError::Codec(e) => write!(f, "codec error: {e:?}"),
        }
    }
}

impl std::error::Error for CompileError {}

impl From<FrontendError> for CompileError {
    fn from(e: FrontendError) -> Self {
        CompileError::Frontend(e)
    }
}

impl From<StoreError> for CompileError {
    fn from(e: StoreError) -> Self {
        CompileError::Store(e)
    }
}

impl From<CodecFailure> for CompileError {
    fn from(e: CodecFailure) -> Self {
        CompileError::Codec(e)
    }
}

/// Sort direction for `ORDER BY`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Dir {
    Asc,
    Desc,
}

/// Request modifiers: sort keys (column positions), offset and limit. Never stored.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Modifiers {
    pub order: Vec<(usize, Dir)>,
    pub offset: usize,
    pub limit: Option<usize>,
}

/// The result shape: projected columns (name and variable index) and source language.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResultShape {
    pub columns: Vec<(String, usize)>,
    pub lang: Lang,
}

/// What a front-end compilation produces (Lean `Frontend.Compiled`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Compiled {
    pub program: Program,
    pub entry: Id,
    pub locals: Vec<Local>,
    pub shape: ResultShape,
    pub modifiers: Modifiers,
}

/// One result row: per projected column, a Term or unbound (`None`).
pub type ResultRow = Vec<Option<ElTerm>>;

/// The compile and run limits of `[[openspec:frontends#Front-end limits]]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub source_bytes: usize,
    pub depth: usize,
    pub optionals: usize,
    pub unions: usize,
    pub clauses: usize,
    pub sorted_rows: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            source_bytes: 65_536,
            depth: 64,
            optionals: 64,
            unions: 256,
            clauses: 4_096,
            sorted_rows: 1_000_000,
        }
    }
}

/// The kind of a run error (`outcome` or `limit`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunErrorKind {
    Outcome,
    Limit,
}

/// A run error returned instead of rows or an `ASK` boolean.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunError {
    pub kind: RunErrorKind,
    pub outcome: Option<String>,
    pub limit: Option<(String, usize)>,
    pub message: String,
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.kind, self.message)
    }
}

impl std::error::Error for RunError {}
