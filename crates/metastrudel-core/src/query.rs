//! The decoded form of a stored query (design D10 of the query codec), mirroring
//! `lean/Metastrudel/Query.lean` and the codec error of `Codec.lean`.
//!
//! These types hold no logic beyond construction and the derived traits: the
//! codec that produces and checks them lives in Lean, behind [`Codec`]. Engines
//! and the planner read stored queries only through this form and
//! [`Codec::clauses_of`], never by reading `q:` Elements. The query engine's own
//! form, and its conversion from this one, live in other modules.
//!
//! Variable indices, binders and arities are `u32`: the wire format carries a
//! `Nat` as a big-endian `u32`, and `Encodable` bounds them below 2^32.

// @tg: implements:: [[openspec:query-codec#Decoded query interface]]

pub mod engine;

use crate::kernel::Delta;
use crate::types::{Element, Id, NewElement, Value};
use smol_str::SmolStr;

/// A Match slot: a variable, a constant, or (object slot only) a Value.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Slot {
    Var(u32),
    Const(Id),
    Val(Value),
}

/// The `q:shape` of a Match: `q.atom` or `q.link`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    Atom,
    Link,
}

/// A Match: up to five slots, an exact (`q:type`) or subtype-closed (`q:isa`)
/// type slot, and an optional shape.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct MatchPat {
    pub id: Option<Slot>,
    pub home: Option<Slot>,
    pub ty: Option<Slot>,
    pub subject: Option<Slot>,
    pub object: Option<Slot>,
    /// `ty` is stored in `q:isa`.
    pub with_subtypes: bool,
    pub shape: Option<Shape>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    Var(u32),
    Const(Id),
    Val(Value),
    App(Id, Vec<Term>),
    Lam(u32, Box<Term>),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Goal {
    Match(MatchPat),
    Call(Id, Vec<Term>),
    Or(Vec<Goal>, Vec<Goal>),
    Not(Vec<Goal>),
    Pi(u32, Vec<Goal>),
    Sigma(u32, Vec<Goal>),
    /// Assumed clauses (`q:HypClause`, never rules of their predicate), then the body.
    Hyp(Vec<Clause>, Vec<Goal>),
    Within(Slot, Vec<Goal>),
}

/// A clause `pred args :- body` (a program clause or an assumed clause).
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Clause {
    pub pred: Id,
    pub args: Vec<Term>,
    pub body: Vec<Goal>,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Program {
    pub clauses: Vec<Clause>,
}

/// A library-local node: a predicate (name, arity) or a function symbol.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Local {
    Pred { name: SmolStr, arity: u32 },
    Sym { name: SmolStr },
}

/// One space-separated variable-name list per program clause.
pub type Hints = Vec<String>;

/// The 16 codes of a codec error, with their wire numbers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum CodecErrorCode {
    ParseError = 1,
    UnsupportedConstruct = 2,
    UnsupportedBuiltin = 3,
    FloatNumber = 4,
    BadValue = 5,
    UnknownName = 6,
    AmbiguousName = 7,
    BadArity = 8,
    BadSlot = 9,
    HeadNotPredicate = 10,
    NotAProgram = 11,
    MissingNode = 12,
    MalformedNode = 13,
    NonCanonical = 14,
    TooLarge = 15,
    NotAClause = 16,
}

impl CodecErrorCode {
    /// The spec name of a code (`bad-slot`, `malformed-node`, …).
    pub fn name(self) -> &'static str {
        use CodecErrorCode::*;
        match self {
            ParseError => "parse-error",
            UnsupportedConstruct => "unsupported-construct",
            UnsupportedBuiltin => "unsupported-builtin",
            FloatNumber => "float-number",
            BadValue => "bad-value",
            UnknownName => "unknown-name",
            AmbiguousName => "ambiguous-name",
            BadArity => "bad-arity",
            BadSlot => "bad-slot",
            HeadNotPredicate => "head-not-predicate",
            NotAProgram => "not-a-program",
            MissingNode => "missing-node",
            MalformedNode => "malformed-node",
            NonCanonical => "non-canonical",
            TooLarge => "too-large",
            NotAClause => "not-a-clause",
        }
    }
}

/// Where an error is: an offending id, or a source position.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ErrorAt {
    Id(Id),
    Pos { line: u32, col: u32 },
    None,
}

// @tg: implements:: [[openspec:query-codec#Codec error codes]] {confidence: partial}
/// A codec error: one code, where it is, and a detail text.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct CodecError {
    pub code: CodecErrorCode,
    pub at: ErrorAt,
    pub detail: String,
}

/// One `q:Name` binding of an encoding scope: the symbol, its target, and the
/// target's declared type.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct NameEntry {
    pub symbol: SmolStr,
    pub target: Id,
    pub declared_type: Id,
}

/// A stored query as loaded from a view: its home, its root and the Elements
/// of its key closure.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct QueryGraph {
    pub home: Id,
    pub root: Id,
    pub elements: Vec<Element>,
}

/// Why a codec call failed: the statuses 1–4 of the codec ABI.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum CodecFailure {
    /// Status 1: the codec rejected the input.
    Codec(CodecError),
    /// Status 2: the request was malformed or over a limit.
    MalformedRequest,
    /// Status 3: the Lean runtime is not ready.
    NotReady,
    /// Status 4: an internal failure (a Lean exception).
    Internal,
}

/// The query codec. Implemented over the Lean exports by `metastrudel-codec`.
pub trait Codec {
    /// Text to a canonical program, its locals and one hint string per clause.
    fn parse(
        &self,
        text: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure>;

    /// A canonical program back to text, with names where they resolve back.
    fn print(
        &self,
        program: &Program,
        names: &[NameEntry],
        home: Id,
        locals: &[Local],
        hints: &[Option<String>],
    ) -> Result<String, CodecFailure>;

    /// The Elements of a program homed in `home` (checks `Encodable` and `LocalsOk` first).
    fn encode(
        &self,
        home: Id,
        program: &Program,
        locals: &[Local],
    ) -> Result<Vec<NewElement>, CodecFailure>;

    /// The program at `q.root` and its locals.
    fn decode(&self, q: &QueryGraph) -> Result<(Program, Vec<Local>), CodecFailure>;

    /// The rules of `pred`: the live `q:Clause` atoms of `home` whose head Calls it,
    /// decoded, in id order. `elements` are the live Elements homed in `home`.
    fn clauses_of(
        &self,
        home: Id,
        pred: Id,
        elements: &[Element],
    ) -> Result<Vec<Clause>, CodecFailure>;

    /// Each live `q:Clause` atom among `elements` (the live Elements homed in `home`)
    /// whose head reads, with the predicate its head Calls, in id order. The head
    /// is read before decoding and not checked, so a clause the encoder would
    /// refuse (a head Calling `of` or another home's predicate) is listed too.
    fn clause_heads(&self, home: Id, elements: &[Element]) -> Result<Vec<(Id, Id)>, CodecFailure>;

    /// The Delta that retracts the program at `root` and the nodes only it reaches.
    fn retract_program(
        &self,
        home: Id,
        root: Id,
        elements: &[Element],
    ) -> Result<Delta, CodecFailure>;
}

/// A query language front end. Every front end produces the same `q:` metagraph.
pub trait Frontend {
    fn parse(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure>;

    /// Parse, then encode: the root id, the Elements and the hints.
    fn compile(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Id, Vec<NewElement>, Hints), CodecFailure>;

    /// A stored query back to text.
    fn render(&self, q: &QueryGraph, names: &[NameEntry]) -> Result<String, CodecFailure>;
}

#[cfg(test)]
mod tests {
    use super::*;

    // @tg: verifies:: [[openspec:query-codec#Codec error codes#Value in a subject slot]] {level: unit}
    #[test]
    fn codec_error_codes_match_the_spec() {
        use CodecErrorCode::*;
        let codes = [
            ParseError,
            UnsupportedConstruct,
            UnsupportedBuiltin,
            FloatNumber,
            BadValue,
            UnknownName,
            AmbiguousName,
            BadArity,
            BadSlot,
            HeadNotPredicate,
            NotAProgram,
            MissingNode,
            MalformedNode,
            NonCanonical,
            TooLarge,
            NotAClause,
        ];
        let nums: Vec<u8> = codes.iter().map(|c| *c as u8).collect();
        assert_eq!(nums, (1..=16).collect::<Vec<u8>>());
        assert_eq!(BadSlot as u8, 9);
    }
}
