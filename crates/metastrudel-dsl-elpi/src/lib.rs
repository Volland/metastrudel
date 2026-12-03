//! The Metastrudel DSL front end (design D10 of the query codec).
//!
//! [`ElpiFrontend`] implements [`Frontend`] over [`LeanCodec`]: the grammar has
//! one source of truth, the lean-elpi parser and printer behind the codec ABI.
//! `compile` is `parse` then `encode`; `render` is `decode` then `print`, with
//! the hints stored on the clauses.
//!
//! The Lean parser stops at the first unknown name. So that users see every
//! undeclared name at once, [`ElpiFrontend::parse`] gives each unknown name a
//! placeholder binding and parses again, then reports all of them in one
//! `unknown-name` error.

pub use metastrudel_core::query::Frontend;

use metastrudel_codec::{root_of, stored_hints, Codec, CodecFailure, LeanCodec};
use metastrudel_core::query::{
    CodecError, CodecErrorCode, ErrorAt, Hints, Local, NameEntry, Program, QueryGraph,
};
use metastrudel_core::types::{Id, NewElement};

/// At most this many unknown names are collected before the error is reported.
pub const MAX_UNKNOWN: usize = 64;

/// The target of a placeholder binding: never a live Element of a store (the
/// top of the id space), and its declared type is neither a type nor a link
/// type, so the placeholder resolves as a plain constant.
const PLACEHOLDER: Id = Id(u128::MAX);

/// The Metastrudel DSL front end over the Lean codec.
#[derive(Clone, Copy)]
pub struct ElpiFrontend {
    codec: LeanCodec,
}

impl ElpiFrontend {
    /// The front end over the process-wide Lean pool.
    pub fn new() -> Result<ElpiFrontend, metastrudel_lean_sys::StartError> {
        Ok(ElpiFrontend { codec: LeanCodec::new()? })
    }

    /// The front end over a given codec.
    pub fn with_codec(codec: LeanCodec) -> ElpiFrontend {
        ElpiFrontend { codec }
    }
}

/// The one error that names every unknown name: the position of the first, and
/// the names in the order the parser met them, separated by `, `.
fn unknown_names(first: ErrorAt, names: &[String]) -> CodecFailure {
    CodecFailure::Codec(CodecError {
        code: CodecErrorCode::UnknownName,
        at: first,
        detail: names.join(", "),
    })
}

// @tg: implements:: [[decisions#Unknown names are reported together]]
impl Frontend for ElpiFrontend {
    /// Parse `src` against `names`. When names are unknown, the error lists all
    /// of them; any other error is returned as the codec reported it. Once an
    /// unknown name was found, a later error of another code is a consequence
    /// of a placeholder binding, and the unknown names are reported instead.
    fn parse(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Program, Vec<Local>, Hints), CodecFailure> {
        let mut table = names.to_vec();
        let mut unknown: Vec<String> = Vec::new();
        let mut first = ErrorAt::None;
        loop {
            match self.codec.parse(src, &table, home) {
                Err(CodecFailure::Codec(e))
                    if e.code == CodecErrorCode::UnknownName
                        && unknown.len() < MAX_UNKNOWN
                        && !unknown.contains(&e.detail) =>
                {
                    if unknown.is_empty() {
                        first = e.at;
                    }
                    table.push(NameEntry {
                        symbol: e.detail.as_str().into(),
                        target: PLACEHOLDER,
                        declared_type: PLACEHOLDER,
                    });
                    unknown.push(e.detail);
                }
                Err(CodecFailure::Codec(e)) if unknown.is_empty() => return Err(CodecFailure::Codec(e)),
                r if unknown.is_empty() => return r,
                // Success or a placeholder-caused error: the unknown names are the error.
                _ => return Err(unknown_names(first, &unknown)),
            }
        }
    }

    fn compile(
        &self,
        src: &str,
        names: &[NameEntry],
        home: Id,
    ) -> Result<(Id, Vec<NewElement>, Hints), CodecFailure> {
        let (q, ls, hs) = self.parse(src, names, home)?;
        let els = self.codec.encode(home, &q, &ls)?;
        let root = root_of(&els).ok_or(CodecFailure::Internal)?;
        Ok((root, els, hs))
    }

    fn render(&self, q: &QueryGraph, names: &[NameEntry]) -> Result<String, CodecFailure> {
        let (p, ls) = self.codec.decode(q)?;
        self.codec.print(&p, names, q.home, &ls, &stored_hints(q))
    }
}
