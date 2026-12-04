//! The SPARQL and Cypher front-ends (`add-query-frontends`, design D2).
//!
//! A front-end is a read-only translator into a Metastrudel DSL program
//! (ADR 0065). Lexers, parsers, `translate`, `lift`, the projections and the
//! reference evaluators are total Lean functions in `lean/Metastrudel/Frontend/`;
//! this crate marshals byte buffers to and from the Lean exports, builds the
//! name table from a view, runs the Compiled program unstored (ADR 0089),
//! applies request modifiers and serialises results. It depends only on
//! `metastrudel-core`, `metastrudel-codec` and `metastrudel-lean-sys`.
//!
//! Task 1.1 creates the crate; the FFI calls, `SparqlFrontend`,
//! `CypherFrontend` and row assembly come with tasks 7.1 to 7.4.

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
}

#[cfg(test)]
mod tests {
    use super::Lang;

    #[test]
    fn lang_tags_are_distinct() {
        assert_ne!(Lang::Sparql.tag(), Lang::Cypher.tag());
    }
}
