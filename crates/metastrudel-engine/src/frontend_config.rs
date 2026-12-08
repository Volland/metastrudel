//! The `[frontend]` section of the engine configuration (`add-query-frontends` task 7.4):
//! which query language a request is read in when it does not say.

use metastrudel_frontends::Lang;

/// `[frontend] impl = "sparql" | "cypher"`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrontendConfig {
    pub lang: Lang,
}

/// A configuration that does not parse, or names a front-end that does not exist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigError(pub String);

impl std::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// Read a language name: `sparql` or `cypher`, in lower case.
pub fn parse_lang(s: &str) -> Result<Lang, ConfigError> {
    match s {
        "sparql" => Ok(Lang::Sparql),
        "cypher" => Ok(Lang::Cypher),
        other => Err(ConfigError(format!(
            "unknown front-end `{other}`: expected `sparql` or `cypher`"
        ))),
    }
}

impl FrontendConfig {
    /// Read the `[frontend]` table of a TOML document. `None` when it has no such table
    /// or no `impl` key; an error when `impl` is not a known front-end.
    pub fn from_toml(text: &str) -> Result<Option<FrontendConfig>, ConfigError> {
        let doc: toml::Table = text.parse().map_err(|e| ConfigError(format!("config: {e}")))?;
        let Some(fe) = doc.get("frontend") else { return Ok(None) };
        let Some(fe) = fe.as_table() else {
            return Err(ConfigError("config: `frontend` must be a table".into()));
        };
        let Some(imp) = fe.get("impl") else { return Ok(None) };
        let Some(imp) = imp.as_str() else {
            return Err(ConfigError("config: `frontend.impl` must be a string".into()));
        };
        Ok(Some(FrontendConfig { lang: parse_lang(imp)? }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_impl() {
        assert_eq!(
            FrontendConfig::from_toml("[frontend]\nimpl = \"cypher\"\n").unwrap(),
            Some(FrontendConfig { lang: Lang::Cypher })
        );
        assert_eq!(FrontendConfig::from_toml("").unwrap(), None);
        assert_eq!(FrontendConfig::from_toml("[frontend]\n").unwrap(), None);
    }

    #[test]
    fn rejects_unknown_impl_and_wrong_types() {
        assert!(FrontendConfig::from_toml("[frontend]\nimpl = \"gremlin\"\n").is_err());
        assert!(FrontendConfig::from_toml("[frontend]\nimpl = 3\n").is_err());
        assert!(FrontendConfig::from_toml("frontend = 1\n").is_err());
        assert!(FrontendConfig::from_toml("[frontend\n").is_err());
    }
}
