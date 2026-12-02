import Lean.Elab.Command
import Metastrudel

/-! ## Imports from lean-elpi

[[openspec:query-codec#Parsing through Elpi.Host only]]: no Metastrudel module
imports an `Elpi` module other than `Elpi.Host` and `Elpi.Host.Ast`. This module
imports the whole library and is a default target, so the check runs in every
`lake build`. -/

-- @tg: verifies:: [[openspec:query-codec#Parsing through Elpi.Host only#No engine internals]] {level: unit}
open Lean in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let data := env.header.moduleData
  for (n, d) in names.zip data do
    if (`Metastrudel).isPrefixOf n then
      for imp in d.imports do
        if (`Elpi).isPrefixOf imp.module && imp.module != `Elpi.Host && imp.module != `Elpi.Host.Ast then
          throwError s!"{n} imports {imp.module}; only Elpi.Host and Elpi.Host.Ast are allowed"
