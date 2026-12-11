import Lake
open System Lake DSL

package Metastrudel where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- lean-elpi, pinned to release 0.4.3 (parse-only Host API, printer and DSL operators; [[constraints#Constraints#lean-elpi platform]]).
Metastrudel modules import only `Elpi.Host` and `Elpi.Host.Ast` from it
(`Normalize.lean` the AST, `Surface.lean` the Host parser and printer). -/
-- TEMPORARY (add-reasoning 6.2, 6.3): the local lean-elpi branch `sliced-host-predicates`
-- (`Host.declareHost`, `Host.HostFn`, `Host.runSliceIO`, ADR 0052), not yet released.
-- Revert to `from git "https://github.com/Volland/lean-elpi" @ "<release>"` when it is.
require «lean-elpi» from "../../lean-elpi-sliced"

/-- The C shim of the codec ABI (design D9): plain C signatures over the
`@[export metastrudel_*_impl]` functions of `Metastrudel.Export`. -/
target metastrudelShim pkg : FilePath := do
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "metastrudel.c"
  let oFile := pkg.buildDir / "ffi" / "metastrudel.o"
  buildO oFile srcJob #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2"] "cc"

@[default_target]
lean_lib Metastrudel where
  moreLinkObjs := #[metastrudelShim]

/-- The import check of [[openspec:query-codec#Parsing through Elpi.Host only]]:
built by default, so `lake build` fails if a module imports a lean-elpi
module other than `Elpi.Host` and `Elpi.Host.Ast`. -/
@[default_target]
lean_lib ImportCheck where
  roots := #[`ImportCheck]

lean_exe «metastrudel-ref» where
  root := `Metastrudel.Ref

/-- `libmetastrudel_lean.a`: the Metastrudel modules, the C shim and lean-elpi's
`Elpi` library in one archive, which `metastrudel-lean-sys` links with the Lean
runtime (`-lLean -lStd -lInit -lleancpp -lleanrt -lgmp -luv`). -/
target metastrudel_lean pkg : FilePath := do
  let ours ← (← Metastrudel.get).static.fetch
  let some elpi ← findLeanLib? `Elpi
    | error "lean-elpi's Elpi library is missing; run `lake update`"
  let theirs ← elpi.static.fetch
  (Job.collectArray #[ours, theirs] "libs").mapM fun libs => do
    let out := pkg.buildDir / "lib" / "libmetastrudel_lean.a"
    createParentDirs out
    if (← out.pathExists) then IO.FS.removeFile out
    if Platform.isOSX then
      proc { cmd := "libtool", args := #["-static", "-o", out.toString] ++ libs.map (·.toString) }
    else
      let mri := pkg.buildDir / "lib" / "libmetastrudel_lean.mri"
      IO.FS.writeFile mri <|
        s!"create {out}\n" ++ String.join (libs.toList.map (s!"addlib {·}\n")) ++ "save\nend\n"
      proc { cmd := "sh", args := #["-c", s!"ar -M < '{mri}'"] }
    return out
