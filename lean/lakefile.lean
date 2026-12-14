import Lake
open System Lake DSL

package Metastrudel where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- lean-elpi, pinned to release 0.4.4 (host predicates in sliced runs and LF solves with host judgments on top of 0.4.3's parse-only Host API, printer and DSL operators; [[constraints#Constraints#lean-elpi platform]]).
Metastrudel modules import only `Elpi.Host` and its submodules from it
(`Normalize.lean` the AST, `Surface.lean` the Host parser and printer, `Elpi/` the host predicates and solves). -/
-- Until lean-elpi releases `add-given-judgment-families` (branch of that name, not pushed), the
-- development copy is used; the pin returns to a release tag with that release (task 4.3).
require «lean-elpi» from "../../lean-elpi"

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
