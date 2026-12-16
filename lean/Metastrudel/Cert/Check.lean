import Lean
import Metastrudel.Elpi.LF

/-!
# Checking a Certificate

Design D8 of `add-certified-checking` (task 4.4, [[tg.md/adr/0063-certificates-state-derivability-from-listed-facts]],
[[tg.md/adr/0070-verdict-currency-by-frame-digest]]). An executable shell (`IO`): it sequences six
steps and stops at the first failure, which names the step.

1. **frame**: the Frame the Certificate is about, or `unverifiable`;
2. **re-export**: the checking predicate's LF source, read from the predicate's Atom
   (`chk:lfSource`) in that Frame, exported through `Elpi.Host`, equals the Certificate's `decls`
   byte for byte;
3. **declarations**: in a fresh environment importing only `Init` and `Metastrudel.Cert.Base`,
   the kernel accepts `mkEdb c.facts`, then the elaborated `decls`;
4. **proof**: the kernel accepts the theorem `cert : mkStatement c := proof`;
5. **axioms**: `cert` depends on no axiom beyond `propext`, `Quot.sound` and `Classical.choice`;
6. **facts**: `factsIn F c`.
-/
namespace Metastrudel
namespace Cert

open Lean Typing Check

inductive Step
  | frame | reexport | declarations | proof | axioms | facts
  deriving DecidableEq, Repr

def Step.name : Step → String
  | .frame => "frame" | .reexport => "re-export" | .declarations => "declarations"
  | .proof => "proof" | .axioms => "axioms" | .facts => "facts"

inductive CheckResult
  | passed
  /-- The Frame cannot be rebuilt: its transaction time is below the compaction horizon. -/
  | unverifiable (why : String)
  | failed (step : Step) (msg : String)
  deriving Repr

def CheckResult.show : CheckResult → String
  | .passed => "passed"
  | .unverifiable w => s!"unverifiable: {w}"
  | .failed s m => s!"failed at {s.name}: {m}"

/-! ## Step 1: the Frame -/

/-- The graph as of transaction time `t`, with every version it holds made live. -/
def asOfGraph (g : Graph) (t : Timestamp) : Graph :=
  (g.filter fun e => e.tx.contains t).map fun e => { e with tx := ⟨e.tx.start, none⟩ }

/-- The Frame of the Certificate: the judging view now, if its digest is the Certificate's;
otherwise the view as of `c.judgedAt`, if that time is at or above the horizon, and its digest must
be the Certificate's; below the horizon the check ends `unverifiable`. -/
def certFrame (g : Graph) (horizon : Timestamp) (c : Certificate) : Except CheckResult Frame :=
  let now := frame g c.ob
  if frameDigest now == c.frameDigest then .ok now
  else if c.judgedAt < horizon then
    .error (.unverifiable s!"the view as of {c.judgedAt} is below the compaction horizon {horizon}")
  else
    let past := frame (asOfGraph g c.judgedAt) c.ob
    if frameDigest past == c.frameDigest then .ok past
    else .error (.failed .frame "no view of the obligation has the Certificate's frame digest")

/-! ## Step 2: the checking predicate -/

/-- The LF source stored on the predicate's Atom: the object of its `chk:lfSource` Link. -/
def lfSourceOf (f : Frame) (p : Id) : Option String :=
  (f.find? fun x => x.type == Chk.lfSource && x.link.map (·.1) == some p).bind fun x =>
    match x.link with
    | some (_, .val (.str b)) => scalarString b
    | _ => none

/-- The declarations the checking predicate exports: the shipped prelude and its stored rules. -/
def reexport (f : Frame) (p : Id) : Except String Bytes := do
  let some rules := lfSourceOf f p | throw "the checking predicate has no chk:lfSource Link in the Frame"
  match Elpi.Host.lfLoad sigName (lfPrelude ++ rules) ["edb"] with
  | .error e => throw s!"the stored LF source does not load: {e}"
  | .ok lp =>
    match Elpi.Host.lfExportSource lp with
    | .error e => throw s!"the stored LF source does not export: {e}"
    | .ok src => return src.toUTF8.toList

/-! ## Steps 3 to 5: the Lean kernel -/

/-- A fresh environment importing only `Init` and `Metastrudel.Cert.Base`. Loading the extensions
runs initializers, which Lean allows only after `enableInitializersExecution` (unsafe). -/
unsafe def freshEnvUnsafe : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  importModules #[{ module := `Init }, { module := `Metastrudel.Cert.Base }] {} (loadExts := true)

@[implemented_by freshEnvUnsafe] opaque freshEnv : IO Environment

def runCore {α : Type} (env : Environment) (x : CoreM α) : IO (α × Environment) := do
  let ctx : Core.Context := { fileName := "<cert>", fileMap := default }
  let (a, s) ← x.toIO ctx { env }
  return (a, s.env)

/-- Elaborate the exported declarations on top of `env`; the messages if any is an error. -/
def elabDecls (env : Environment) (src : String) : IO (Environment × Option String) := do
  let inputCtx := Parser.mkInputContext src "<decls>"
  let s ← Elab.IO.processCommands inputCtx {} (Elab.Command.mkState env {} {})
  let cs := s.commandState
  let errs ← cs.messages.toList.filterMapM fun m => do
    if m.severity == .error then return some (← m.toString) else return none
  return (cs.env, if errs.isEmpty then none else some (" ".intercalate errs))

-- @tg: implements:: [[openspec:certified-checking#Certificates add no axioms]]
def okAxioms : List Name := [`propext, `Quot.sound, `Classical.choice]

def edbCtor (i : Nat) : Name := edbName ++ Name.mkSimple s!"f{i}"

/-- The proof of an atom `Edb f`: the constructor of that fact in `mkEdb c.facts`. -/
def leafProof (c : Certificate) (atom : Expr) : Option Expr :=
  match atom with
  | .app (.const n _) a =>
    if n == edbName then
      (c.facts.findIdx? fun x => factE x == a).map fun i => mkConst (edbCtor i)
    else none
  | _ => none

/-- The axioms the theorem `n` depends on. -/
def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let (ax, _) ← runCore env (Lean.collectAxioms n)
  return ax

/-! ## The whole check -/

def certName : Name := `Mscert.cert

/-- Steps 3 to 5 for a Certificate whose Frame `f` is fixed. -/
def checkKernel (c : Certificate) : IO CheckResult := do
  let env ← freshEnv
  -- 3. declarations
  let env ← try
      let (_, env) ← runCore env (addDecl (mkEdb c.facts))
      pure (some env)
    catch _ => pure none
  let some env := env | return .failed .declarations "the kernel rejects the Edb declaration"
  let some declsText := String.fromUTF8? ⟨c.decls.toArray⟩
    | return .failed .declarations "the declarations are not UTF-8"
  let (env, err) ← elabDecls env declsText
  if let some m := err then return .failed .declarations m
  -- 4. proof
  let some proofText := String.fromUTF8? ⟨c.proof.toArray⟩
    | return .failed .proof "the proof term is not UTF-8"
  let some pr := parseLExp proofText
    | return .failed .proof "the proof term does not parse"
  let lvls (n : Name) : List Level := ((env.find? n).map fun ci => ci.levelParams.map fun _ => levelZero).getD []
  let some e := lexpToExpr (leafProof c) lvls pr
    | return .failed .proof "a leaf of the proof is not a listed fact, or the term is malformed"
  let thm := Declaration.thmDecl { name := certName, levelParams := [], type := mkStatement c, value := e }
  let env ← try
      let (_, env) ← runCore env (addDecl thm)
      pure (Except.ok env)
    catch ex => pure (Except.error (toString ex))
  match env with
  | .error m => return .failed .proof m
  | .ok env =>
    -- 5. axioms
    let ax ← axiomsOf env certName
    let bad := ax.filter fun n => !okAxioms.contains n
    if !bad.isEmpty then return .failed .axioms s!"the theorem depends on {bad.toList}"
    return .passed

/-- Check a Certificate against a graph (the store's last commit) and its compaction horizon. -/
def checkCertificate (g : Graph) (horizon : Timestamp) (c : Certificate) : IO CheckResult := do
  -- 1. frame
  match certFrame g horizon c with
  | .error r => return r
  | .ok f =>
    -- 2. re-export
    match reexport f c.ob.pred with
    | .error m => return .failed .reexport m
    | .ok decls =>
      if decls != c.decls then return .failed .reexport "the exported declarations differ from the Certificate's"
      -- 3 to 5
      match ← checkKernel c with
      | .passed =>
        -- 6. facts
        if factsIn f c then return .passed
        else return .failed .facts "a listed fact does not hold in the Frame"
      | r => return r

/-- Lower-case hex of bytes. -/
def bytesHex (b : Bytes) : String :=
  String.ofList (b.flatMap fun x => ["0123456789abcdef".toList[x.toNat / 16]!, "0123456789abcdef".toList[x.toNat % 16]!])

/-- The bytes of a hex string (lower or upper case), if it is one. -/
def hexBytes (s : String) : Option Bytes :=
  let digit (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  let rec go : List Char → Option Bytes
    | [] => some []
    | a :: b :: r => do
      let x ← digit a
      let y ← digit b
      return UInt8.ofNat (x * 16 + y) :: (← go r)
    | _ => none
  go s.toList

end Cert
end Metastrudel
