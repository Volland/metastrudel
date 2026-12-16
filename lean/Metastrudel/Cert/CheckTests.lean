import Metastrudel.Cert.Check

/-!
# Scenarios of the Certificate check (task 4.4)

A graph whose checking predicate 70001 carries its LF rules on its own Atom (`chk:lfSource`), a
Certificate built over its Frame, and the tampered variants that must each fail at the named step.
-/
namespace Metastrudel
namespace Cert
namespace CheckTests

open Lean Typing Check

def rules : String :=
  "holds_70001 : id -> term -> type.\n" ++
  "holds_ok : holds_70001 M (tref S) <- edb (f_el S (mkid 1) (mkid 2)).\n"

def mk (id home type : Nat) (link : Option (Nat × Term) := none) : Element :=
  ⟨⟨id⟩, ⟨home⟩, ⟨type⟩, link.map fun (s, o) => (⟨s⟩, o), ⟨0, none⟩, ⟨0, none⟩⟩

/-- Elements 70010 and 70011 are Atoms of type 2 in Root; the predicate 70001 is an Atom of Root with its rules. -/
def g0 : Graph :=
  base ++ [mk 70010 1 2, mk 70011 1 2, mk 70001 1 2,
    mk 70020 1 Chk.lfSource.raw (some (70001, .val (.str rules.toUTF8.toList)))]

def ob (s : Nat) : Obligation := ⟨⟨70001⟩, .offline 1000, ⟨70002⟩, ⟨s⟩, .ref ⟨s⟩, ⟨2⟩⟩
def goal (s : Nat) : String := s!"holds_70001 (mkid 70002) (tref (mkid {s}))"

/-- Build the Certificate of `s` over the graph `g`, judged at time `t`. -/
def build (g : Graph) (t : Timestamp) (s : Nat) : IO (Option (Certificate × Elpi.LF.LExp)) := do
  let f := frame g (ob s)
  match ← buildCertificate (lfPrelude ++ rules) (ob s) t (frameDigest f) f (goal s) 10000 with
  | .certificate c st => return some (c, st)
  | _ => return none

def expect (what : String) (r : CheckResult) (want : String) : IO Unit :=
  unless r.show.startsWith want do throw (.userError s!"{what}: {r.show}")

#eval show IO Unit from do
  let some (c, st) ← build g0 5 70010 | throw (.userError "no certificate")
  -- a hand-built Certificate passes
  expect "pass" (← checkCertificate g0 0 c) "passed"
  -- a replaced constructor: the proof names another Element, which the kernel refuses
  let proof := String.fromUTF8! ⟨c.proof.toArray⟩
  let tampered := { c with proof := (proof.replace "70010" "70011").toUTF8.toList }
  expect "proof" (← checkCertificate g0 0 tampered) "failed at proof"
  -- swapped declarations: those of a signature with another predicate
  let other := "holds_70001 : id -> term -> type.\nholds_no : holds_70001 M (tref S) <- edb (f_el S (mkid 3) (mkid 4)).\n"
  match Elpi.Host.lfLoad sigName (lfPrelude ++ other) ["edb"] with
  | .ok lp =>
    let .ok src := Elpi.Host.lfExportSource lp | throw (.userError "export")
    expect "re-export" (← checkCertificate g0 0 { c with decls := src.toUTF8.toList }) "failed at re-export"
  | .error e => throw (.userError s!"{e}")
  -- sorryAx: a proof of the statement with an axiom the check refuses
  let sorryProof := s!"(@sorryAx {st.src} (@Bool.false))"
  expect "axioms" (← checkCertificate g0 0 { c with proof := sorryProof.toUTF8.toList }) "failed at axioms"
  -- a fact that does not hold in the Frame: proved over a larger Frame, checked against the real one
  let big := g0 ++ [mk 70012 1 2]
  let some (cb, _) ← build big 5 70012 | throw (.userError "no certificate")
  let forged := { cb with frameDigest := c.frameDigest }
  expect "facts" (← checkCertificate g0 0 forged) "failed at facts"
  -- a stale Certificate below a compaction horizon is neither passed nor failed
  let later := g0 ++ [mk 70013 1 2]
  expect "unverifiable" (← checkCertificate later 30 c) "unverifiable"
  -- at or above the horizon the view as of the judged time is rebuilt, and the stale Certificate still has no frame
  expect "frame" (← checkCertificate later 0 c) "failed at frame"

-- the axiom step refuses a declared axiom and Lean.ofReduceBool
#eval show IO Unit from do
  let env ← freshEnv
  let src := "axiom myAx : 1 = 2\ntheorem usesAx : 1 = 2 := myAx\ntheorem usesNative : 2 + 2 = 4 := by native_decide\ntheorem clean : 1 = 1 := rfl\n"
  let (env, err) ← elabDecls env src
  if let some m := err then throw (.userError m)
  let a1 ← axiomsOf env `usesAx
  unless a1.contains `myAx && !(a1.all okAxioms.contains) do throw (.userError s!"declared axiom: {a1}")
  let a2 ← axiomsOf env `usesNative
  -- `native_decide` rests on Lean.ofReduceBool, which Lean wraps in an axiom of its own
  unless !a2.isEmpty && !(a2.all okAxioms.contains) do throw (.userError s!"native_decide: {a2}")
  unless (← axiomsOf env `clean).isEmpty do throw (.userError "clean")

-- the same, over a graph the kernel committed (as `metastrudel-ref cert-check` reads one)
open Sc in
#eval show IO Unit from do
  let steps : List (Delta × Timestamp) :=
    [([atom 70010 1 2, atom 70001 1 P.Node.raw,
       link 70020 1 Chk.lfSource.raw 70001 (.val (.str rules.toUTF8.toList))], 100)]
  let (g, outs) := replay blake3 steps
  unless outs.all isOk do throw (.userError "the graph does not commit")
  let f := frame g (ob 70010)
  match ← buildCertificate (lfPrelude ++ rules) (ob 70010) 100 (frameDigest f) f (goal 70010) 10000 with
  | .certificate c _ =>
    expect "committed graph" (← checkCertificate g 0 c) "passed"
    -- the hex of the encoding round-trips, as the file `cert-check` reads
    unless (hexBytes (bytesHex (encodeCert c))).bind decodeCert == some c do throw (.userError "hex")
  | _ => throw (.userError "no certificate")

end CheckTests
end Cert
end Metastrudel

-- @tg: verifies:: [[openspec:certified-checking#Certificates add no axioms#Certificate using native_decide]] {level: unit}
-- The proof syntax holds applications of constants only, so a term resting on `Lean.ofReduceBool`
-- cannot be written as a Certificate; the check refuses it as it refuses `sorryAx`, because the
-- axiom list of step 5 is closed and names neither.
#guard Metastrudel.Cert.okAxioms == [`propext, `Quot.sound, `Classical.choice]
#guard !Metastrudel.Cert.okAxioms.contains `Lean.ofReduceBool && !Metastrudel.Cert.okAxioms.contains `sorryAx
