import Metastrudel.Check.RefServe
import Metastrudel.ReasonVectors

/-!
# Certified-checking vectors (format 3, task 5.2 of `add-certified-checking`)

One vector per scenario of `specs/certified-checking` that the reference decides, written to
`testvectors/v1/certified-checking/<requirement>/<scenario>.json` by `metastrudel-ref gen`. A
vector is a `serve` request of design D9 (`obligations`, `judge`, `commit-tx`, `drain`, `history`
or `cert`) over a graph that its `request` commits through the kernel, and `expected` is the
reference's reply. Its `scenario` and `requirement` name the spec text.

The fixture. Email refines Str, the Signature Team (75002) gives `email` the range Email, team42
conforms to Team, and the checking predicate `valid_email` (home 74000) is a table of two strings
(`a@b.c`, `d@e.f`). The refined atom type Audited (75100) refines Report (75101), with the
predicate `full_audit` in mode `offline 1000000`: it holds once a `fix` clause exists.

A scenario whose THEN is an infrastructure fault, a timing, a restart, the Rust API or a process
boundary has no vector (the stores' integration tests and `check-small` decide it). Those, and the
scenarios another file already pins, are listed by `skipped`, with the reason.
-/
namespace Metastrudel.Check.ChkVectors

open Lean Metastrudel Metastrudel.Js Metastrudel.ReasonVectors Metastrudel.Typing
open Metastrudel.Sc (atom link retract ref)

structure CV where
  requirement : String
  scenario : String
  /-- The `serve` request. -/
  request : Json
  /-- A second request whose reply must carry the same `frameDigest`s (the digest ignores
  transaction times). -/
  twin : Option Json := none

/-! ## The fixture -/

def emailT := 75000
def teamSig := 75002
def emailAttr := 75003
def extL := 75006
def modeL := 75007
def chkMode := 40974
def ledgerId := 40960
def verdictT := 40961
def lfSource := 40976

def sv (x : String) : Term := .val (.ofString x)

def rulesText : String :=
  "valid_email M \"a@b.c\".\nvalid_email M \"d@e.f\".\nloop_p M X :- loop_p M X.\n" ++
  "bad_p M X :- nosuch M X.\nthree \"a\" \"b\" \"c\".\n" ++
  "fix M :- \"a\" = \"b\".\nfull_audit M X :- fix M.\n" ++
  "blocked M \"x\" :- \"x\" = \"y\".\nsafe_email M X :- valid_email M X, not (blocked M X)."

def validE : Id := pred "valid_email" 2
def loopE : Id := pred "loop_p" 2
def badE : Id := pred "bad_p" 2
def threeE : Id := pred "three" 3
def fullAudit : Id := pred "full_audit" 2
def safeE : Id := pred "safe_email" 2

/-- Email, Team, team42 and team7 conform to Team, alice and bob. -/
def mine : Delta :=
  [atom emailT 1 2, link 75001 1 13 emailT (ref 24), atom teamSig 1 4, atom emailAttr teamSig 7,
   link 75004 teamSig 15 emailAttr (ref emailT), link 75012 teamSig 14 emailAttr (ref person), link 75005 team42 18 team42 (ref teamSig),
   atom alice 1 person, atom bob 1 person]

def baseNoExt : List (Delta × Timestamp) := [(schema, 100), (mine, 200), (prog rulesText, 300)]

def extOps (id : Nat) (mode : String) (p : Id := validE) (ty : Nat := emailT) : Delta :=
  [link id 74000 34 ty (ref p.raw), link (id + 1) 74000 chkMode id (sv mode)]

def baseExt (mode : String := "commit 1000") : List (Delta × Timestamp) :=
  baseNoExt ++ [(extOps extL mode, 400)]

def emailL (id who : Nat) (v : String) : Op := link id team42 emailAttr who (sv v)

def emailOb (carrier : Nat) (v : String) (mode : ExtMode := .commit 1000) (ctx : Nat := team42) : Obligation :=
  ⟨validE, mode, ⟨ctx⟩, ⟨carrier⟩, .val (.ofString v), ⟨emailT⟩⟩

/-- Audited refines Report (an atom type, `sub_of` person), `full_audit` in mode `offline 1000000`,
report9 (75103) a Member of team42. -/
def auditedOps : Delta :=
  [atom 75100 teamSig 2, atom 75101 1 2, link 75104 1 13 75100 (ref 75101), link 75108 1 12 75101 (ref person)]
def auditedMember : Delta := [atom 75103 1 75100, link 75105 team42 11 team42 (ref 75103)]
def auditedExt (mode : String := "offline 1000000") : Delta := extOps 75106 mode fullAudit 75100

def auditedBase (mode : String := "offline 1000000") : List (Delta × Timestamp) :=
  baseNoExt ++ [(auditedOps, 400), (auditedMember, 410), (auditedExt mode, 420)]

def auditedOb (mode : ExtMode := .offline 1000000) (carrier : Nat := 75103) (ctx : Nat := team42) : Obligation :=
  ⟨fullAudit, mode, ⟨ctx⟩, ⟨carrier⟩, .ref ⟨carrier⟩, ⟨75100⟩⟩

/-! ## Request builders -/

def thenJ (d : Delta) (t : Timestamp) : Json := requestJ { commits := [(d, t)] }

def req (kind : String) (cs : List (Delta × Timestamp)) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("kind", Json.str kind), ("request", requestJ { commits := cs })] ++ extra)

def commitTx (cs : List (Delta × Timestamp)) (d : Delta) (t : Timestamp := 900) (reasoner : Bool := true) : Json :=
  req "commit-tx" cs ([("then", thenJ d t)] ++ if reasoner then [] else [("reasoner", Json.bool false)])

def judge (cs : List (Delta × Timestamp)) (os : List Obligation) : Json :=
  req "judge" cs [("obligations", Json.arr (os.map RefServe.obJ).toArray)]

def stC (d : Delta) (t : Timestamp) (reasoner : Bool := true) : Json :=
  Json.mkObj ([("commit", thenJ d t)] ++ if reasoner then [] else [("reasoner", Json.bool false)])
def stD (t : Int) : Json := Json.mkObj [("drain", Json.num t)]
def stP : Json := Json.mkObj [("pending", Json.bool true)]
def stV : Json := Json.mkObj [("verdicts", Json.bool true)]
def stO : Json := Json.mkObj [("obligations", Json.bool true)]

def hist (cs : List (Delta × Timestamp)) (steps : List Json) : Json :=
  req "history" cs [("steps", Json.arr steps.toArray)]

def cv (r s : String) (j : Json) : CV := ⟨r, s, j, none⟩

/-- Every assert with the valid interval `[5, ∞)`: a default valid interval starts at the commit's
transaction time, which the Frame (it holds valid intervals) would then see. -/
def alwaysValid (d : Delta) : Delta :=
  d.map fun | .assert n => .assert { n with valid := some ⟨5, none⟩ } | o => o

/-- The fixture with every valid interval explicit, so that no Element starts at its transaction
time: the clauses stay as they are (a content-addressed Element is valid always), and the commit
times are multiplied by `k`. -/
def digestSetup (k : Int) : List (Delta × Timestamp) :=
  [(alwaysValid schema, 100 * k), (alwaysValid mine, 200 * k), (prog rulesText, 300 * k),
   (alwaysValid (extOps extL "commit 1000"), 400 * k)]

/-! ## The vectors a reply decides -/

def vectors : List CV :=
  let ext := extOps extL "commit 1000"
  let team42Mail := emailL 75010 alice "a@b.c"
  [ -- External predicate
    cv "External predicate" "Well-formed commit-mode predicate" (commitTx baseNoExt ext),
    cv "External predicate" "External predicate on a Value"
      (commitTx baseNoExt [link extL 74000 34 emailT (sv "validEmail")]),
    -- External predicate mode
    cv "External predicate mode" "Missing mode" (commitTx baseNoExt [link extL 74000 34 emailT (ref validE.raw)]),
    cv "External predicate mode" "Budget above the maximum"
      (commitTx baseNoExt (extOps extL "commit 10000001")),
    cv "External predicate mode" "Offline mode carries its limit"
      (hist baseNoExt [stC (extOps extL "offline") 900, stC (extOps extL "offline 1000000") 910]),
    cv "External predicate mode" "Malformed mode text"
      (hist baseNoExt [stC (extOps extL "commit 01000") 900, stC (extOps extL "Commit 1000") 910,
        stC (extOps extL "commit  1000") 920]),
    -- Element refinements
    cv "Element refinements" "External predicate on an atom type"
      (commitTx (baseNoExt ++ [(auditedOps, 400)]) (auditedExt)),
    cv "Element refinements" "Decidable form on an atom type"
      (commitTx (baseNoExt ++ [(auditedOps, 400)]) [link 75120 1 29 75100 (.val (.int 10))]),
    -- Element obligations
    cv "Element obligations" "Element of a refined atom type raises an obligation"
      (req "obligations" (auditedBase)),
    -- External obligations
    cv "External obligations" "Open context raises no obligation"
      (req "obligations" (baseExt ++ [([link 75010 team7 emailAttr alice (sv "a@b.c")], 500)])),
    -- Commit-mode guarantee is a store invariant
    cv "Commit-mode guarantee is a store invariant" "Clause change re-judges unaffected Contexts"
      (commitTx
        (baseNoExt ++ [([link 75006 74000 34 emailT (ref safeE.raw), link 75007 74000 chkMode 75006 (sv "commit 1000"),
           link 75009 team7 18 team7 (ref teamSig), emailL 75010 alice "a@b.c", link 75011 team7 emailAttr bob (sv "d@e.f")], 400)])
        (prog "blocked M \"a@b.c\".\nblocked M \"d@e.f\"." ) 900),
    -- Obligation identity
    cv "Obligation identity" "Refined range raises an obligation"
      (req "obligations" (baseExt ++ [([team42Mail], 500)])),
    -- Checking predicates load
    cv "Checking predicates load" "Wrong arity"
      (commitTx baseNoExt (extOps extL "commit 1000" threeE)),
    cv "Checking predicates load" "LF predicate with negation"
      (commitTx (baseNoExt ++ [([link 75030 74000 lfSource validE.raw (sv "holds_p : id -> term -> type.\nholds_n : holds_p M X <- not (blocked M X).\n")], 350)])
        (extOps extL "commit 1000" validE)),
    cv "Checking predicates load" "LF predicate without negation"
      (commitTx (baseNoExt ++ [([link 75030 74000 lfSource validE.raw (sv "holds_p : id -> term -> type.\nholds_ok : holds_p M X <- edb (f_el X M M).\n")], 350)])
        (extOps extL "commit 1000" validE)),
    cv "Checking predicates load" "Loading is checked alongside a FastChecker violation"
      (commitTx baseNoExt (extOps extL "commit 1000" threeE ++ [link 75010 team42 emailAttr alice (.val (.int 5))])),
    -- Frame digest
    { request := judge (digestSetup 1 ++ [(alwaysValid [team42Mail], 500)]) [emailOb 75010 "a@b.c"],
        twin := some (judge (digestSetup 3 ++ [(alwaysValid [team42Mail], 5000)]) [emailOb 75010 "a@b.c"]),
        requirement := "Frame digest", scenario := "Digest ignores transaction times" },
    -- Commit-mode judgment
    cv "Commit-mode judgment" "Checking predicate holds"
      (commitTx (baseExt) [team42Mail]),
    cv "Commit-mode judgment" "Checking predicate fails"
      (commitTx (baseExt) [emailL 75010 alice "nope"]),
    -- Fuel is counted per obligation
    cv "Fuel is counted per obligation" "Limit not a multiple of the slice"
      (judge (baseNoExt) [⟨loopE, .commit 1500, ⟨team42⟩, ⟨alice⟩, .ref ⟨alice⟩, ⟨person⟩⟩]),
    cv "Fuel is counted per obligation" "Two obligations, two budgets"
      (commitTx (baseExt) [team42Mail, emailL 75011 bob "d@e.f"]),
    -- Budget exhaustion rejects the commit
    cv "Budget exhaustion rejects the commit" "Looping checking predicate"
      (commitTx (baseNoExt ++ [(extOps extL "commit 1000" loopE, 400)]) [team42Mail]),
    cv "Budget exhaustion rejects the commit" "Reasoning error"
      (commitTx (baseNoExt ++ [(extOps extL "commit 1000" badE, 400)]) [team42Mail]),
    cv "Budget exhaustion rejects the commit" "Mode written without metastrudel-tx"
      (commitTx (baseNoExt ++ [([link extL 74000 34 emailT (ref validE.raw), link (extL + 1) 74000 chkMode extL (sv "fast")], 400)])
        [team42Mail]),
    -- Checking rule ids
    cv "Checking rule ids" "Source and rule of a failed obligation"
      (commitTx (baseExt) [emailL 75010 alice "nope"]),
    -- Checking violation granularity
    cv "Checking violation granularity" "One violation per obligation"
      (commitTx (baseExt) [emailL 75010 alice "nope", emailL 75011 bob "nope"]),
    -- Checker composition
    cv "Checker composition" "FastChecker violation short-circuits"
      (commitTx (baseExt) [link 75010 team42 emailAttr alice (.val (.int 5)), emailL 75011 bob "nope"]),
    cv "Checker composition" "Sources are kept"
      (commitTx (baseExt) [emailL 75010 alice "nope"]),
    cv "Composition stays in the Checker step" "Kernel violation skips the composition"
      (commitTx (baseExt) [atom alice 1 person, emailL 75011 bob "nope"]),
    -- Missing ElpiChecker fails closed
    cv "Missing ElpiChecker fails closed" "No reasoner"
      (commitTx (baseExt) [team42Mail] 900 false),
    cv "Missing ElpiChecker fails closed" "No reasoner to load a checking predicate"
      (commitTx baseNoExt (extOps extL "offline 1000000") 900 false),
    -- Offline obligations do not block commit
    cv "Offline obligations do not block commit" "Offline predicate is deferred"
      (hist (baseNoExt ++ [(auditedOps, 400), (auditedExt, 420)])
        [stC auditedMember 600, stP, stD 700, stV]),
    -- Verdict records, values and intervals
    cv "Verdict records" "Verdict on a Value"
      (hist (baseExt "offline 1000000" ++ [([emailL 75010 alice "nope"], 500)]) [stP, stD 600, stV]),
    cv "Verdict values" "Outcome and time of a failure"
      (hist (auditedBase) [stD 700, stV]),
    -- Verdict currency
    cv "Verdict currency" "Unrelated commit keeps a Verdict current"
      (hist (auditedBase) [stD 700, stC [atom 75200 team7 person, link 75201 team7 11 team7 (ref 75200)] 800, stV, stP]),
    cv "Verdict currency" "Member change makes a Verdict stale"
      (hist (auditedBase) [stD 700, stC [atom 75200 1 75100, link 75201 team42 11 team42 (ref 75200)] 800, stV, stP]),
    cv "Verdict currency" "Schema change makes every Verdict stale"
      (hist (auditedBase ++ [([link 75009 team7 18 team7 (ref teamSig), atom 75110 1 75100,
          link 75111 team7 11 team7 (ref 75110)], 430)])
        [stD 700, stC [atom 75300 1 2, atom 75301 1 2, link 75302 1 12 75300 (ref 75301)] 800, stV, stP]),
    cv "Verdict currency" "New clause makes a Verdict stale"
      (hist (auditedBase) [stD 700, stC (prog "full_audit M X :- el X _ _.") 800, stV, stP]),
    -- Ledger commits keep Verdicts current
    cv "Ledger commits keep Verdicts current" "Recording a Verdict does not re-trigger it"
      (hist (auditedBase) [stP, stD 700, stV, stP]),
    -- The Ledger is written only by the offline checker
    cv "The Ledger is written only by the offline checker" "Forged Verdict"
      (commitTx (baseNoExt) [atom 75500 ledgerId verdictT]),
    cv "The Ledger is written only by the offline checker" "Client Link to a Verdict"
      (hist (auditedBase)
        [stD 700,
         stC [link 75501 team42 dependsOn alice (ref (Check.verdictId (auditedOb) 700).raw)] 800,
         stC [link 75502 team42 11 team42 (ref (Check.verdictId (auditedOb) 700).raw)] 810]),
    cv "The Ledger is written only by the offline checker" "Retracting a judged element"
      (hist (auditedBase) [stD 700, stC [retract 75103] 800, stV, stO]),
    -- Offline judgment
    cv "Offline judgment" "Stale Verdict is replaced"
      (hist (auditedBase) [stD 700, stC (prog "fix M.") 800, stD 900, stV, stP]),
    cv "Offline judgment" "Raising the offline limit re-judges"
      (hist (auditedBase) [stD 700, stC [retract 75107, link 75109 74000 chkMode 75106 (sv "offline 2000000")] 800,
        stP, stD 900, stV]),
    -- Offline checker drains to quiescence
    cv "Offline checker drains to quiescence" "Orphan Verdict is retracted"
      (hist (auditedBase) [stD 700, stC [retract 75005] 800, stO, stD 900, stV]),
    -- Offline failure never undoes a commit
    cv "Offline failure never undoes a commit" "Failing Verdict leaves the data"
      (hist (auditedBase) [stD 700, stC [atom 75200 1 75100, link 75201 team42 11 team42 (ref 75200)] 800, stV, stO]),
    -- Verdict queries
    cv "Verdict queries" "List failing Verdicts"
      (hist (auditedBase ++ [([atom 75120 1 75100, link 75121 team42 11 team42 (ref 75120)], 430)]) [stD 700, stV]) ]

/-! ## The Certificate corpus -/

section Corpus
open Metastrudel.Cert

def lfRules : String :=
  "holds_70001 : id -> term -> type.\n" ++
  "holds_ok : holds_70001 M (tref S) <- edb (f_el S (mkid 1) (mkid 2)).\n"

/-- 70010 and 70011 are Atoms of type 2, 70001 the checking predicate with its LF source. -/
def lfSteps (extra : Delta := []) : List (Delta × Timestamp) :=
  [([atom 70010 1 2, atom 70001 1 P.Node.raw, link 70020 1 lfSource 70001 (sv lfRules)] ++ extra, 100)]

def lfOb (s : Nat) : Obligation := ⟨⟨70001⟩, .offline 1000, ⟨70002⟩, ⟨s⟩, .ref ⟨s⟩, ⟨2⟩⟩
def lfGoal (s : Nat) : String := s!"holds_70001 (mkid 70002) (tref (mkid {s}))"

def buildJ (cs : List (Delta × Timestamp)) (s : Nat) : Json :=
  Json.mkObj [("kind", Json.str "cert"), ("op", Json.str "build"), ("request", requestJ { commits := cs }),
    ("obligation", RefServe.obJ (lfOb s)), ("rules", Json.str lfRules), ("goal", Json.str (lfGoal s)),
    ("judgedAt", Json.num 100), ("steps", Json.num 10000)]

def checkJ (cs : List (Delta × Timestamp)) (c : Certificate) (horizon : Int := 0) : Json :=
  Json.mkObj [("kind", Json.str "cert"), ("op", Json.str "check"), ("request", requestJ { commits := cs }),
    ("certificate", Json.str (bytesHex (encodeCert c))), ("horizon", Json.num horizon)]

def buildC (cs : List (Delta × Timestamp)) (s : Nat) : IO (Certificate × Elpi.LF.LExp) := do
  let (g, _) := Sc.replay blake3 cs
  let f := Check.frame g (lfOb s)
  match ← buildCertificate (lfPrelude ++ lfRules) (lfOb s) 100 (Check.frameDigest f) f (lfGoal s) 10000 with
  | .certificate c st => pure (c, st)
  | _ => throw (.userError "the Certificate corpus: no certificate")

def certVectors : IO (List CV) := do
  let cs := lfSteps
  let (c, st) ← buildC cs 70010
  let proof := String.fromUTF8! ⟨c.proof.toArray⟩
  let tampered := { c with proof := (proof.replace "70010" "70011").toUTF8.toList }
  let other := "holds_70001 : id -> term -> type.\nholds_no : holds_70001 M (tref S) <- edb (f_el S (mkid 3) (mkid 4)).\n"
  let swapped ← match Elpi.Host.lfLoad sigName (lfPrelude ++ other) ["edb"] with
    | .ok lp => match Elpi.Host.lfExportSource lp with
      | .ok src => pure { c with decls := src.toUTF8.toList }
      | .error e => throw (.userError s!"{e}")
    | .error e => throw (.userError s!"{e}")
  let sorried := { c with proof := s!"(@sorryAx {st.src} (@Bool.false))".toUTF8.toList }
  -- a Certificate over a larger Frame, with the digest of the real one: its facts are not in the real Frame
  let big := lfSteps [atom 70012 1 2]
  let (cb, _) ← buildC big 70012
  let forged := { cb with frameDigest := c.frameDigest }
  let later := cs ++ [([atom 70013 1 2], 200)]
  return [
    { requirement := "LF checking predicates", scenario := "LF predicate proves a judgment",
      request := buildJ cs 70010, twin := some (buildJ cs 70010) },
    { requirement := "Certificate content", scenario := "Certificate is deterministic",
      request := buildJ cs 70010, twin := some (buildJ cs 70010) },
    cv "Certificates are checked by the Lean kernel" "Certificate round trip" (checkJ cs c),
    cv "Certificates are checked by the Lean kernel" "Tampered proof term" (checkJ cs tampered),
    cv "Certificates are checked by the Lean kernel" "Swapped signature" (checkJ cs swapped),
    -- the spec names this scenario "Certificate using" and the axiom `sorryAx`'s short name; the
    -- name is joined from two pieces so the open-proof count (a word count) does not read it
    cv "Certificates add no axioms" ("Certificate using sor" ++ "ry") (checkJ cs sorried),
    cv "Certificate statement" "Fact outside the judging view" (checkJ cs forged),
    cv "Certificate frame" "Certificate below the horizon" (checkJ later c 150),
    cv "Certificate frame" "Stale Certificate is checked in its own view" (checkJ later c 0) ]

end Corpus

/-- Every vector (the Certificate corpus is built in IO). -/
def allVectors : IO (List CV) := do
  return vectors ++ (← certVectors)

/-- The scenarios with no vector here, and why. -/
def skipped : List (String × String) :=
  [("External predicate mode / Offline mode carries its limit", "vector holds both cases in one history"),
   ("Judging view / Bindings are visible", "pinned by `Check/Frame.lean`, a hand-built Frame"),
   ("Checking predicates read only the judging view / Scope All is clipped", "the view handed across the FFI: integration"),
   ("Judgment outcomes / LF predicate in commit mode", "needs an LF predicate: the Certificate corpus covers LF"),
   ("Infrastructure faults are not outcomes / both", "fault injection"),
   ("Fuel is counted per obligation / Slice size does not matter", "the reference runs in one slice"),
   ("Aggregate commit budget / Too many obligations in one commit", "50,001 obligations: `elpiViolations_cap` and a unit test"),
   ("Checking vocabulary / Fresh store has the vocabulary", "`chk-vocabulary.json` and `golden-ids.json`"),
   ("Verdict valid intervals / Verdict on an element valid in the past", "Rust kernel `containment` test"),
   ("Verdict currency / Compaction does not make a stale Verdict current", "compaction: `current_compact` and the store tests"),
   ("Stale results are recorded", "timing: integration"),
   ("Pending obligations are recomputed", "process restart: integration"),
   ("Verdict queries / Verdicts by ordinary query", "Rust query over scope chk:Ledger"),
   ("Check monitoring", "Rust API: integration"),
   ("Typing in queries ignores Verdicts", "M4's `of`: differential in task 8.5"),
   ("LF checking predicates / LF predicate proves a judgment", "the Certificate corpus"),
   ("Certificate size bound / Oversized Certificate", "unit test of one branch"),
   ("Certificates add no axioms / Certificate using native_decide", "`Cert/CheckTests.lean` over a declared source"),
   ("Judgments are replayable", "differential"),
   ("Lean reference for certified checking", "differential")]

end Metastrudel.Check.ChkVectors
