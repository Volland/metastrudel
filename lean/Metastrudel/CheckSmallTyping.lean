import Metastrudel.FastCheck
import Metastrudel.CheckSmall

/-!
# Small-scope model check of typing (`metastrudel-ref check-small --typing`)

Design D10 of `add-typing`: the laws of `FastCheck.lean` checked by
evaluation, chiefly `affected_complete`, the tracked exception of task 6.3. Three sources of
graphs, each explored breadth-first from the prelude by kernel commits of at
most 2 operations (any Checker may have made them, so the graphs need not be
typed-well-formed), up to a bound on live client Elements:

* `exhaustive`: every graph reachable over `exVocab` with at most 6 client
  Elements (witnesses for clauses 1–3 of design D5);
* `ext-chains`: `extCore` (A `extends` B, a Context conforming to A) plus
  `extVocab`, at most 10 client Elements (clause 4: B `extends` C, C's rules);
* `ref-chains`: `refCore` (Adult `refines` Age `refines` Int, a Signature and
  a Context conforming to it) plus `refVocab`, at most 11 client Elements
  (clause 5 and its downward closure, TY-01). Design D10 says 10; the witness
  needs 11, because the `layer` rule keeps a Signature from being the subject
  of the data Link, so the Context cannot be the Signature itself.

For every kernel-clean candidate of every delta of at most 2 operations on
every such graph it checks:

* `affected_complete`: every closed Context or Signature of `c.G` or `c.P`
  outside `affected c` keeps its judgment, and the refinement judgment is
  unchanged unless `refTouched c`;
* `fastCheck c = fullCheck c` when `c.G` is typed-well-formed
  (`fastcheck_preserves_typedwf`, and `fastcheck_sound`/`exact` on lists);
* `conformsB`, `sigConsistentB`, `refinementsOkB` agree with their violation
  lists on `c.P`, and `refined_sound` on every link object of `c.P`.

`--disable-affected N` (N in 1–5, or `5d` for the downward closure `Δ↓` of
clause 5) removes that clause from `affected` and must make the check fail.
The first counterexample is the first candidate, in search order, whose graph
before is typed-well-formed and on which the mutated `fastCheck` differs from
`fullCheck`; it is written as a two-commit vector (assert the graph, then the
delta) and must equal the clause's named witness (`witnesses`), which
`metastrudel-ref gen` writes to `testvectors/v2/typing/coverage/`.
-/
namespace Metastrudel.CheckSmallTyping
open Metastrudel.Sc Metastrudel.Typing

/-! ## Mutated affected sets -/

/-- Clause 5 with or without the downward closure `Δ↓`. -/
def clause5D (down : Bool) (c : Cand) (S : List Element) : List Id :=
  let d := if down then deltaDown c S else delta5 c
  let U := PS.reachFrom (ordEdges S) ((ordEdges S).length + 1) d d
  if U.isEmpty then [] else
  (closedContexts S).filter (fun M => (contextNames S M).any U.contains) ++
  (signatures S).filter (fun s => (sigNames S s).any U.contains)

/-- `affectedIn` with clause `dis` removed (`""` removes nothing). -/
def affectedInD (dis : String) (c : Cand) (S : List Element) : List Id :=
  (if dis == "1" then [] else clause1 c S) ++ (if dis == "2" then [] else clause2 c S) ++
  (if dis == "3" then [] else clause3 c S) ++ (if dis == "4" then [] else clause4 c S) ++
  (if dis == "5" then [] else clause5D (dis != "5d") c S)

def affectedD (dis : String) (c : Cand) : List Id := sortIds (affectedInD dis c c.G ++ affectedInD dis c c.P)

def fastCheckD (dis : String) (c : Cand) : List Violation :=
  sortViolations ((affectedD dis c).flatMap (judged c.P) ++
    (if refTouched c then refinementViolations c.P else []))

def clauses : List String := ["1", "2", "3", "4", "5", "5d"]

/-! ## Vocabularies (fixed ids, homes in Root unless stated) -/

def int (i : Int) : Term := .val (.int i)
def str (s : String) : Term := .val (.ofString s)

-- exhaustive
def xT := 81001      -- a type
def xS := 81002      -- a Signature
def xM := 81003      -- a Context
def xX := 81006      -- T instance homed in M
def xY := 81007      -- T instance homed in Root
def xL := 81009      -- a link type
def xP := 81012      -- a Parameter of S

def exVocab : List Op :=
  [atom xT 1 2, atom xS 1 4, atom xM 1 10,
   link 81004 1 18 xM (ref xS),              -- M conforms_to S, homed in Root
   link 81005 xM 18 xM (ref xS),             -- M conforms_to S, homed in M
   atom xX xM xT, atom xY 1 xT,
   link 81008 1 11 xM (ref xY),              -- Membership M → y, homed in Root
   atom xL 1 3,
   link 81010 1 11 xS (ref xT),              -- S's member type T
   link 81011 xS 15 xL (ref xT),             -- rule `L range T` in S
   atom xP xS 5,
   link 81013 1 xP 81004 (ref xT),           -- Binding P → T on the Root conformance
   link 81014 xM xL xX (ref xS)]             -- an L Link in M

-- ext-chains
def eA := 82001
def eB := 82002
def eC := 82003
def eM := 82005
def eT := 82007

def extCore : List Op :=
  [atom eA 1 4, atom eB 1 4, atom eC 1 4, link 82004 1 19 eA (ref eB), atom eM 1 10,
   link 82006 1 18 eM (ref eA)]

def extVocab : List Op :=
  [link 82008 1 19 eB (ref eC),              -- B extends C
   atom eT 1 2,
   link 82009 1 11 eC (ref eT),              -- C's member type T
   link 82010 eC 16 82009 (str "1..*"),      -- member cardinality of T in C
   atom 82011 eM eT,                         -- a T in M
   link 82012 1 11 eA (ref eT)]              -- A's member type T

-- ref-chains
def rAge := 83001
def rAdult := 83003
def rSig := 83020
def rM := 83005
def rL := 83007

def refCore : List Op :=
  [atom rAge 1 2, link 83002 1 13 rAge (ref 22), atom rAdult 1 2, link 83004 1 13 rAdult (ref rAge),
   atom rSig 1 4, atom rM 1 10, link 83006 1 18 rM (ref rSig)]

def refVocab : List Op :=
  [atom rL 1 3,
   link 83008 1 11 rSig (ref rL),            -- Sig's member type `age`
   link 83009 rSig 15 rL (ref rAdult),       -- rule `age range Adult` in Sig
   link 83010 rM rL rM (int 20),             -- an age Link to Int 20 in M
   link 83011 1 30 rAge (int 10),            -- Age max_value 10
   link 83012 1 29 rAge (int 0),             -- Age min_value 0
   link 83013 1 30 rAdult (int 10)]          -- Adult max_value 10

structure GraphSource where
  name : String
  core : List Op
  vocab : List Op
  bound : Nat

def sources : List GraphSource :=
  [⟨"exhaustive", [], exVocab, 6⟩, ⟨"ext-chains", extCore, extVocab, 10⟩, ⟨"ref-chains", refCore, refVocab, 11⟩]

/-! ## The search -/

def opId : Op → Id
  | .assert n => n.id
  | .retract i => i

def clientIds (g : Graph) : List Nat :=
  ((g.liveSet.filter fun e => !isPreludeId e.id).map (·.id.raw)).mergeSort (· ≤ ·)

/-- The asserts of `vocab` for the live client ids of `g`, in vocabulary order. -/
def stateDelta (vocab : List Op) (g : Graph) : Delta :=
  let live := clientIds g
  vocab.filter fun o => live.contains (opId o).raw

structure Failure where
  source : String
  /-- The graph before, as one delta from the prelude, and the delta. -/
  state : Delta
  delta : Delta
  why : String

structure Report where
  states : Nat := 0
  candidates : Nat := 0
  kernelClean : Nat := 0
  typedWF : Nat := 0
  /-- Candidates on which the judgment of some `m` outside the (mutated) affected set changed. -/
  incomplete : Nat := 0
  failure : Option Failure := none

def judgeCands (c : Cand) : List Id :=
  dedupIds (closedContexts c.G ++ signatures c.G ++ closedContexts c.P ++ signatures c.P)

-- @tg: verifies:: [[openspec:typing#Conformance#Decision agrees with the judgment]] {level: unit}
-- @tg: verifies:: [[openspec:typing#Signature consistency#Signature decision agrees with the judgment]] {level: unit}
-- @tg: verifies:: [[openspec:typing#Refinement judgment#Refinement decision agrees with the judgment]] {level: unit}
/-- The laws on one kernel-clean candidate: `(complete, fastOk, sideOk, why)`. -/
def checkCand (dis : String) (c : Cand) (wfG : Bool) : Bool × Bool × Bool × String := Id.run do
  let aff := affectedD dis c
  let changed := (judgeCands c).filter fun m => !aff.contains m && judged c.G m != judged c.P m
  let refOk := refTouched c || refinementViolations c.G == refinementViolations c.P
  let complete := changed.isEmpty && refOk
  let fastOk := !wfG || fastCheckD dis c == fullCheck c
  -- unmutated: `affectedD ""` is `affected`, and the Bool decisions and `refined_sound`
  let side := dis != "" || (aff == affected c &&
    (closedContexts c.P).all (fun M => conformsB holdsAll c.P M == (contextViolations holdsAll c.P M).isEmpty) &&
    (signatures c.P).all (fun s => sigConsistentB c.P s == (sigViolations c.P s).isEmpty) &&
    refinementsOkB c.P == (refinementViolations c.P).isEmpty &&
    (!refinementsOkB c.P || refinedSoundOn c.P))
  let why := if !complete then s!"judgment changed outside affected for {changed.map (·.raw)} (refinements unchanged: {refOk})"
    else if !fastOk then s!"fastCheck {(fastCheckD dis c).map Fx.toV} ≠ fullCheck {(fullCheck c).map Fx.toV}"
    else if !side then "a Bool decision, affectedD or refined_sound disagrees" else ""
  return (complete, fastOk, side, why)
where
  /-- `refined_sound`: a Term typed by a refined type `r` (base `p`) in a closed
  Context is a Value of primitive `p` meeting the predicates of every type `r` refines. -/
  refinedSoundOn (S : List Element) : Bool :=
    let terms := S.filterMap (·.object?)
    let ctxs := closedContexts S ++ [P.Root]
    (refCands S).all fun r => match baseOf S r with
      | none => true
      | some p => ctxs.all fun M => terms.all fun t =>
        let k := match t with | .ref x => x | .val _ => M
        !typedB holdsAll S M k t r || match t with
          | .val v => primType v == p && (reachRefines S r).all fun r' => predsB holdsAll S M k r' v
          | .ref _ => false

/-- Explore one source; `dis` is the disabled clause (`""` for none). Stops at
the first failure: in the unmutated run any law failing, in a mutated run
`fastCheck ≠ fullCheck` on a typed-well-formed graph before. -/
def runSource (src : GraphSource) (dis : String) : Report := Id.run do
  let g0 := match commit blake3 prelude src.core 1 with | .ok (g, _) => g | .error _ => prelude
  let vocab := src.core ++ src.vocab
  let mut frontier : List Graph := [g0]
  let mut seen : List (List Nat) := [clientIds g0]
  let mut rep : Report := { states := 1 }
  while !frontier.isEmpty do
    let mut next : List Graph := []
    for g in frontier do
      let live := clientIds g
      let ops := (vocab.filter fun o => !live.contains (opId o).raw) ++
        (live.filter (fun i => vocab.any (fun o => (opId o).raw == i))).map fun i => Op.retract ⟨i⟩
      let deltas := (CheckSmall.subsets 2 ops).filter (· ≠ [])
      let wfG := Typing.fullCheckS g.liveSet == []
      for d in deltas do
        rep := { rep with candidates := rep.candidates + 1 }
        let t := txTime g (g.lastTx + 1)
        let c := mkCand blake3 g d t
        if !(Rules.all c).isEmpty then continue
        rep := { rep with kernelClean := rep.kernelClean + 1, typedWF := rep.typedWF + (if wfG then 1 else 0) }
        let (complete, fastOk, side, why) := checkCand dis c wfG
        if !complete then rep := { rep with incomplete := rep.incomplete + 1 }
        let fail := if dis == "" then !(complete && fastOk && side) else wfG && !fastOk
        if fail then
          return { rep with failure := some ⟨src.name, stateDelta vocab g, d, why⟩ }
        match commit blake3 g d (g.lastTx + 1) with
        | .ok (g', _) =>
          let key := clientIds g'
          if key.length ≤ src.bound && !seen.contains key then
            seen := key :: seen
            next := g' :: next
            rep := { rep with states := rep.states + 1 }
        | .error _ => pure ()
    frontier := next.reverse
  return rep

/-! ## Named witnesses (design D10)

The first counterexample of `--disable-affected N`, found by `runSource` in the
order of `sources`, as `(source, graph before, delta)`. `check-small` checks
that it finds exactly these, and `gen` writes them as coverage vectors. -/

/-- A compact form of a delta: `+id` asserts the vocabulary entry `id`, `-id` retracts `id`. -/
def compact (d : Delta) : List String :=
  d.map fun | .assert n => s!"+{n.id.raw}" | .retract i => s!"-{i.raw}"

def vocabOf (source : String) : List Op :=
  match sources.find? (·.name == source) with
  | some s => s.core ++ s.vocab
  | none => []

/-- The delta that `compact` prints as `ops`, over the vocabulary of `source`. -/
def ofCompact (source : String) (ops : List Int) : Delta :=
  ops.filterMap fun i =>
    if i < 0 then some (.retract ⟨i.natAbs⟩)
    else (vocabOf source).find? fun o => (opId o).raw == i.natAbs

structure Witness where
  clause : String
  name : String
  source : String
  state : List Int
  delta : List Int

def Witness.stateD (w : Witness) : Delta := ofCompact w.source w.state
def Witness.deltaD (w : Witness) : Delta := ofCompact w.source w.delta

def witnesses : List Witness := [
  ⟨"1", "affected-clause-1", "exhaustive", [81001, 81002, 81003, 81004], [81006, 81007]⟩,
  ⟨"2", "affected-clause-2", "exhaustive", [81001, 81002, 81003, 81004, 81005, 81007], [81008, 81009]⟩,
  ⟨"3", "affected-clause-3", "exhaustive", [81002, 81012], [81003, 81004]⟩,
  ⟨"4", "affected-clause-4", "exhaustive", [81001, 81002, 81003, 81004], [81007, 81012]⟩,
  ⟨"5", "affected-clause-5", "ref-chains",
    [83001, 83002, 83003, 83004, 83020, 83005, 83006, 83007, 83008, 83009, 83010], [83011, 83012]⟩,
  ⟨"5d", "affected-clause-5-refines-down", "ref-chains",
    [83001, 83002, 83003, 83004, 83020, 83005, 83006, 83007, 83008, 83009, 83010], [83011, 83012]⟩]

/-- Replay a witness as its vector does (the graph in one FastChecker commit at
100, the delta at 200 after it) with the FastChecker and with the mutated one:
the violations of the second commit, or `none` when it is accepted. -/
def witnessOutcomes (w : Witness) : Option (List Fx.V) × Option (List Fx.V) :=
  match commitChecked (fastCheckAfter none) blake3 prelude w.stateD 100 with
  | .error _ => (some [], some [])
  | .ok (g, _) =>
    let out (chk : Cand → List Violation) : Option (List Fx.V) :=
      match commitChecked chk blake3 g w.deltaD 200 with
      | .ok _ => none
      | .error vs => some (vs.map Fx.toV)
    (out (fastCheckAfter (some "fast")), out (fastCheckD w.clause))

end Metastrudel.CheckSmallTyping
