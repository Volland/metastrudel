import Metastrudel.Json
import Metastrudel.CheckSmallTyping

/-!
# Typing vectors (format 2, design D10 of `add-typing`)

The fixture builder for the shared scenario fixture of `specs/typing`
(Purpose, "Scenario fixture"): every vector commits `Fx.fixture` with the
FastChecker, then its GIVEN deltas, then its WHEN delta, at transaction times
100, 200, … (as `Fx.graphOf` does), asking for the affected set of the WHEN
commit. `metastrudel-ref gen` writes each to
`testvectors/v2/typing/<requirement>/<scenario>.json`, with the reply of
`runRequest` as its expected outcome, so each asserts the exact violation set.
The deltas are those of the scenario `#guard`s in `Sig.lean`, `Typing.lean`
and `FastCheck.lean`. Scenarios that no commit sequence expresses (a
hand-built view, a proof, the Rust cache, store identity, the harness) have
no vector.
-/
namespace Metastrudel.Typing.Fx
open Sc Js

/-- A named format 2 vector. -/
structure TVec where
  requirement : String
  scenario : String
  request : Request
  /-- Every commit before the last must be accepted (a fixture-and-GIVEN vector). -/
  givenOk : Bool := false

/-- Replay `(delta, checker)` steps from the prelude at 100, 200, …; `qs` are the
format 2 entries of the last commit. -/
def stepQ (n : Nat) (qs : CommitQ) (p : (Delta × String) × Nat) : CommitQ :=
  let ck : Option String := if p.1.2 == "fast" then none else some p.1.2
  if p.2 + 1 == n then { qs with checker := ck } else { checker := ck }

def steps (req scen : String) (st : List (Delta × String)) (qs : CommitQ := {})
    (scans : List ScanSpec := []) (lookups : List LookupSpec := []) : TVec :=
  let commits := st.zipIdx.map fun p => (p.1.1, (100 * (p.2 + 1) : Int))
  let queries := st.zipIdx.map (stepQ st.length qs)
  let r : Request := { format := 2, checker := "fast", commits := commits, queries := queries }
  { requirement := req, scenario := scen, request := { r with scans := scans, lookups := lookups } }

/-- The fixture, the GIVEN deltas and the WHEN delta, all with the FastChecker,
asking for the WHEN commit's affected set. -/
def tvec (req scen : String) (gv : List Delta) (w : Delta) (qs : CommitQ := { affected := true })
    (scans : List ScanSpec := []) (lookups : List LookupSpec := []) : TVec :=
  { steps req scen ((fixture :: gv ++ [w]).map (·, "fast")) qs scans lookups with givenOk := true }

def tq (n : String) (m : Nat) (t : Term) (ty : Nat) : TypedQ := { name := n, context := ⟨m⟩, term := t, type := ⟨ty⟩ }
def mq (n p i : String) : MatchQ := ⟨n, p, i⟩
/-- A WHEN commit that only asks pattern queries. -/
def pv (req scen : String) (ms : List MatchQ) : TVec := tvec req scen [] [] { matchQs := ms }

def typingVectors : List TVec := [
  tvec "Closed contexts are the only typed contexts" "Open context accepts anything" [[card11]]
    [atom 72100 team7 owns, link 72101 team7 owner 72100 (ref alice), link 72102 team7 owner 72100 (ref bob)],
  tvec "Closed contexts are the only typed contexts" "Same data in a closed context is judged" [[card11, conf42]]
    [atom 72100 team42 owns, link 72101 team42 owner 72100 (ref alice), link 72102 team42 owner 72100 (ref bob)],
  tvec "Closed contexts are the only typed contexts" "Future-valid links count" [[link 72003 team 14 name (ref person), link 72004 team 16 name (str "1..1"), conf42]]
    [atom 72110 team42 person, link 72111 team42 name 72110 (str "Carol"), link 72112 team42 name 72110 (str "C.") (some (.from_ 1000000))],
  tvec "Foreign parameters" "Parameter of another signature" [[atom 72120 fleet 5]]
    [link 72121 team 15 owner (ref 72120)],
  tvec "Signature extension" "Extended rules apply" [[link 72130 org 15 owner (ref person), link 72131 lib 19 team (ref org), conf42]]
    [link 72132 team42 owner owns7 (ref r2d2)],
  tvec "Rule applicability" "Two domains of one signature intersect" [twoDomains ++ [conf42]]
    [link 72206 team42 owner owns7 (ref alice)],
  tvec "Rule applicability" "Rules apply to sub-link-types" [[card11, conf42]]
    [link 72210 team42 owner owns7 (ref alice), link 72211 team42 coOwner owns7 (ref alice)],
  tvec "Adding rules only adds violations" "Extending adds the extended rules' violations" [[link 72220 org 16 owner (str "1..1"), conf42, link 72221 team42 owner owns7 (ref alice), link 72222 team42 owner owns7 (ref bob)]]
    [link 72223 lib 19 team (ref org)],
  tvec "Adding rules only adds violations" "A domain rule narrows the card check" [twoDomains ++ [card11, conf42]]
    [atom 72230 team42 owns],
  tvec "Parameters and bindings" "Bound parameter resolves a rule" [[atom agent team 5, link 72301 team 15 owner (ref agent), conf42, bind42 72302 person]]
    [link 72303 team42 owner owns7 (ref alice)],
  tvec "Parameters and bindings" "Closing without binding is rejected" [[atom agent team 5, link 72301 team 15 owner (ref agent), link 72303 team42 owner owns7 (ref r2d2)]]
    [conf42],
  tvec "Parameters and bindings" "Two bindings of one parameter are rejected" [[atom agent team 5]]
    [conf42, bind42 72302 person, bind42 72304 robot],
  tvec "Parameters and bindings" "Binding to a parameter is rejected" [[atom agent team 5, atom 72305 team 5]]
    [conf42, bind42 72302 72305, link 72306 team42 72305 72000 (ref person)],
  tvec "Parameters and bindings" "Binding added after closing is rejected" [[conf42, atom 72310 fleet 5]]
    [link 72311 team42 72310 72000 (ref person)],
  tvec "Parameters and bindings" "Parameters are inherited through extension" [[atom agent org 5, link 72301 org 15 owner (ref agent), link 72320 lib 19 team (ref org)]]
    [conf42, bind42 72302 person, link 72303 team42 owner owns7 (ref alice)],
  tvec "Parameters and bindings" "Disagreeing bindings across conformances are rejected" [[link 72320 lib 19 team (ref org), atom agent org 5]]
    [link 72330 team42 18 team42 (ref org), link 72331 team42 agent 72330 (ref person), conf42, bind42 72332 robot],
  tvec "Rule conflicts" "Extending with an incompatible cardinality" [[link 72400 org 16 owner (str "2..3"), link 72401 team 16 owner (str "1..1")]]
    [link 72402 lib 19 team (ref org)],
  tvec "Rule conflicts" "Conforming to incompatible signatures" [twoRanges]
    [link 72412 team42 18 team42 (ref fleet)],
  tvec "Rule conflicts" "A common subtype resolves the conflict" [twoRanges ++ cyborg]
    [link 72412 team42 18 team42 (ref fleet)],
  tvec "Rule conflicts" "Retracting the common subtype raises the conflict" [twoRanges ++ cyborg, [link 72412 team42 18 team42 (ref fleet)]]
    [retract 72415],
  tvec "Rule conflicts" "Cardinalities on different link types do not conflict" [[link 72420 team 16 owner (str "2..2"), link 72421 team 16 coOwner (str "0..1"), conf42]]
    [link 72422 team42 owner owns7 (ref alice), link 72423 team42 owner owns7 (ref bob)],
  tvec "Allowed member types" "Member of an unknown type" [[conf42]]
    [atom 72500 team42 robot],
  tvec "Allowed member types" "Subtype of a member type is allowed" [[conf42]]
    [atom 72501 team42 employee],
  tvec "Allowed member types" "Element linked in from outside is judged" [[conf42]]
    [link 72502 team42 11 team42 (ref r2d2)],
  tvec "Allowed member types" "Every conformance must allow the member" [[conf42, link 72503 team42 18 team42 (ref audit)]]
    [atom 72504 team42 person],
  tvec "Domain rule" "Wrong subject type" [[domOwns, conf42]]
    [link 72601 team42 owner alice (ref bob)],
  tvec "Domain rule" "Subject outside the context" [[domOwns, conf42]]
    [link 72601 team42 owner owns7 (ref alice)],
  tvec "Range rule" "Value of the wrong primitive" [[link 72610 team 15 name (ref 24), conf42]]
    [link 72611 team42 name alice (int 5)],
  tvec "Range rule" "Refined range checks the value" [[atom 72620 lib 2, link 72621 lib 13 72620 (ref 24), link 72622 lib 33 72620 (str "[a-z]+@[a-z]+\\.[a-z]+"), link 72623 team 15 email (ref 72620), conf42]]
    [link 72624 team42 email alice (str "a@b.cc"), link 72625 team42 email bob (str "not an email")],
  tvec "Cardinality rule" "Missing required link" [[domOwns, card11, conf42]]
    [atom 72700 team42 owns],
  tvec "Cardinality rule" "Only member links are counted" [[card11, conf42, link 72701 team42 owner owns7 (ref alice)]]
    [link 72702 hr owner owns7 (ref bob)],
  tvec "Cardinality rule" "Linking the second owner in breaks the count" [[card11, conf42, link 72701 team42 owner owns7 (ref alice)], [link 72702 hr owner owns7 (ref bob)]]
    [link 72703 team42 11 team42 (ref 72702)],
  tvec "Cardinality rule" "Retracting a member breaks a lower bound" [[domOwns, card11, conf42, atom 72704 team42 owns, link 72705 team42 owner 72704 (ref alice)]]
    [retract alice],
  tvec "Member cardinality" "Too few members" [[link 72800 team 16 teamPerson (str "1..*")]]
    [conf42],
  tvec "Member cardinality" "Removing the last member" [[link 72800 team 16 teamPerson (str "1..*")], [conf42, link 72801 team42 11 team42 (ref bob)]]
    [retract 72801],
  tvec "Refinement well-formedness" "Bound of the wrong primitive" [ageRefInt]
    [link 72902 lib 29 ageT (.val (Value.mkDec 5 1))],
  tvec "Refinement well-formedness" "Predicate without a base" [[atom 72910 lib 2]]
    [link 72911 lib 33 72910 (str "[A-Z]+")],
  tvec "Refinement well-formedness" "Refinement of an atom type" [[atom adult lib 2, link 72921 lib 13 adult (ref person)]]
    [link 72922 lib 29 adult (int 18)],
  tvec "Refinement well-formedness" "Refinement cycle" [[atom 72930 lib 2, atom 72931 lib 2, link 72932 lib 13 72931 (ref 24), link 72933 lib 13 72930 (ref 72931)]]
    [link 72934 lib 13 72931 (ref 72930)],
  tvec "Subtyping into a value type" "Subtyping into a refined type is rejected" [ageRefInt ++ [link 72940 lib 29 ageT (int 18), atom 72941 lib 2, link 72942 lib 13 72941 (ref 22), link 72943 lib 30 72941 (int 19)]]
    [link 72944 lib 12 72941 (ref ageT)],
  tvec "Subtyping into a value type" "Subtyping a refinement of the type is allowed" [adultRefAge]
    [link 72952 lib 12 adult (ref ageT)],
  tvec "Subtyping into a value type" "Subtyping into a primitive is rejected" []
    [link 72946 lib 12 person (ref 24)],
  tvec "Refined types classify values" "Atom of a refined type is rejected" [ageRefInt]
    [atom 72960 hr ageT],
  tvec "Refined types classify values" "Refining a type that has instances is rejected" [[atom 72910 lib 2, atom 72961 hr 72910]]
    [link 72962 lib 13 72910 (ref 24)],
  tvec "Refined values meet their predicates" "Refined range admits values only" [ageRefInt ++ [link 72940 lib 29 ageT (int 0), link 72963 team 15 age (ref ageT), conf42]]
    [link 72964 team42 age alice (int 30), link 72965 team42 age bob (ref alice)],
  tvec "Closing and opening a context" "Closing a context with bad data is rejected" [[card11, atom 73000 team7 owns, link 73001 team7 owner 73000 (ref alice), link 73002 team7 owner 73000 (ref bob)]]
    [conf7],
  tvec "Closing and opening a context" "Opening a context" [[atom agent team 5], [conf42, bind42 72302 person]]
    [retract 72000],
  tvec "Rebinding a parameter" "Rebinding to an incompatible type" [[atom agent team 5, link 72301 team 15 owner (ref agent)], [conf42, bind42 72302 person], [link 72303 team42 owner owns7 (ref alice)]]
    [retract 72302, bind42 72304 robot],
  tvec "Rebinding a parameter" "Unbinding is rejected" [[atom agent team 5], [conf42, bind42 72302 person]]
    [retract 72302],
  tvec "Rebinding a parameter" "Unbinding with the conformance is accepted" [[atom agent team 5], [conf42, bind42 72302 person]]
    [retract 72302, retract 72000],
  tvec "Typing violations" "One violation per rule link" [[link 73100 org 15 owner (ref person), atom agent team 5, link 73101 team 15 owner (ref agent), link 73102 lib 19 team (ref org)], [conf42, bind42 72302 person]]
    [link 73103 team42 owner owns7 (ref r2d2)],
  tvec "Affected contexts" "Data write in another context" [[conf42, conf7]]
    [atom 73310 team7 person],
  tvec "Affected contexts" "Rule change reaches every conforming context" squadGiven
    [link 73323 team 16 owner (str "1..1")],
  tvec "Affected contexts" "Membership link marks its subject" []
    [link 73330 hr 11 team42 (ref r2d2)],
  tvec "Affected contexts" "Subtype change reaches contexts that name the supertype" [[link 73340 team 15 owner (ref person), conf42, atom 73341 lib 2]]
    [link 73342 lib 12 73341 (ref person)],
  tvec "Affected contexts" "Refinement change reaches refined subtypes" adultGiven
    [link 73352 lib 30 ageT (int 10)],
  tvec "FastChecker verdict" "Rejection names only affected contexts" [[card11, conf42, conf7]]
    [link 73300 team7 owner owns7 (ref alice), link 73301 team7 owner owns7 (ref bob)],
  tvec "Closed contexts are the only typed contexts" "A Signature is judged while open" [[atom 72120 fleet 5]]
    [link 72121 team 15 owner (ref 72120)],
  -- Signature view and extension: the decoded rules, observed through a judgment
  tvec "Signature view" "Rules are found by home" [[atom 71101 lib 4, link 71100 team 16 owner (str "1..1"),
      link 71102 71101 16 owner (str "0..3"), conf42]]
    [link 73400 team42 owner owns7 (ref alice), link 73401 team42 owner owns7 (ref bob)],
  tvec "Signature view" "Member cardinality is decoded from the membership link"
    [[link 71110 team 16 teamPerson (str "1..*")]] [conf42],
  tvec "Signature view" "A key mark card is not a rule" [[atom 71120 lib 2, atom 71121 lib 7,
      link 71122 lib 17 71120 (ref 71121), link 71123 team 16 71122 (str "1..2")]] [conf42],
  tvec "Signature extension" "Cyclic extension is one closure" [[atom 71140 lib 4, atom 71141 lib 4,
      link 71142 lib 19 71140 (ref 71141), link 71143 lib 19 71141 (ref 71140), link 71144 71140 14 owner (ref person),
      link 71145 71141 16 name (str "0..1"), atom 71146 lib 10, link 71147 71146 18 71146 (ref 71140)]]
    [link 73402 71146 11 71146 (ref alice), link 73403 71146 name alice (str "A"), link 73404 71146 name alice (str "B"),
     link 73405 71146 owner alice (ref bob)],
  -- Derived typing, through `typed` queries
  tvec "Derived typing" "Subtype has the supertype" [] []
    { typed := [hr, team7, team42].map fun m => tq s!"bob-person-{m}" m (ref bob) person },
  tvec "Derived typing" "Parameter typing goes through the binding" []
    [atom agent team 5, conf42, bind42 72302 person, conf7, link 72303 team7 agent 72001 (ref robot)]
    { affected := true, typed := [tq "alice-agent-team42" team42 (ref alice) agent,
                                   tq "alice-agent-team7" team7 (ref alice) agent] },
  tvec "Derived typing" "Value has its primitive only" [] []
    { typed := [tq "int-1-Int" team42 (int 1) 22, tq "int-1-Dec" team42 (int 1) 23] },
  -- Refinements
  tvec "Refinement predicates" "Refinement is data" [[atom ageT lib 2]]
    [link 72901 lib 13 ageT (ref 22), link 72940 lib 29 ageT (int 0), link 72970 lib 30 ageT (int 150)]
    { affected := true } [⟨"age-links", ⟨none, none⟩, { subject := some ⟨ageT⟩ }⟩],
  tvec "Value refinement semantics" "Range bounds are inclusive" []
    (ageRefInt ++ [link 72940 lib 29 ageT (int 0), link 72970 lib 30 ageT (int 150)])
    { affected := true, typed := [0, 150, 151].map fun i => tq s!"age-{i}" hr (int i) ageT },
  tvec "Value refinement semantics" "Enumeration" []
    [atom 72980 lib 2, link 72981 lib 13 72980 (ref 24), link 72982 lib 31 72980 (str "red"),
     link 72983 lib 31 72980 (str "green")]
    { affected := true, typed := ["red", "blue"].map fun c => tq s!"colour-{c}" hr (str c) 72980 },
  tvec "Value refinement semantics" "Length counts scalar values" []
    [atom 72910 lib 2, link 72990 lib 13 72910 (ref 24), link 72991 lib 32 72910 (str "2..2")]
    { affected := true, typed := ["ab", "é1", "abc"].map fun c => tq s!"code-{c}" hr (str c) 72910 },
  tvec "Value refinement semantics" "Refinement of a refinement" [] adultRefAge
    { affected := true, typed := [tq "adult-20" hr (int 20) adult, tq "adult-minus-1" hr (int (-1)) adult] },
  -- Patterns, through `matches` queries
  pv "Pattern syntax" "Supported constructs parse" [mq "constructs" "[A-Z][a-z0-9_]{2,8}(\\.[a-z]+)*|-?\\d+" "Abc.de"],
  tvec "Pattern syntax" "Anchors are rejected" [[atom 73410 lib 2]] [link 73411 lib 33 73410 (str "^[a-z]+$")]
    { affected := true, matchQs := [mq "anchors" "^[a-z]+$" "abc"] },
  pv "Pattern syntax" "Escaped anchors are literals" [mq "escaped" "\\^a\\$" "^a$"],
  pv "Pattern syntax" "Oversized repetition is rejected" [mq "abc-100" "(abc){100}" ""],
  pv "Pattern syntax" "Repetition counts expanded positions"
    [mq "a200-plus" "(a{200})+" "a", mq "a100-plus" "(a{100})+" (String.ofList (List.replicate 100 'a'))],
  pv "Pattern matching" "Whole-value match" [mq "b" "b" "abc", mq "dot-b-dot" ".b." "abc"],
  pv "Pattern matching" "Unicode scalar values" [mq "dot" "." "é", mq "dot-dot" ".." "é"],
  pv "Pattern matching" "Dot matches line feed" [mq "line-feed" "a.b" "a\nb", mq "carriage-return" "." "\r"],
  pv "Pattern matching" "Empty alternative" [mq "a-or-empty" "a|" "", mq "a" "a" ""],
  pv "Pattern matching" "Pathological pattern stays linear"
    [mq "pathological" "(a|a)*(a|a)*c" (String.ofList (List.replicate 100000 'a' ++ ['b']))],
  tvec "External refinements without an ElpiChecker" "No stored form in M1" [] [] {}
    [] [⟨"id-34", ⟨none, none⟩, ⟨34⟩⟩],
  -- FastChecker verdict, runs over mixed checkers, the fresh store
  steps "FastChecker verdict" "Acceptance keeps every closed context conforming"
    [(fixture, "fast"), ([card11, conf42], "fast"),
     ([atom 73390 team42 owns, link 73391 team42 owner 73390 (ref alice)], "fast"),
     ([link 73392 team42 owner 73390 (ref bob)], "fast"), ([conf7], "fast")] { affected := true },
  steps "Full check after another checker's commit" "Violations left by a no-op commit are found" noopRun
    { affected := true },
  steps "Full check after another checker's commit" "Back to incremental checking"
    (noopRun ++ [([retract 73361], "fast"), ([atom 73363 team7 person], "fast")]) { affected := true },
  steps "Reachable graphs are typed-well-formed" "Fresh store is typed-well-formed" [([], "fast")]
    { affected := true },
  tvec "Typing violations" "Kernel and typing violations are not mixed" [[card11, conf42]]
    [retract robot, link 73370 team42 owner owns7 (ref alice), link 73371 team42 owner owns7 (ref bob)],
  tvec "FastChecker in Rust" "Plugged into commit" [[card11, conf42]]
    [link 73420 team42 owner owns7 (ref alice), link 73421 team42 owner owns7 (ref bob)],
  tvec "Rule table cache" "Rule change invalidates the cached table" [[conf42], [link 73430 team 16 owner (str "0..1")]]
    [link 73431 team42 owner owns7 (ref alice), link 73432 team42 owner owns7 (ref bob)]
]

/-- Coverage vectors for mutants of the Rust FastChecker that no scenario
vector kills (add-typing task 10.5). Each is a run on the fixture whose last
commit a mutant answers differently:
- the type order a rejected check cached on its post-delta set must not be
  read by a later check that touches `sub_of` (`order: !ord` in
  `FastChecker::check_cached`);
- a commit that touches only a `refines` Link changes the type order
  (`order_touched`);
- a member cardinality on a Membership to a Parameter counts the Members of
  the type the conformance binds, not of every bound type (`resolve_card`),
  and is not a foreign Parameter of its own Signature (`foreignParameter`);
- `card` Links homed in a data Context are not rules, so they never
  conflict (`isSignatureB`);
- a type that refines two Primitives has no base, so an atom of it is not a
  `refined-instance` (`baseOf`);
- a member cardinality belongs to the Signature that homes it and is the
  subject of its Membership Link (`memberCardOf`);
- `length` counts the bytes of a Bytes value (`lenOf`);
- two member cardinalities of one type whose intervals do not meet are a
  `rule-conflict` at the Signature and at every Context closed by it, and a
  `card` on a Membership Link is not a `card` rule (`cardTypes`,
  `memberCardsOn`, the Parameter skip of `ruleConflict.violationsT`,
  `isLinkType` in `ruleOf`);
- a `card` rule counts, for each subject, only that subject's Links
  (`linkCount`). -/
def mutantCoverage : List TVec := [
  { (tvec "Rule table cache" "order-cache-after-a-rejected-check"
      [[conf42, atom 74030 lib 2, link 74031 lib 12 74030 (ref robot)],
       [link 74033 lib 12 robot (ref person), atom 74034 team42 74030, card11,
        link 74035 team42 owner owns7 (ref alice), link 74036 team42 owner owns7 (ref bob)]]
      [link 74037 lib 12 employee (ref robot), atom 74038 team42 74030]) with givenOk := false },
  tvec "Rule table cache" "order-cache-after-a-refines-only-commit"
    [[conf42, atom 74060 lib 2, link 74061 lib 13 74060 (ref 22),
      link 74062 team 15 age (ref 74060), link 74063 team 15 age (ref 22)],
     [atom 74064 team42 person]]
    [retract 74061],
  tvec "Member cardinality" "member-card-on-a-parameter-with-disagreeing-bindings"
      [[link 72320 lib 19 team (ref org), atom agent org 5, link 74080 lib 11 org (ref agent),
        link 74081 org 16 74080 (str "1..1")]]
      [link 72330 team42 18 team42 (ref org), link 72331 team42 agent 72330 (ref person), conf42,
       bind42 72332 robot, atom 74082 team42 person, atom 74083 team42 robot],
  tvec "Closed contexts are the only typed contexts" "cards-homed-in-a-data-context-are-not-rules" []
    [link 74090 team7 16 owner (str "0..1"), link 74091 team7 16 owner (str "2..3")],
  tvec "Refinement well-formedness" "two-bases-give-no-base" []
    [atom 74110 lib 2, link 74111 lib 13 74110 (ref 22), link 74112 lib 13 74110 (ref 24), atom 74113 hr 74110],
  tvec "Signature view" "member-cards-are-found-by-home-and-subject" []
    [link 74100 lib 11 org (ref person), link 74101 team 16 74100 (str "2..*"),
     link 74102 org 16 teamPerson (str "2..*"), conf42],
  tvec "Value refinement semantics" "length-counts-bytes" [[conf42, atom 74120 lib 2, link 74121 lib 13 74120 (ref 25),
      link 74122 lib 32 74120 (str "2..2"), link 74123 team 15 age (ref 74120)]]
    [link 74124 team42 age alice (.val (.bytes [1, 2]))],
  tvec "Rule conflicts" "member-cards-of-one-type-that-do-not-meet"
    [[link 74131 team 16 teamPerson (str "2..*")]]
    [link 74132 team 16 teamPerson (str "0..1"), conf42],
  tvec "Cardinality rule" "card-counts-per-subject" [[card11, conf42]]
    [link 74140 team42 owner owns7 (ref alice), link 74141 team42 owner alice (ref bob)]
]

/-- Coverage vectors under `testvectors/v2/typing/coverage/`: the witnesses of
`check-small --typing --disable-affected N` (design D10), and `mutantCoverage`. -/
def typingCoverage : List TVec :=
  CheckSmallTyping.witnesses.map (fun w =>
    { steps "Affected contexts" w.name [(w.stateD, "fast"), (w.deltaD, "fast")] { affected := true }
      with givenOk := true }) ++ mutantCoverage

end Metastrudel.Typing.Fx
