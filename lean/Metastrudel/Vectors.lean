import Metastrudel.Json
import Metastrudel.ScenarioTests

/-!
# Named test vectors

One vector per scenario of `specs/kernel` and `specs/store` whose outcome is
observable through commits, scans, lookups or decoding. `metastrudel-ref gen`
writes each to `testvectors/v1/<capability>/<requirement>/<scenario>.json`
with the reply of `runRequest` as its expected outcome. Scenarios about
concurrency, id generation and the harness itself are Rust tests instead.
-/
namespace Metastrudel.Vectors
open Metastrudel.Sc Metastrudel.Js

structure Named where
  capability : String
  requirement : String
  scenario : String
  request : Request

def lastAll : ScanSpec := ⟨"all", ⟨none, none⟩, {}⟩
def scanAt (name : String) (tx : Option Int) (valid : Option Int) (p : ScanPattern) : ScanSpec := ⟨name, ⟨tx, valid⟩, p⟩
def lookAt (name : String) (tx : Option Int) (valid : Option Int) (x : Nat) : LookupSpec := ⟨name, ⟨tx, valid⟩, ⟨x⟩⟩

def mk (cap req scen : String) (commits : List (Delta × Timestamp)) (scans : List ScanSpec := [lastAll])
    (lookups : List LookupSpec := []) (decodes : List (String × Bytes) := []) : Named :=
  ⟨cap, req, scen, { commits, scans, lookups, decodes }⟩

def k := "kernel"
def s := "store"

/-- A Call in shop with one arg Link per `(object, position)`, each carrying a key `pos` Link. -/
def callWithPos (args : List (Nat × Int)) : Delta :=
  let argE (o : Nat) (p : Int) : KeyEntry := ⟨⟨arg⟩, .ref ⟨o⟩, [⟨⟨pos⟩, .val (.int p), []⟩]⟩
  let cid := contentId blake3 ⟨shop⟩ ⟨call⟩ (args.map fun (o, p) => argE o p)
  .assert ⟨cid, ⟨shop⟩, ⟨call⟩, none, none⟩ :: args.flatMap fun (o, p) =>
    let aid := keyLinkId blake3 cid (argE o p)
    [.assert ⟨aid, ⟨shop⟩, ⟨arg⟩, some (cid, .ref ⟨o⟩), none⟩,
     .assert ⟨keyLinkId blake3 aid ⟨⟨pos⟩, .val (.int p), []⟩, ⟨shop⟩, ⟨pos⟩, some (aid, .val (.int p)), none⟩]

def subjectNoObject : Bytes := (encodeBytes exAtom).set 1 1 ++ encId ⟨70000⟩

def all : List Named := [
  -- Element shapes
  mk k "Element shapes" "Bytes with a subject and no object are rejected" [] [] [] [("subject-no-object", subjectNoObject)],
  mk k "Element shapes" "Atom round-trips with its fields" [(baseDelta, 100)] [lastAll] [lookAt "alice" none none alice]
    [("atom", encodeBytes exAtom)],
  -- Primitive values
  mk k "Primitive values" "No cross-primitive equality" [(baseDelta ++ [atom bob 1 person,
      link 72000 1 name bob (.val (.int 1)), link 72001 1 name alice (.val (.mkDec 10 1))], 100)]
    [scanAt "int-1" none none { object := some (.val (.int 1)) }, scanAt "dec-1" none none { object := some (.val (.mkDec 10 1)) }],
  mk k "Primitive values" "Ordering by primitive first" [(baseDelta ++ [atom bob 1 person,
      link 72002 1 name bob (.val (.iri "x".toUTF8.toList)), link 72003 1 name bob (.val (.bool true)),
      link 72004 1 name bob (.val (.int (-3))), link 72005 1 name bob (.val (.bytes [1, 2])),
      link 72006 1 name bob (.val (.time 5)), link 72007 1 name bob (.val (.duration 7))], 100)]
    [scanAt "bob-links" none none { subject := some ⟨bob⟩ }],
  mk k "Primitive values" "Dec has one form" [(baseDelta, 100), ([link 72008 1 name alice (.val (.mkDec 150 2))], 200)]
    [scanAt "dec" none none { object := some (.val (.mkDec 15 1)) }],
  mk k "Primitive values" "Out-of-bounds value is rejected" [(baseDelta, 100),
    ([link 72009 1 name alice (.val (.str (List.replicate 1048577 65)))], 200),
    ([link 72010 1 name alice (.val (.dec 1 29))], 300)],
  -- Canonical byte encoding
  mk k "Canonical byte encoding" "Round trip" [(baseDelta, 100)] [lastAll] [] [("atom", encodeBytes exAtom), ("link", encodeBytes exLink)],
  mk k "Canonical byte encoding" "Non-canonical bytes rejected" [] [] []
    [("trailing", encodeBytes exAtom ++ [0]),
     ("dec-trailing-zero", encodeBytes { exLink with link := some (⟨70000⟩, .val (.dec 150 2)) }),
     ("invalid-utf8", encodeBytes { exLink with link := some (⟨70000⟩, .val (.str [0xff])) })],
  -- Identity encoding
  mk k "Identity encoding is versioned apart from storage" "Golden ids are stable" [(moneySchema, 100), (money5, 200)],
  -- Versions and liveness
  mk k "Versions and liveness" "Future-valid element is live"
    [(baseDelta, 100), ([atom bob 1 person (some ⟨nextYear, none⟩)], 200), ([retract person], 300)],
  mk k "Versions and liveness" "Retracted element is not live" [(baseDelta, 100), ([retract alice], 200)]
    [lastAll, scanAt "history" (some 150) none {}],
  -- Id uniqueness
  mk k "Id uniqueness" "Reusing a live fresh id is rejected" [(baseDelta, 100), ([atom alice 1 person], 200)],
  mk k "Id uniqueness" "Same content asserted later is a no-op" [(moneySchema, 100), (money5, 200), (money5, 300)],
  mk k "Id uniqueness" "Two different elements with one id in one delta" [(baseDelta, 100), ([atom bob 1 person, atom bob 1 2], 200)],
  -- Re-assertion
  mk k "Re-assertion creates a version" "Retracted content can be asserted again"
    [(moneySchema, 100), (money5, 200), ([.retract (moneyId shop 5)], 300), (money5, 400)]
    [lastAll, scanAt "past" (some 250) none {}],
  mk k "Re-assertion creates a version" "Valid-time correction keeps identity"
    [(baseDelta, 100), ([retract alice, atom alice 1 person (some ⟨50, none⟩)], 200)]
    [lastAll] [lookAt "before" (some 150) none alice, lookAt "after" none none alice],
  mk k "Re-assertion creates a version" "A version may not change fields"
    [(baseDelta ++ [atom robot 1 2], 100), ([retract alice, retract 70010], 200), ([atom alice 1 robot], 300)],
  -- Id kinds
  mk k "Id kinds" "Squatting a content id is rejected"
    [(baseDelta ++ moneySchema, 100), ([.assert ⟨moneyId shop 5, ⟨1⟩, ⟨person⟩, none, none⟩], 200)],
  mk k "Id kinds" "Content id with the top bit clear is rejected" [(moneySchema, 100), ([atom 70300 shop money], 200)],
  -- Key marks
  mk k "Key marks" "Marking a type with instances is rejected"
    [(moneySchema ++ [atom 70305 1 7], 100), (money5, 200), ([link 70301 1 17 money (ref 70305)], 300), ([retract 70101], 400)],
  mk k "Key marks" "Marks stay fixed after instances are retracted"
    [(moneySchema, 100), (money5, 200), ([.retract (moneyId shop 5)], 300), ([retract 70101], 400)],
  mk k "Key marks" "Marking a link type in use elsewhere is rejected"
    [(moneySchema ++ baseDelta ++ [atom 70306 1 7], 100), ([link 70307 1 70306 alice (.val (.int 1))], 200),
     ([link 70308 1 17 money (ref 70306)], 300)],
  mk k "Key marks" "Subtype does not inherit marks"
    [(moneySchema ++ [atom price 1 2, link 70302 1 12 price (ref money)], 100), ([atom 70303 shop price], 200)],
  -- Content-addressed identity
  mk k "Content-addressed identity" "Equal content in one home is one element" [(moneySchema, 100), (money5, 200), (money5, 300)],
  mk k "Content-addressed identity" "A value is timeless" [(moneySchema ++ baseDelta, 100), (money5, 200),
    ([atom 70304 1 7, link 70305 1 70304 alice (.ref (moneyId shop 5)) (some ⟨y2020, none⟩)], 300)],
  mk k "Content-addressed identity" "A bounded value is rejected" [(moneySchema, 100), (money5 shop 5 (some ⟨mar2026, none⟩), 200)],
  mk k "Content-addressed identity" "Same content in another home is another element"
    [(moneySchema, 100), (money5 shop, 200), (money5 shop2, 300)],
  mk k "Content-addressed identity" "Key-link order does not matter" [(moneySchema, 100), ((money5).reverse, 200)],
  mk k "Content-addressed identity" "A key link on a key link changes the id"
    [([atom call 1 2, atom arg 1 7, atom pos 1 7, atom shop 1 10, atom 70400 1 2, atom 70401 1 70400, atom 70402 1 70400,
       link 70410 1 17 call (ref arg), link 70411 1 16 70410 (.val (.ofString "0..*")), link 70412 1 17 arg (ref pos)], 100),
     (callWithPos [(70401, 1), (70402, 2)], 200), (callWithPos [(70401, 2), (70402, 1)], 300)],
  mk k "Content-addressed identity" "Wrong id is rejected"
    [(moneySchema, 100), ([.assert ⟨⟨(moneyId shop 6).raw⟩, ⟨shop⟩, ⟨money⟩, none, none⟩] ++ (money5).tail, 200)],
  mk k "Content-addressed identity" "Key link in another home is rejected"
    [(moneySchema, 100), ([(money5).head!, .assert ⟨amountLinkId shop 5, ⟨shop2⟩, ⟨amount⟩,
      some (moneyId shop 5, .val (.dec 5 0)), none⟩, (money5)[2]!], 200)],
  -- Key-link counts
  mk k "Key-link counts" "A missing key link is rejected" [(moneySchema, 100), ((money5).take 2, 200)],
  mk k "Key-link counts" "A counted mark allows many key links" [(callSchema, 100), (callDelta, 200)],
  mk k "Key-link counts" "A marked link outside its key position is rejected"
    [(callSchema, 100), ([link 70403 1 arg 70400 (ref 1)], 200)],
  -- Key stability
  mk k "Key stability" "Retracting a key link alone is rejected"
    [(moneySchema, 100), (money5, 200), ([.retract (currencyLinkId shop 5)], 300)],
  mk k "Key stability" "Retracting the object of a key link is rejected" [(moneySchema, 100), (money5, 200), ([retract eur], 300)],
  mk k "Key stability" "Adding a key link later is rejected" [(moneySchema, 100), (money5, 200),
    ([.assert ⟨keyLinkId blake3 (moneyId shop 5) ⟨⟨amount⟩, .val (.dec 6 0), []⟩, ⟨shop⟩, ⟨amount⟩,
      some (moneyId shop 5, .val (.dec 6 0)), none⟩], 300)],
  -- Reference integrity
  mk k "Reference integrity" "Unknown subject" [(baseDelta, 100), ([link 70500 1 name 99999 (.val (.ofString "x"))], 200)],
  mk k "Reference integrity" "Subject in the same delta"
    [(baseDelta, 100), ([link 70501 1 name bob (.val (.ofString "Bob")), atom bob 1 person], 200)],
  mk k "Reference integrity" "Links that are each other's subject"
    [(baseDelta, 100), ([link 70502 1 name 70503 (ref alice), link 70503 1 name 70502 (ref alice)], 200)],
  -- Layers and the layer rule
  mk k "Layers" "Schema and Data atoms" [(baseDelta, 100)],
  mk k "Layers" "Atom of a Meta base type is Data" [([atom team42 1 10], 100)],
  mk k "Layers" "Link takes subject's layer"
    [([atom team42 1 10, atom team 1 4, link 70600 1 11 team42 (ref 1), link 70601 1 11 team (ref 1)], 100)],
  mk k "Layer rule" "Schema link type on a Schema subject is rejected"
    [(baseDelta, 100), ([link 70602 1 name person (.val (.ofString "x"))], 200)],
  mk k "Layer rule" "Data element as a type is rejected" [(baseDelta, 100), ([atom 70603 1 alice], 200)],
  mk k "Layer rule" "Link type as an atom's type is rejected" [(baseDelta, 100), ([atom 70604 1 name], 200)],
  mk k "Layer rule" "Meta classifies both lower layers"
    [([atom team42 1 10, atom team 1 4, link 70600 1 11 team42 (ref 1), link 70601 1 11 team (ref 1)], 100)],
  -- Prelude, closed Meta, Meta link shapes
  mk k "Prelude" "Fresh store has the prelude" [] [] [] [],
  mk k "Prelude" "Root is its own home" [([], 100)] [] [lookAt "root" none none 1],
  mk k "Prelude" "Refinement predicate link types are in the prelude" [([], 100)] []
    ([29, 30, 31, 32, 33, 34].map fun i => lookAt s!"id-{i}" none none i),
  mk k "Closed Meta" "Prelude cannot be retracted" [([retract 10], 100)],
  mk k "Closed Meta" "Meta cannot be extended" [([link 70700 1 12 8 (ref 9)], 100)],
  mk k "Prelude" "Fresh store has the shipped vocabularies" [([], 100)] [] [lookAt "q:Program" none none 32769],
  mk k "Closed Meta" "Reserved id" [([atom 500 1 2], 100)],
  mk k "Closed Meta" "Shipped vocabulary cannot be retracted" [([retract 32772], 100)],
  mk k "Closed Meta" "Shipped vocabulary cannot be extended" [([link 70701 1 14 32812 (ref 8)], 100)],
  mk k "Meta link shapes" "Key mark to a value" [(moneySchema, 100), ([link 70800 1 17 money (.val (.ofString "amount"))], 200)],
  mk k "Meta link shapes" "Membership from a non-context" [(baseDelta, 100), ([atom bob 1 person], 200), ([link 70801 1 11 alice (ref bob)], 300)],
  mk k "Meta link shapes" "Subtyping a classifier type" [([atom 70802 1 2], 100), ([link 70803 1 12 70802 (ref 2)], 200)],
  mk k "Meta link shapes" "Malformed cardinality" [([atom owner 1 6], 100), ([link 70804 1 16 owner (.val (.ofString "2..1"))], 200)],
  mk k "Meta link shapes" "Unparsable pattern" [([atom 70810 1 2], 100), ([link 70812 1 33 70810 (.val (.ofString "[a-"))], 200)],
  mk k "Meta link shapes" "Predicate on a link type" [(baseDelta, 100), ([link 70813 1 29 name (.val (.int 0))], 200)],
  mk k "Meta link shapes" "Element as a bound" [(baseDelta, 100), ([atom 70811 1 2], 200), ([link 70814 1 30 70811 (ref alice)], 300)],
  -- Sub-cycle, home, membership
  mk k "Subtype acyclicity" "Cycle is rejected"
    [([atom tA 1 2, atom tB 1 2, link 70900 1 12 tA (ref tB)], 100), ([link 70901 1 12 tB (ref tA)], 200)],
  mk k "Home" "Home that is not a context" [(baseDelta, 100), ([atom bob alice person], 200)],
  mk k "Home" "First user context" [([atom team42 1 10], 100)],
  mk k "Home" "Contexts that are each other's home" [([atom team42 team7 10, atom team7 team42 10], 100)],
  mk k "Home in use" "Context with elements" [(teamSetup, 100), ([retract team42], 200)],
  mk k "Home in use" "Context and its elements together" [(teamSetup, 100), ([retract team42, retract alice], 200)],
  mk k "Membership" "Home implies member" [(teamSetup, 100)] [scanAt "team42" none none { memberOf := some ⟨team42⟩ }],
  mk k "Membership" "Membership adds a second context"
    [(teamSetup ++ [atom team7 1 10], 100), ([link 71000 1 11 team7 (ref alice)], 200)]
    [scanAt "team42" none none { memberOf := some ⟨team42⟩ }, scanAt "team7" none none { memberOf := some ⟨team7⟩ }],
  mk k "Membership" "Subtype of Membership confers membership"
    [(teamSetup ++ [atom team7 1 10, atom bob 1 person, atom part_of 1 3, link 71001 1 12 part_of (ref 11)], 100),
     ([link 71002 1 part_of team7 (ref bob)], 200)]
    [scanAt "team7" none none { memberOf := some ⟨team7⟩ }],
  mk k "Global view" "Root holds only what is homed in it" [(teamSetup, 100)]
    [scanAt "root" none none { memberOf := some P.Root }, scanAt "all" none none {}],
  mk k "Membership types are frozen while in use" "Turning a used link type into a membership"
    [(baseDelta ++ [atom knows 1 3, atom bob 1 person, link 71100 1 knows alice (ref bob)], 100), ([link 71101 1 12 knows (ref 11)], 200)],
  mk k "Context types are frozen while in use" "Detaching a used context type from Context"
    [([atom person 1 2, atom org 1 2, atom team 1 2, link 71200 1 12 team (ref org),
      link 71201 1 12 org (ref 10), atom team42 1 team, atom alice team42 person], 100), ([retract org], 200)],
  -- Containment, cascade, type in use
  mk k "Lifetime containment" "Link outliving its subject is rejected"
    [(baseDelta, 100), ([link 71300 1 name alice (.val (.ofString "x")) (some ⟨50, none⟩)], 200)],
  mk k "Cascading retract" "Retracting an atom retracts its links" [(ownsSetup, 100), ([retract alice], 200)],
  mk k "Cascading retract" "Retracting an unused link type retracts its rules"
    [([atom owner 1 6, atom person 1 2, link 71402 1 14 owner (ref person), link 71403 1 15 owner (ref person),
      link 71404 1 16 owner (.val (.ofString "1..1"))], 100), ([retract owner], 200)],
  mk k "Cascading retract" "Cascade is visible to checks"
    [(baseDelta ++ [atom owns 1 9, atom owner 1 6, atom owns7 1 owns, link 71400 1 owner owns7 (ref alice)], 100),
     ([retract alice], 200)],
  mk k "Type in use" "Type with live instances" [(baseDelta, 100), ([retract person], 200)],
  mk k "Type in use" "Type and instances together" [(baseDelta, 100), ([retract person, retract alice], 200)],
  mk k "Type in use" "Instances removed by the cascade" [(baseDelta, 100), ([retract alice, retract name], 200)],
  mk k "Type in use" "Type named by a rule"
    [([atom owner 1 6, atom person 1 2, link 71405 1 15 owner (ref person)], 100), ([retract person], 200)],
  -- Immutability, past, delta semantics, unknown id
  mk k "Immutability" "Retract keeps the element readable" [(baseDelta, 100), ([retract alice], 200)] [lastAll]
    [lookAt "before" (some 150) none alice],
  mk k "Commits preserve the past" "Past as-of read is stable"
    [(baseDelta, 100), ([retract alice, atom bob 1 person], 200)] [scanAt "t150" (some 150) none {}],
  mk k "Delta semantics" "Order does not matter" [(baseDelta, 100), ([retract alice, atom bob 1 person], 200)],
  mk k "Delta semantics" "Empty delta" [(baseDelta, 100), ([], 200), ([atom bob 1 person], 150)],
  mk k "Delta semantics" "Delta of no-ops" [(moneySchema, 100), (money5, 200), (money5, 300)],
  mk k "Retract needs a live element" "Retract of an unknown id"
    [([retract 99999], 100), (baseDelta, 200), ([retract alice, retract 70010], 300), ([retract alice], 400)],
  mk k "Retract needs a live element" "Retract of an element asserted in the same delta"
    [(baseDelta, 100), ([atom bob 1 person, retract bob], 200)],
  mk k "Well-formed graphs" "Reachable graphs stay well-formed"
    [(baseDelta, 100), (moneySchema, 200), (money5, 300), (teamSetup.tail, 400), ([retract alice], 500)],
  -- Store
  mk s "Transaction time" "Clock steps back" [(baseDelta, 100), ([atom bob 1 person], 50)],
  mk s "Asserted elements carry no transaction interval" "Default valid interval" [(baseDelta, 100)],
  mk s "Read views as of a time" "As-of transaction time"
    [(baseDelta, 100), ([atom bob 1 person], 200), ([retract alice, retract 70010], 300), ([atom 71500 1 person], 400)]
    [] [lookAt "t2" (some 250) none alice, lookAt "t4" (some 400) none alice],
  mk s "Read views as of a time" "Bitemporal view"
    [(baseDelta, 100), ([link 71501 1 name alice (.val (.ofString "A")) (some ⟨mar2026, none⟩)], jan2026)]
    [] [lookAt "feb" (some jan2026) (some feb2026) 71501],
  mk s "Read views as of a time" "Transaction-time view shows every valid time"
    [(baseDelta, 100), ([link 71501 1 name alice (.val (.ofString "A")) (some ⟨nextYear, none⟩)], jan2026)]
    [] [lookAt "tx" (some jan2026) none 71501, lookAt "now" none (some jan2026) 71501],
  mk s "View as of now" "Now follows the clock between commits"
    [(baseDelta, jan2026), ([link 71502 1 name alice (.val (.ofString "A")) (some ⟨jan2026 + 86400000000, none⟩)], jan2026 + 1)]
    [] [lookAt "friday" none (some (jan2026 + 4 * 86400000000)) 71502],
  mk s "Views are bounded by the last commit" "Future view is refused" [(baseDelta, 100)] [scanAt "future" (some 101) none {}],
  mk s "Point lookup" "Unknown id" [(baseDelta, 100)] [] [lookAt "unknown" none none 99999],
  mk s "Point lookup" "Re-asserted id" [(baseDelta, 100), ([retract alice, retract 70010], 200), ([atom alice 1 person], 300)]
    [] [lookAt "t1" (some 150) none alice, lookAt "t3" (some 300) none alice],
  mk s "Pattern scans" "Outgoing links" [(ownsSetup, 100)] [scanAt "out" none none { subject := some ⟨owns7⟩ }],
  mk s "Pattern scans" "Value lookup"
    [(baseDelta, 100), ([atom bob 1 person, link 71600 1 name bob (.val (.ofString "Alice")), link 71602 1 name bob (.val (.int 1))], 200)]
    [scanAt "alice" none none { type := some (.exact ⟨name⟩), object := some (.val (.ofString "Alice")) }],
  mk s "Pattern scans" "Member-scoped scan" [(teamSetup ++ [atom bob 1 person], 100), ([link 71603 1 11 team42 (ref bob)], 200)]
    [scanAt "members" none none { shape := some .atom, memberOf := some ⟨team42⟩ }],
  mk s "Pattern scans" "Subtype closure" [([atom person 1 2, atom employee 1 2, link 71604 1 12 employee (ref person),
      atom alice 1 person, atom bob 1 employee], 100)]
    [scanAt "persons" none none { type := some (.withSubtypes ⟨person⟩) }],
  mk s "Atomic commit" "Failed commit leaves no trace" [(baseDelta, 100), ([atom bob 1 person, atom 71700 1 person,
    link 71701 1 name bob (.val (.ofString "B")) (some ⟨50, none⟩)], 200)],
  mk s "Commit result" "Cascade is reported" [(baseDelta, 100), ([retract alice], 200)],
  mk s "Invariant violations are reported precisely" "Type-in-use violation" [(baseDelta, 100), ([retract person], 200)],
  mk s "Invariant violations are reported precisely" "One violation per retracted type"
    [(baseDelta ++ [atom bob 1 person], 100), ([retract person], 200)],
  mk s "Invariant violations are reported precisely" "Two violations" [(baseDelta, 100), ([retract person, retract 99999], 200)],
  mk s "Retraction never deletes" "Retracted element in history" [(baseDelta, 100), ([retract alice], 200)] []
    [lookAt "before" (some 150) none alice]
]


/-! ## Coverage vectors (one per path a mutation test found untested) -/

def lt := 72100
def sig := 72101
def sig2 := 72102
def param := 72103
def t2 := 72104
def memLink := 72300
def conf := 72301

/-- Shared setup for the meta-shape rows. -/
def shapeSetup : Delta :=
  baseDelta ++ [atom bob 1 person, atom lt 1 3, atom sig 1 4, atom sig2 1 4, atom team42 1 10, atom param 1 5, atom t2 1 2,
    link memLink 1 11 team42 (ref alice), link conf 1 18 team42 (ref sig)]

def shapeCase (n : String) (d : Delta) : Named :=
  mk "coverage" "meta-shape" n [(shapeSetup, 100), (d, 200)]

/-- A content-addressed Money in shop with the given amounts and EUR. -/
def moneyN (amts : List Int) : Delta :=
  let es : List KeyEntry := (amts.map fun a => ⟨⟨amount⟩, .val (.dec a 0), []⟩) ++ [⟨⟨currency⟩, .ref ⟨eur⟩, []⟩]
  let i := contentId blake3 ⟨shop⟩ ⟨money⟩ es
  .assert ⟨i, ⟨shop⟩, ⟨money⟩, none, none⟩ ::
    es.map fun e => .assert ⟨keyLinkId blake3 i e, ⟨shop⟩, e.type, some (i, e.object), none⟩

def coverage : List Named := [
  shapeCase "sub-of-across-kinds" [link 72200 1 12 person (ref lt)],
  shapeCase "refines-same-kind" [link 72201 1 13 person (ref t2)],
  shapeCase "refines-across-kinds" [link 72202 1 13 person (ref name)],
  shapeCase "key-from-data" [link 72203 1 17 alice (ref name)],
  shapeCase "conforms-to-signature" [link 72204 1 18 team42 (ref sig2)],
  shapeCase "conforms-to-non-signature" [link 72205 1 18 team42 (ref person)],
  shapeCase "extends-signature" [link 72206 1 19 sig (ref sig2)],
  shapeCase "extends-from-non-signature" [link 72207 1 19 person (ref sig)],
  shapeCase "domain-ok" [link 72208 1 14 name (ref person)],
  shapeCase "domain-from-atom-type" [link 72209 1 14 person (ref person)],
  shapeCase "range-to-data" [link 72210 1 15 name (ref alice)],
  shapeCase "card-on-membership-link" [link 72211 1 16 memLink (.val (.ofString "1..1"))],
  shapeCase "card-on-data" [link 72212 1 16 alice (.val (.ofString "1..1"))],
  shapeCase "card-open-max" [link 72213 1 16 name (.val (.ofString "3..*"))],
  shapeCase "card-empty-min" [link 72214 1 16 name (.val (.ofString "..3"))],
  shapeCase "card-letter-min" [link 72215 1 16 name (.val (.ofString "a..3"))],
  shapeCase "succeeds-atoms" [link 72216 1 20 alice (ref bob)],
  shapeCase "succeeds-from-link" [link 72217 1 20 70010 (ref alice)],
  shapeCase "binding-ok" [link 72218 1 param conf (ref person)],
  shapeCase "binding-from-data" [link 72219 1 param alice (ref person)],
  shapeCase "membership-to-value" [link 72220 1 11 team42 (.val (.int 1))],
  mk "coverage" "key-hash" "two-keys-without-card" [(moneySchema, 100), (moneyN [5, 6], 200)],
  mk "coverage" "key-hash" "card-allows-two" [(moneySchema ++ [link 70102 1 16 70100 (.val (.ofString "1..2"))], 100),
    (moneyN [5, 6], 200), (moneyN [1, 2, 3], 300)],
  mk "coverage" "key-mark" "card-on-mark-with-instances" [(moneySchema, 100), (money5, 200),
    ([link 70103 1 16 70100 (.val (.ofString "1..2"))], 300)],
  shapeCase "card-empty-min-open-max" [link 72221 1 16 name (.val (.ofString "..*"))],
  mk "coverage" "key-hash" "card-per-mark"
    [(moneySchema ++ [atom 72600 1 currencyT, link 70102 1 16 70100 (.val (.ofString "1..2")),
       link 70104 1 16 70101 (.val (.ofString "1..1"))], 100),
     (let es : List KeyEntry := [⟨⟨amount⟩, .val (.dec 5 0), []⟩, ⟨⟨currency⟩, .ref ⟨eur⟩, []⟩, ⟨⟨currency⟩, .ref ⟨72600⟩, []⟩]
      let i := contentId blake3 ⟨shop⟩ ⟨money⟩ es
      .assert ⟨i, ⟨shop⟩, ⟨money⟩, none, none⟩ ::
        es.map fun e => .assert ⟨keyLinkId blake3 i e, ⟨shop⟩, e.type, some (i, e.object), none⟩, 200)],
  mk "coverage" "sub-cycle" "two-cycles-with-a-common-supertype"
    [([atom 72700 1 2, atom 72701 1 2, atom 72702 1 2, atom 72703 1 2, atom 72704 1 2,
       link 72710 1 12 72701 (ref 72700), link 72711 1 12 72703 (ref 72700)], 100),
     ([link 72712 1 12 72701 (ref 72702), link 72713 1 12 72702 (ref 72701),
       link 72714 1 12 72703 (ref 72704), link 72715 1 12 72704 (ref 72703)], 200)],
  mk "coverage" "member-type" "retracted-with-a-domain-link"
    [(baseDelta ++ [atom team42 1 10, atom 72800 1 3, link 72801 1 12 72800 (ref 11)], 100),
     ([link 72802 1 72800 team42 (ref alice), link 72803 1 14 72800 (ref person)], 200),
     ([retract 72801, retract 72803], 300)],
  mk "coverage" "member-type" "unused-link-type-becomes-membership"
    [(baseDelta ++ [atom knows 1 3], 100), ([link 72804 1 12 knows (ref 11)], 200)],
  mk "coverage" "type-in-use" "unrelated-domain-link"
    [(baseDelta ++ [atom t2 1 2, link 72805 1 14 name (ref t2), atom 72806 1 2], 100), ([retract 72806], 200)],
  mk "coverage" "sub-cycle" "three-links-and-a-second-cycle"
    [([atom 72500 1 2, atom 72501 1 2, atom 72502 1 2, atom 72503 1 2, atom 72504 1 2,
       link 72512 1 12 72500 (ref 72501), link 72511 1 12 72501 (ref 72502), link 72513 1 12 72503 (ref 72504)], 100),
     ([link 72510 1 12 72502 (ref 72500), link 72514 1 12 72504 (ref 72503)], 200)]
]

/-- A slug for a file or directory name. -/
def slug (x : String) : String :=
  String.ofList (x.toList.filterMap fun c =>
    if c.isAlphanum then some c.toLower else if c == ' ' || c == '-' then some '-' else none)

end Metastrudel.Vectors
