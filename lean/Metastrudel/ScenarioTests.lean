import Metastrudel.Scenarios

/-!
# Scenario checks

One `#guard` (or a few) per scenario of `openspec/…/specs/kernel` and
`specs/store` that the Lean model can decide. The same step lists are the
named test vectors that `metastrudel-ref gen` writes (`Vectors.lean`).
-/
namespace Metastrudel
namespace Sc

/-! ## Vocabulary -/

def team7 := 70005
def robot := 70006
def money := 70007
def amount := 70008
def currency := 70009
def eur := 70011
def currencyT := 70012
def shop := 70013
def shop2 := 70014
def price := 70015
def call := 70016
def arg := 70017
def pos := 70018
def knows := 70019
def part_of := 70020
def team := 70021
def org := 70022
def owner := 70023
def owns := 70024
def owns7 := 70025
def confidence := 70026
def employee := 70027
def nameL := 70010
def tA := 70030
def tB := 70031

def jan2026 : Timestamp := 1767225600000000
def feb2026 : Timestamp := 1769904000000000
def mar2026 : Timestamp := 1772323200000000
def nextYear : Timestamp := 1798761600000000
def y2020 : Timestamp := 1577836800000000

/-- Person, name, alice with a name Link. -/
def baseDelta : Delta := basic

/-- Money key-marked with amount and currency; EUR; the shop context. -/
def moneySchema : Delta :=
  [atom money 1 2, atom amount 1 7, atom currency 1 7, atom currencyT 1 2, atom eur 1 currencyT,
   atom shop 1 10, atom shop2 1 10,
   link 70100 1 17 money (ref amount), link 70101 1 17 money (ref currency)]

def entries (amt : Int) : List KeyEntry :=
  [⟨⟨amount⟩, .val (.dec amt 0), []⟩, ⟨⟨currency⟩, .ref ⟨eur⟩, []⟩]

def moneyId (home : Nat) (amt : Int) : Id := contentId blake3 ⟨home⟩ ⟨money⟩ (entries amt)
def amountLinkId (home : Nat) (amt : Int) : Id := keyLinkId blake3 (moneyId home amt) ⟨⟨amount⟩, .val (.dec amt 0), []⟩
def currencyLinkId (home : Nat) (amt : Int) : Id := keyLinkId blake3 (moneyId home amt) ⟨⟨currency⟩, .ref ⟨eur⟩, []⟩

/-- Assert `amt` EUR in `home`, with its two key Links. -/
def money5 (home : Nat := shop) (amt : Int := 5) (valid : Option Interval := none) : Delta :=
  [.assert ⟨moneyId home amt, ⟨home⟩, ⟨money⟩, none, valid⟩,
   .assert ⟨amountLinkId home amt, ⟨home⟩, ⟨amount⟩, some (moneyId home amt, .val (.dec amt 0)), none⟩,
   .assert ⟨currencyLinkId home amt, ⟨home⟩, ⟨currency⟩, some (moneyId home amt, .ref ⟨eur⟩), none⟩]

def hasRule (r : String) (vs : List (String × List Nat)) : Bool := vs.any (·.1 == r)

def okAt (steps : List (Delta × Timestamp)) : Bool := (outcomes steps).all isOk

def finalGraph (steps : List (Delta × Timestamp)) : Graph := (run steps).1

def lastResult (steps : List (Delta × Timestamp)) : Option CommitResult :=
  match last steps with | .ok r => some r | .err _ => none

/-! ## Kernel: Primitive values -/

-- Out-of-bounds value is rejected
#guard lastViols [(baseDelta, 100), ([link 70200 1 name alice (.val (.str (List.replicate 1048577 65)))], 200)] ==
  [("malformed", [70200])]
#guard lastViols [(baseDelta, 100), ([link 70200 1 name alice (.val (.dec 1 29))], 200)] == [("malformed", [70200])]

/-! ## Kernel: Versions and liveness -/

-- Future-valid element is live
#guard lastViols [(baseDelta, 100), ([atom bob 1 person (some ⟨nextYear, none⟩)], 200), ([retract person], 300)] ==
  [("type-in-use", [person, alice, bob])]
-- Retracted element is not live
#guard let g := finalGraph [(baseDelta, 100), ([retract alice], 200)]
  !g.isLive ⟨alice⟩ && g.any fun e => e.id == ⟨alice⟩ && e.tx == ⟨100, some 200⟩

/-! ## Kernel: Id uniqueness -/

-- Reusing a live fresh id is rejected
#guard lastViols [(baseDelta, 100), ([atom alice 1 person], 200)] == [("duplicate-id", [alice])]
-- Same content asserted later is a no-op
#guard let s := [(moneySchema, 100), (money5, 200), (money5, 300)]
  lastResult s == some ⟨200, [], [], sortIds [moneyId shop 5, amountLinkId shop 5, currencyLinkId shop 5]⟩ &&
  ((finalGraph s).filter fun e => e.id == moneyId shop 5).length == 1
-- Two different elements with one id in one delta
#guard lastViols [(baseDelta, 100), ([atom bob 1 person, atom bob 1 2], 200)] == [("duplicate-id", [bob])]

/-! ## Kernel: Re-assertion creates a version -/

-- Retracted content can be asserted again
#guard let s := [(moneySchema, 100), (money5, 200),
    ([.retract (moneyId shop 5)], 300), (money5, 400)]
  okAt s && ((finalGraph s).filter fun e => e.id == moneyId shop 5).map (·.tx) == [⟨200, some 300⟩, ⟨400, none⟩]
-- Valid-time correction keeps identity
#guard let s := [(baseDelta, 100), ([retract alice, atom alice 1 person (some ⟨50, none⟩)], 200)]
  okAt s && (lookup (finalGraph s) (.tx 200) ⟨alice⟩).map (·.valid) == some ⟨50, none⟩ &&
    (lookup (finalGraph s) (.tx 150) ⟨alice⟩).map (·.valid) == some ⟨100, none⟩
-- A version may not change fields
#guard lastViols [(baseDelta ++ [atom robot 1 2], 100), ([retract alice, retract 70010], 200), ([atom alice 1 robot], 300)] ==
  [("no-update", [alice])]

/-! ## Kernel: Id kinds -/

-- Squatting a content id is rejected
#guard lastViols [(baseDelta ++ moneySchema, 100), ([.assert ⟨moneyId shop 5, ⟨1⟩, ⟨person⟩, none, none⟩], 200)] ==
  [("id-kind", [(moneyId shop 5).raw])]
-- Content id with the top bit clear is rejected
#guard hasRule "id-kind" (lastViols [(moneySchema, 100), ([atom 70300 shop money], 200)])

/-! ## Kernel: Key marks -/

-- Marking a type with instances is rejected
#guard lastViols [(moneySchema ++ [atom 70305 1 7], 100), (money5, 200), ([link 70301 1 17 money (ref 70305)], 300)] ==
  [("key-mark", [70301, money])]
#guard hasRule "key-mark" (lastViols [(moneySchema, 100), (money5, 200), ([retract 70101], 300)])
-- Marking a link type that is used outside its key position is rejected
#guard lastViols [(moneySchema ++ baseDelta ++ [atom 70306 1 7], 100),
  ([link 70307 1 70306 alice (.val (.int 1))], 200), ([link 70308 1 17 money (ref 70306)], 300)] ==
  [("key-mark", [70308, money])]
-- Marks stay fixed after instances are retracted
#guard hasRule "key-mark" (lastViols [(moneySchema, 100), (money5, 200), ([.retract (moneyId shop 5)], 300),
  ([retract 70101], 400)])
-- Subtype does not inherit marks
#guard okAt [(moneySchema ++ [atom price 1 2, link 70302 1 12 price (ref money)], 100), ([atom 70303 shop price], 200)]

/-! ## Kernel: Content-addressed identity -/

-- Equal content in one home is one element
#guard let s := [(moneySchema, 100), (money5, 200), (money5, 300)]
  okAt s && (lastResult s).map (·.noops.length) == some 3
-- A value is timeless
#guard let s := [(moneySchema ++ baseDelta, 100), (money5, 200),
    ([atom 70304 1 7, link 70305 1 70304 alice (.ref (moneyId shop 5)) (some ⟨y2020, none⟩)], 300)]
  okAt s && ((finalGraph s).filter fun e => e.id == moneyId shop 5 || e.id == amountLinkId shop 5).all
    (·.valid == Interval.always)
-- A bounded value is rejected
#guard hasRule "key-hash" (lastViols [(moneySchema, 100), (money5 shop 5 (some ⟨mar2026, none⟩), 200)])
-- Same content in another home is another element
#guard moneyId shop 5 != moneyId shop2 5 && okAt [(moneySchema, 100), (money5 shop, 200), (money5 shop2, 300)]
-- Key-link order does not matter
#guard okAt [(moneySchema, 100), ((money5).reverse, 200)]
-- Wrong id is rejected
#guard hasRule "key-hash" (lastViols [(moneySchema, 100),
  ([.assert ⟨⟨(moneyId shop 6).raw⟩, ⟨shop⟩, ⟨money⟩, none, none⟩] ++ (money5).tail, 200)])
-- Key link in another home is rejected
#guard hasRule "key-hash" (lastViols [(moneySchema, 100),
  ([(money5).head!, .assert ⟨amountLinkId shop 5, ⟨shop2⟩, ⟨amount⟩, some (moneyId shop 5, .val (.dec 5 0)), none⟩,
    (money5)[2]!], 200)])

/-! ## Kernel: Key-link counts -/

-- A missing key link is rejected
#guard lastViols [(moneySchema, 100), ((money5).take 2, 200)] == [("key-hash", [(moneyId shop 5).raw])]

def callSchema : Delta :=
  [atom call 1 2, atom arg 1 7, atom pos 1 7, atom shop 1 10, atom person 1 2, atom 70400 1 person,
   link 70401 1 17 call (ref arg), link 70402 1 16 70401 (.val (.ofString "0..*"))]
def argEntry (o : Nat) : KeyEntry := ⟨⟨arg⟩, .ref ⟨o⟩, []⟩
def callEntries : List KeyEntry := [argEntry 70400, argEntry 1, argEntry 2]
def callId : Id := contentId blake3 ⟨shop⟩ ⟨call⟩ callEntries
def callDelta : Delta :=
  .assert ⟨callId, ⟨shop⟩, ⟨call⟩, none, none⟩ ::
  ([70400, 1, 2].map fun o => .assert ⟨keyLinkId blake3 callId (argEntry o), ⟨shop⟩, ⟨arg⟩, some (callId, .ref ⟨o⟩), none⟩)
-- A counted mark allows many key links
#guard okAt [(callSchema, 100), (callDelta, 200)]
-- A marked link outside its key position is rejected
#guard lastViols [(callSchema, 100), ([link 70403 1 arg 70400 (ref 1)], 200)] == [("key-hash", [70403])]

/-! ## Kernel: Content id collisions are detected -/

/-- A hash under which every Atom content id collides (key-link ids do not). -/
def constHash (b : Bytes) : Bytes := if b.take domainEl.length == domainEl then List.replicate 32 7 else blake3 b

-- Colliding content is rejected
#guard let H := constHash
  let m (amt : Int) : Delta :=
    let i := contentId H ⟨shop⟩ ⟨money⟩ (entries amt)
    [.assert ⟨i, ⟨shop⟩, ⟨money⟩, none, none⟩,
     .assert ⟨keyLinkId H i ⟨⟨amount⟩, .val (.dec amt 0), []⟩, ⟨shop⟩, ⟨amount⟩, some (i, .val (.dec amt 0)), none⟩,
     .assert ⟨keyLinkId H i ⟨⟨currency⟩, .ref ⟨eur⟩, []⟩, ⟨shop⟩, ⟨currency⟩, some (i, .ref ⟨eur⟩), none⟩]
  match (replay H [(moneySchema, 100), (m 5, 200), (m 6, 300)]).2 with
  | [_, .ok _, .err vs] => vs.any fun v => v.rule == .kernel .idCollision && v.elements == [contentId H ⟨shop⟩ ⟨money⟩ (entries 6)]
  | _ => false

/-! ## Kernel: Key stability -/

-- Retracting a key link alone is rejected
#guard lastViols [(moneySchema, 100), (money5, 200), ([.retract (currencyLinkId shop 5)], 300)] ==
  [("key-stable", sortIds [currencyLinkId shop 5, moneyId shop 5] |>.map (·.raw) |> fun l =>
    if l.head! == (currencyLinkId shop 5).raw then l else l.reverse)]
-- Retracting the object of a key link is rejected
#guard lastViols [(moneySchema, 100), (money5, 200), ([retract eur], 300)] ==
  [("key-stable", [(currencyLinkId shop 5).raw, (moneyId shop 5).raw])]
-- Adding a key link later is rejected
#guard hasRule "key-stable" (lastViols [(moneySchema, 100), ((money5).take 2, 200)] ++
  lastViols [(moneySchema ++ [atom 70404 1 7], 100), (money5, 200),
    ([.assert ⟨keyLinkId blake3 (moneyId shop 5) ⟨⟨amount⟩, .val (.dec 6 0), []⟩, ⟨shop⟩, ⟨amount⟩,
      some (moneyId shop 5, .val (.dec 6 0)), none⟩], 300)])

/-! ## Kernel: Reference integrity -/

-- Unknown subject
#guard lastViols [(baseDelta, 100), ([link 70500 1 name 99999 (.val (.ofString "x"))], 200)] == [("dangling-ref", [70500, 99999])]
-- Subject in the same delta
#guard okAt [(baseDelta, 100), ([link 70501 1 name bob (.val (.ofString "Bob")), atom bob 1 person], 200)]
#guard okAt [(baseDelta, 100), ([atom bob 1 person, link 70501 1 name bob (.val (.ofString "Bob"))], 200)]
-- Links that are each other's subject
#guard lastViols [(baseDelta, 100), ([link 70502 1 name 70503 (ref alice), link 70503 1 name 70502 (ref alice)], 200)] ==
  [("dangling-ref", [70502, 70503]), ("dangling-ref", [70503, 70502])]

/-! ## Kernel: Layers -/

def layerOf (g : Graph) (x : Nat) : Option Layer :=
  (g.liveSet.find? (·.id == ⟨x⟩)).bind (layer g.liveSet)

-- Schema and Data atoms
#guard let g := finalGraph [(baseDelta, 100)]; layerOf g person == some .schema && layerOf g alice == some .data
-- Atom of a Meta base type is Data
#guard layerOf (finalGraph [([atom team42 1 10], 100)]) team42 == some .data
-- Link takes subject's layer
#guard let g := finalGraph [([atom team42 1 10, atom team 1 4, link 70600 1 11 team42 (ref 1),
    link 70601 1 11 team (ref 1)], 100)]
  layerOf g 70600 == some .data && layerOf g 70601 == some .schema

/-! ## Kernel: Layer rule -/

-- Schema link type on a Schema subject is rejected
#guard lastViols [(baseDelta, 100), ([link 70602 1 name person (.val (.ofString "x"))], 200)] == [("layer", [70602, name])]
-- Data element as a type is rejected
#guard lastViols [(baseDelta, 100), ([atom 70603 1 alice], 200)] == [("layer", [70603, alice])]
-- Link type as an atom's type is rejected
#guard lastViols [(baseDelta, 100), ([atom 70604 1 name], 200)] == [("layer", [70604, name])]
-- Meta classifies both lower layers
#guard okAt [([atom team42 1 10, atom team 1 4, link 70600 1 11 team42 (ref 1), link 70601 1 11 team (ref 1)], 100)]

/-! ## Kernel: Prelude -/

-- Fresh store has the prelude; Root is its own home
#guard (finalGraph []).length == 195 && (lookup prelude (.tx 0) P.Root).map (·.home) == some P.Root
-- @tg: verifies:: [[openspec:kernel#Prelude#Fresh store has the shipped vocabularies]] {level: unit}
#guard (lookup (finalGraph []) (.tx 0) Q.Program).map (fun e => (e.isAtom, e.type, e.home)) ==
    some (true, P.Type_, P.Root) &&
  ((lookup (finalGraph []) (.tx 0) Q.Program).bind (layerF (Graph.liveSet (finalGraph [])) 10)) == some .schema

/-! ## Kernel: Closed Meta -/

-- Prelude cannot be retracted
#guard hasRule "prelude" (lastViols [([retract 10], 100)])
-- Meta cannot be extended
#guard lastViols [([link 70700 1 12 8 (ref 9)], 100)] == [("prelude", [70700])]
-- @tg: verifies:: [[openspec:kernel#Closed Meta#Shipped vocabulary cannot be retracted]] {level: unit}
-- (the cascade to its marks 33098–33099 and their card Link 33161 is reported too)
#guard let vs := lastViols [([retract 32772], 100)]
  vs.contains ("prelude", [32772]) && vs.all (·.1 == "prelude") -- q:Call
-- @tg: verifies:: [[openspec:kernel#Closed Meta#Shipped vocabulary cannot be extended]] {level: unit}
#guard lastViols [([link 70701 1 14 32812 (ref 8)], 100)] == [("prelude", [70701])] -- domain on q:arg
-- Reserved id
#guard lastViols [([atom 500 1 2], 100)] == [("prelude", [500])]

/-! ## Kernel: Meta link shapes -/

-- Key mark to a value
#guard lastViols [(moneySchema, 100), ([link 70800 1 17 money (.val (.ofString "amount"))], 200)] ==
  [("meta-shape", [70800])]
-- Membership from a non-context
#guard lastViols [(baseDelta, 100), ([atom bob 1 person], 200), ([link 70801 1 11 alice (ref bob)], 300)] ==
  [("meta-shape", [70801])]
-- Subtyping a classifier type
#guard lastViols [([atom 70802 1 2], 100), ([link 70803 1 12 70802 (ref 2)], 200)] == [("meta-shape", [70803])]
-- Malformed cardinality
#guard lastViols [([atom owner 1 6], 100), ([link 70804 1 16 owner (.val (.ofString "2..1"))], 200)] ==
  [("meta-shape", [70804])]

/-! ### Refinement predicate link types (M1, [[tg.md/adr/0037-value-refinement-link-types]]) -/

def code := 70810
def age := 70811

-- Refinement predicate link types are in the prelude: ids 29–33, Atoms of type LinkType, home Root
#guard [29, 30, 31, 32, 33].all fun i =>
  (lookup prelude (.tx 0) ⟨i⟩).map (fun e => (e.isAtom, e.type, e.home)) == some (true, P.LinkType, P.Root)
#guard ([29, 30, 31, 32, 33].map fun i => (preludeNames.lookup ⟨i⟩)) ==
  [some "min_value", some "max_value", some "one_of", some "length", some "pattern"]
-- External predicate link type is in the prelude: id 34, an Atom of type LinkType, home Root (add-certified-checking 2.1)
-- @tg: verifies:: [[openspec:kernel#Prelude#External predicate link type is in the prelude]] {level: unit}
#guard (lookup prelude (.tx 0) 34).map (fun e => (e.isAtom, e.type, e.home)) == some (true, P.LinkType, P.Root)
#guard preludeNames.lookup ⟨34⟩ == some "external"
-- the next id stays reserved
#guard lastViols [([atom 35 1 3], 100)] == [("prelude", [35])]
-- External predicate: a Link of `external` from a refined atom type to a checking predicate is well-formed
-- @tg: verifies:: [[openspec:certified-checking#External predicate#Well-formed commit-mode predicate]] {level: unit}
#guard okAt [([atom 70830 1 2, atom 70832 1 2, link 70831 1 13 70830 (ref 24)], 100),
  ([link 70833 1 34 70830 (ref 70832)], 200)]
-- the object must be an Element, not a Value
-- @tg: verifies:: [[openspec:certified-checking#External predicate#External predicate on a Value]] {level: unit}
#guard lastViols [([atom 70830 1 2, atom 70832 1 2, link 70831 1 13 70830 (ref 24)], 100),
  ([link 70834 1 34 70830 (.val (.ofString "validEmail"))], 200)] == [("meta-shape", [70834])]
-- the subject must be an atom type
#guard lastViols [([atom 70836 1 3, atom 70832 1 2, link 70835 1 34 70836 (ref 70832)], 100)] ==
  [("meta-shape", [70835])]
-- Unparsable pattern
#guard lastViols [([atom code 1 2], 100), ([link 70812 1 33 code (.val (.ofString "[a-"))], 200)] ==
  [("meta-shape", [70812])]
-- Predicate on a link type
#guard lastViols [(baseDelta, 100), ([link 70813 1 29 name (.val (.int 0))], 200)] == [("meta-shape", [70813])]
-- Element as a bound
#guard lastViols [(baseDelta, 100), ([atom age 1 2], 200), ([link 70814 1 30 age (ref alice)], 300)] ==
  [("meta-shape", [70814])]
-- Each predicate row accepts its shape
#guard isOk (last [([atom age 1 2, atom code 1 2], 100),
  ([link 70815 1 29 age (.val (.int 0)), link 70816 1 30 age (.val (.int 150)),
    link 70817 1 31 code (.val (.ofString "A")), link 70818 1 32 code (.val (.ofString "1..8")),
    link 70819 1 33 code (.val (.ofString "[A-Z]{1,3}\\d*"))], 200)])
-- A `length` object follows the `card` syntax; a `pattern` object is a parsable Str
#guard lastViols [([atom code 1 2], 100), ([link 70820 1 32 code (.val (.ofString "2..1"))], 200)] ==
  [("meta-shape", [70820])]
#guard lastViols [([atom code 1 2], 100), ([link 70821 1 32 code (.val (.int 3))], 200)] ==
  [("meta-shape", [70821])]
#guard lastViols [([atom code 1 2], 100), ([link 70822 1 33 code (.val (.int 3))], 200)] ==
  [("meta-shape", [70822])]
#guard lastViols [([atom code 1 2], 100), ([link 70823 1 33 code (.val (.ofString "^[a-z]+$"))], 200)] ==
  [("meta-shape", [70823])]
-- A predicate's subject is an atom type, not an instance
#guard lastViols [(baseDelta, 100), ([link 70824 1 31 alice (.val (.ofString "x"))], 200)] == [("meta-shape", [70824])]

/-! ## Kernel: Subtype acyclicity -/

-- Cycle is rejected
#guard lastViols [([atom tA 1 2, atom tB 1 2, link 70900 1 12 tA (ref tB)], 100), ([link 70901 1 12 tB (ref tA)], 200)] ==
  [("sub-cycle", [70900, 70901])]

/-! ## Kernel: Home -/

-- Home that is not a context
#guard lastViols [(baseDelta, 100), ([atom bob alice person], 200)] == [("home", [bob, alice])]
-- First user context
#guard okAt [([atom team42 1 10], 100)]
-- Contexts that are each other's home
#guard lastViols [([atom team42 team7 10, atom team7 team42 10], 100)] == [("home", [team42, team7]), ("home", [team7, team42])]

/-! ## Kernel: Home in use -/

def teamSetup : Delta := [atom person 1 2, atom team42 1 10, atom alice team42 person]
-- Context with elements
#guard lastViols [(teamSetup, 100), ([retract team42], 200)] == [("home-in-use", [team42, alice])]
-- Context and its elements together
#guard okAt [(teamSetup, 100), ([retract team42, retract alice], 200)]

/-! ## Kernel: Membership -/

-- Home implies member
#guard memberB (finalGraph [(teamSetup, 100)]).liveSet ⟨team42⟩ ⟨alice⟩
-- Membership adds a second context
#guard let g := (finalGraph [(teamSetup ++ [atom team7 1 10], 100), ([link 71000 1 11 team7 (ref alice)], 200)]).liveSet
  memberB g ⟨team42⟩ ⟨alice⟩ && memberB g ⟨team7⟩ ⟨alice⟩ &&
    (g.find? (·.id == ⟨alice⟩)).map (·.home) == some ⟨team42⟩
-- Subtype of Membership confers membership
#guard let g := (finalGraph [(teamSetup ++ [atom team7 1 10, atom bob 1 person, atom part_of 1 3,
    link 71001 1 12 part_of (ref 11)], 100), ([link 71002 1 part_of team7 (ref bob)], 200)]).liveSet
  memberB g ⟨team7⟩ ⟨bob⟩

/-! ## Kernel: Global view -/

-- Root holds only what is homed in it
#guard let g := finalGraph [(teamSetup, 100)]
  let ids (p : ScanPattern) := (scan g (.tx 100) p).map (·.id.raw)
  -- chk:Ledger (40960) is an Atom of declared type Context homed in Root too
  ids { memberOf := some P.Root, shape := some .atom, type := some (.exact ⟨10⟩) } == [1, 40960, team42] &&
  !(ids { memberOf := some P.Root }).contains alice &&
  (ids {}).contains alice && (ids {}).contains team42

/-! ## Kernel: Membership types are frozen while in use -/

-- Turning a used link type into a membership
#guard lastViols [(baseDelta ++ [atom knows 1 3, atom bob 1 person, link 71100 1 knows alice (ref bob)], 100),
  ([link 71101 1 12 knows (ref 11)], 200)] == [("member-type", [71101, knows])]

/-! ## Kernel: Context types are frozen while in use -/

-- Detaching a used context type from Context
#guard lastViols [([atom person 1 2, atom org 1 2, atom team 1 2, link 71200 1 12 team (ref org),
    link 71201 1 12 org (ref 10), atom team42 1 team, atom alice team42 person], 100), ([retract org], 200)] ==
  [("context-type", [71200, team]), ("context-type", [71201, team])]

/-! ## Kernel: Lifetime containment -/

-- Link outliving its subject is rejected
#guard lastViols [(baseDelta, 100), ([link 71300 1 name alice (.val (.ofString "x")) (some ⟨50, none⟩)], 200)] ==
  [("containment", [71300, alice])]

/-! ## Kernel: Cascading retract -/

def ownsSetup : Delta :=
  baseDelta ++ [atom owns 1 2, atom owner 1 6, atom confidence 1 7, atom owns7 1 owns,
    link 71400 1 owner owns7 (ref alice), link 71401 1 confidence 71400 (.val (.dec 9 1))]
-- Retracting an atom retracts its links
#guard lastResult [(ownsSetup, 100), ([retract alice], 200)] == some ⟨200, [], sortIds [⟨alice⟩, ⟨70010⟩, ⟨71400⟩, ⟨71401⟩], []⟩
-- Retracting an unused link type retracts its rules
#guard lastResult [([atom owner 1 6, atom person 1 2, link 71402 1 14 owner (ref person),
    link 71403 1 15 owner (ref person), link 71404 1 16 owner (.val (.ofString "1..1"))], 100), ([retract owner], 200)] ==
  some ⟨200, [], [⟨owner⟩, ⟨71402⟩, ⟨71403⟩, ⟨71404⟩], []⟩

/-! ## Kernel: Type in use -/

-- Type with live instances
#guard lastViols [(baseDelta, 100), ([retract person], 200)] == [("type-in-use", [person, alice])]
-- Type and instances together
#guard okAt [(baseDelta, 100), ([retract person, retract alice], 200)]
-- Instances removed by the cascade
#guard okAt [(baseDelta, 100), ([retract alice, retract name], 200)]
-- Type named by a rule
#guard lastViols [([atom owner 1 6, atom person 1 2, link 71405 1 15 owner (ref person)], 100), ([retract person], 200)] ==
  [("type-in-use", [person, 71405])]

/-! ## Kernel: Immutability -/

-- Retract keeps the element readable
#guard let s := [(baseDelta, 100), ([retract alice], 200)]
  (lookup (finalGraph s) (.tx 150) ⟨alice⟩).map (fun e => (e.id, e.home, e.type, e.link, e.valid)) ==
  (lookup (finalGraph [(baseDelta, 100)]) (.tx 150) ⟨alice⟩).map (fun e => (e.id, e.home, e.type, e.link, e.valid))

/-! ## Kernel: Commits preserve the past -/

#guard let before := finalGraph [(baseDelta, 100)]
  let after := finalGraph [(baseDelta, 100), ([retract alice, atom bob 1 person], 200)]
  (scan before (.tx 150) {}).map (·.id) == (scan after (.tx 150) {}).map (·.id)

/-! ## Kernel: Delta semantics -/

-- Order does not matter
#guard outcomes [(baseDelta, 100), ([retract alice, atom bob 1 person], 200)] ==
  outcomes [(baseDelta, 100), ([atom bob 1 person, retract alice], 200)]
-- Empty delta
#guard outcomes [(baseDelta, 100), ([], 200), ([atom bob 1 person], 150)] ==
  [.ok ⟨100, [⟨person⟩, ⟨alice⟩, ⟨name⟩, ⟨70010⟩].foldr insertId [], [], []⟩, .ok ⟨100, [], [], []⟩,
   .ok ⟨150, [⟨bob⟩], [], []⟩]
-- Delta of no-ops
#guard (lastResult [(moneySchema, 100), (money5, 200), (money5, 300)]).map (·.tx) == some 200

/-! ## Kernel: Retract needs a live element -/

#guard lastViols [([retract 99999], 100)] == [("unknown-id", [99999])]
#guard lastViols [(baseDelta, 100), ([retract bob], 200)] == [("unknown-id", [bob])]
#guard lastViols [(baseDelta, 100), ([retract alice, retract 70010], 200), ([retract alice], 300)] == [("unknown-id", [alice])]
-- Retract of an element asserted in the same delta
#guard hasRule "unknown-id" (lastViols [(baseDelta, 100), ([atom bob 1 person, retract bob], 200)])

/-! ## Store: Transaction time, default valid interval -/

-- Clock steps back
#guard (outcomes [(baseDelta, 100), ([atom bob 1 person], 50)]).map (match · with | .ok r => r.tx | _ => 0) == [100, 101]
-- Default valid interval
#guard (lookup (finalGraph [(baseDelta, 100)]) (.tx 100) ⟨alice⟩).map (·.valid) == some ⟨100, none⟩

/-! ## Store: Read views -/

-- As-of transaction time
#guard let g := finalGraph [(baseDelta, 100), ([atom bob 1 person], 200), ([retract alice, retract 70010], 300),
    ([atom 71500 1 person], 400)]
  (lookup g (.tx 250) ⟨alice⟩).isSome && (lookup g (.tx 400) ⟨alice⟩).isNone
-- Bitemporal view
#guard let g := finalGraph [(baseDelta, 100), ([link 71501 1 name alice (.val (.ofString "A")) (some ⟨mar2026, none⟩)], jan2026)]
  (lookup g (.bitemporal feb2026 jan2026) ⟨71501⟩).isNone
-- Transaction-time view shows every valid time
#guard let g := finalGraph [(baseDelta, 100), ([link 71501 1 name alice (.val (.ofString "A")) (some ⟨nextYear, none⟩)], jan2026)]
  (lookup g (.tx jan2026) ⟨71501⟩).isSome && (lookup g (.bitemporal jan2026 jan2026) ⟨71501⟩).isNone

/-! ## Store: Point lookup -/

#guard (lookup (finalGraph [(baseDelta, 100)]) (.tx 100) ⟨99999⟩).isNone
-- Re-asserted id
#guard let g := finalGraph [(baseDelta, 100), ([retract alice, retract 70010], 200), ([atom alice 1 person], 300)]
  (lookup g (.tx 150) ⟨alice⟩).map (·.tx) == some ⟨100, some 200⟩ && (lookup g (.tx 300) ⟨alice⟩).map (·.tx) == some ⟨300, none⟩

/-! ## Store: Pattern scans -/

-- Outgoing links
#guard (scan (finalGraph [(ownsSetup, 100)]) (.tx 100) { subject := some ⟨owns7⟩ }).map (·.id.raw) == [71400]
-- Value lookup
#guard let g := finalGraph [(baseDelta, 100), ([atom bob 1 person, link 71600 1 name bob (.val (.ofString "Alice")),
    atom 71601 1 7, link 71602 1 name bob (.val (.int 1))], 200)]
  (scan g (.tx 200) { type := some (.exact ⟨name⟩), object := some (.val (.ofString "Alice")) }).map (·.id.raw) ==
    [70010, 71600]
-- Member-scoped scan
#guard let g := finalGraph [(teamSetup ++ [atom bob 1 person], 100), ([link 71603 1 11 team42 (ref bob)], 200)]
  (scan g (.tx 200) { shape := some .atom, memberOf := some ⟨team42⟩ }).map (·.id.raw) == [alice, bob]
-- Subtype closure
#guard let g := finalGraph [([atom person 1 2, atom employee 1 2, link 71604 1 12 employee (ref person),
    atom alice 1 person, atom bob 1 employee], 100)]
  (scan g (.tx 100) { type := some (.withSubtypes ⟨person⟩) }).map (·.id.raw) == [alice, bob]

/-! ## Store: Commit result, violations, retraction -/

-- Cascade is reported
#guard lastResult [(baseDelta, 100), ([retract alice], 200)] == some ⟨200, [], [⟨alice⟩, ⟨70010⟩], []⟩
-- One violation per retracted type
#guard lastViols [(baseDelta ++ [atom bob 1 person], 100), ([retract person], 200)] == [("type-in-use", [person, alice, bob])]
-- Two violations
#guard lastViols [(baseDelta, 100), ([retract person, retract 99999], 200)] ==
  [("unknown-id", [99999]), ("type-in-use", [person, alice])]
-- Retracted element in history
#guard (lookup (finalGraph [(baseDelta, 100), ([retract alice], 200)]) (.tx 150) ⟨alice⟩).isSome
-- Failed commit leaves no trace
#guard let s := [(baseDelta, 100), ([atom bob 1 person, atom 71700 1 person,
    link 71701 1 name bob (.val (.ofString "B")) (some ⟨50, none⟩)], 200)]
  (finalGraph s).length == (finalGraph [(baseDelta, 100)]).length

end Sc
end Metastrudel
