import Metastrudel.Kernel

/-!
# The Meta prelude

The 38 Meta elements of [[kernel-invariants#^prelude-table]], with fixed ids.
Ids 29–33 are the refinement predicate link types of M1
([[tg.md/adr/0037-value-refinement-link-types]]); id 34 is M6's `external`
([[tg.md/adr/0064-external-predicates-are-prelude-links]]).
Every one has home Root, valid interval `[min Timestamp, ∞)` and transaction
interval `[0, ∞)`. This file is the source of the prelude: `metastrudel-ref`
writes `testvectors/v1/prelude.json` from it, and the Rust table is generated
from that file.
-/
namespace Metastrudel
namespace P

def Root : Id := 1
def Type_ : Id := 2
def LinkType : Id := 3
def Signature : Id := 4
def Parameter : Id := 5
def Role : Id := 6
def Attribute : Id := 7
def Node : Id := 8
def Edge : Id := 9
def Context : Id := 10
def Membership : Id := 11
def sub_of : Id := 12
def refines : Id := 13
def domain : Id := 14
def range : Id := 15
def card : Id := 16
def key : Id := 17
def conforms_to : Id := 18
def extends_ : Id := 19
def succeeds : Id := 20
def Bool_ : Id := 21
def Int_ : Id := 22
def Dec : Id := 23
def Str : Id := 24
def Bytes : Id := 25
def Time : Id := 26
def Duration : Id := 27
def Iri : Id := 28
def min_value : Id := 29
def max_value : Id := 30
def one_of : Id := 31
def length : Id := 32
def pattern : Id := 33
def external : Id := 34

end P

def preludeTx : Interval := ⟨0, none⟩

def preludeAtom (id type : Id) : Element := ⟨id, P.Root, type, none, Interval.always, preludeTx⟩
def preludeSubOf (id sub sup : Id) : Element :=
  ⟨id, P.Root, P.sub_of, some (sub, .ref sup), Interval.always, preludeTx⟩

/-- Names of the prelude elements, in id order (for vectors and docs). -/
def preludeNames : List (Id × String) :=
  [(1, "Root"), (2, "Type"), (3, "LinkType"), (4, "Signature"), (5, "Parameter"), (6, "Role"),
   (7, "Attribute"), (8, "Node"), (9, "Edge"), (10, "Context"), (11, "Membership"), (12, "sub_of"),
   (13, "refines"), (14, "domain"), (15, "range"), (16, "card"), (17, "key"), (18, "conforms_to"),
   (19, "extends"), (20, "succeeds"), (21, "Bool"), (22, "Int"), (23, "Dec"), (24, "Str"),
   (25, "Bytes"), (26, "Time"), (27, "Duration"), (28, "Iri"),
   (29, "min_value"), (30, "max_value"), (31, "one_of"), (32, "length"), (33, "pattern"),
   (34, "external"),
   (64, "Signature sub_of Context"), (65, "Parameter sub_of LinkType"),
   (66, "Role sub_of LinkType"), (67, "Attribute sub_of LinkType")]

/-- The prelude graph. -/
def prelude : List Element :=
  [preludeAtom P.Root P.Context] ++
  ([P.Type_, P.LinkType, P.Signature, P.Parameter, P.Role, P.Attribute, P.Node, P.Edge, P.Context].map
    fun i => preludeAtom i P.Type_) ++
  ([P.Membership, P.sub_of, P.refines, P.domain, P.range, P.card, P.key, P.conforms_to, P.extends_,
    P.succeeds].map fun i => preludeAtom i P.LinkType) ++
  ([P.Bool_, P.Int_, P.Dec, P.Str, P.Bytes, P.Time, P.Duration, P.Iri].map fun i => preludeAtom i P.Type_) ++
  ([P.min_value, P.max_value, P.one_of, P.length, P.pattern, P.external].map fun i => preludeAtom i P.LinkType) ++
  [preludeSubOf 64 P.Signature P.Context, preludeSubOf 65 P.Parameter P.LinkType,
   preludeSubOf 66 P.Role P.LinkType, preludeSubOf 67 P.Attribute P.LinkType]

def preludeIds : List Id := prelude.map (·.id)

def isPreludeId (i : Id) : Bool := preludeIds.contains i

/-- The ids of the shipped link types: the `q:` link types and Attributes `[32800, 32825)` and the
`chk:` link types `[40962, 40977)` (design D1 of `add-certified-checking`). -/
def isShippedLinkTypeId (i : Id) : Bool :=
  (32800 ≤ i.raw && i.raw < 32825) || (40962 ≤ i.raw && i.raw < 40977)

/-- An Element of the Meta layer by id: a prelude Element, or a shipped link type. A shipped link
type is Meta like the prelude's, so that a Link of it may sit on a Schema Element (the `chk:mode`
Link on an `external` Link, whose subject is a Type). -/
def isMetaId (i : Id) : Bool := isPreludeId i || isShippedLinkTypeId i

#guard prelude.length == 38
#guard preludeIds.eraseDups.length == 38
-- id 34 is M6's `external`, an Atom of declared type LinkType (the base version of the first 37 does not change)
#guard isPreludeId 34
#guard prelude.any fun e => e.id == 34 && e.type == P.LinkType && e.link.isNone
#guard (prelude.filter fun e => e.id != 34).length == 37
#guard preludeIds.all fun i => 0 < i.raw && i.raw < 65536
#guard preludeIds.all fun i => i.raw < 2 ^ 15
#guard (preludeNames.map (·.1)) == preludeIds
#guard prelude.all fun e => e.home == P.Root && e.valid == Interval.always && e.tx == preludeTx

end Metastrudel
