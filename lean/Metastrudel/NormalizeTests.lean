import Metastrudel.Normalize

/-!
# Normaliser checks

One `#guard` per scenario of the requirements `normalize` implements (task 3.4).
Programs are written as `Elpi.Host.Ast` values, the form `Surface.parse`
returns (task 4.1), so the checks do not depend on the parser.
-/
namespace Metastrudel.Query.NormalizeTests

open Examples (lib owns)
abbrev A := Elpi.Host.Ast.Term
abbrev AG := Elpi.Host.Ast.Goal

/-! ## Building surface programs -/

def v (n : String) : A := .var n
def c (n : String) : A := .const n
def ap (f : String) (args : List A) : A := .app (.const f) args
def call (p : String) (args : List A) : AG := .call p args

def headOf (p : String) (args : List A) : A := if args.isEmpty then .const p else ap p args

def clause (p : String) (args : List A) (body : AG := .true) (line : Nat := 1) : Elpi.Host.Ast.Clause :=
  { pred := p, head := headOf p args, body, pos := { line } }

def prog (cs : List Elpi.Host.Ast.Clause) : Elpi.Host.Ast.Program := { clauses := cs.toArray }

/-! ## Names of the library -/

def person : Id := 70102
def ownerT : Id := 70103
def team42 : Id := 70104
def alice1 : Id := 70105
def alice2 : Id := 70106
def partOf : Id := 70107

/-- owns and person are atom types, owner and part_of link types, team42 a
constant; alice has two targets. -/
def names : NameTable :=
  [("owns", owns, P.Type_), ("person", person, P.Type_), ("owner_of", ownerT, P.LinkType),
   ("team42", team42, P.Node), ("alice", alice1, P.Node), ("alice", alice2, P.Node),
   ("part_of", partOf, P.LinkType)]

def norm (cs : List Elpi.Host.Ast.Clause) : Except CodecError (Program × List Local × Hints) :=
  normalize blake3 names lib (prog cs)

def code (cs : List Elpi.Host.Ast.Clause) : Option CodecErrorCode :=
  match norm cs with
  | .error e => some e.code
  | .ok _ => none

def prog? (cs : List Elpi.Host.Ast.Clause) : Option Program :=
  match norm cs with
  | .ok (q, _, _) => some q
  | .error _ => none

def predId (n : String) (k : Nat) : Id := localId blake3 lib (.pred n k)
def symId (n : String) : Id := localId blake3 lib (.sym n)

/-! ## Name resolution, typing sugar, q.here -/

-- owners X :- owns E, owner E X.   (the Examples program, with owner a predicate)
def ownersSrc := [clause "owners" [v "X"] (.conj [call "owns" [v "E"], call "owner" [v "E", v "X"]])]
#guard prog? ownersSrc == some Examples.ownersQ
-- Locals are decoded: the locals are owners/1 then owner/2, in order of first occurrence
#guard (norm ownersSrc).toOption.map (·.2.1) == some [.pred "owners" 1, .pred "owner" 2]
-- Hints restore names
#guard (norm ownersSrc).toOption.map (·.2.2) == some ["X E"]

-- q.here is left for evaluation: adult X :- person X.  →  of q.here X person
-- @tg: verifies:: [[openspec:query-codec#The scope constant q.here#q.here is left for evaluation]] {level: unit}
#guard prog? [clause "adult" [v "X"] (call "person" [v "X"])] ==
  some ⟨[.mk (predId "adult" 1) [.var 0] [.call 32898 [.const 32900, .var 0, .const person]]]⟩

-- Typing sugar in scope: q1 M X :- M |- (person X).
-- @tg: verifies:: [[openspec:query-codec#Match and typing sugar#Typing sugar in scope]] {level: unit}
#guard prog? [clause "q1" [v "M", v "X"] (call "|-" [v "M", ap "person" [v "X"]])] ==
  some ⟨[.mk (predId "q1" 2) [.var 0, .var 1]
    [.within (.var 0) [.call 32898 [.var 0, .var 1, .const person]]]]⟩

-- Wrong arity for a type
-- @tg: verifies:: [[openspec:query-codec#Match and typing sugar#Wrong arity for a type]] {level: unit}
#guard code [clause "p" [v "X", v "Y"] (call "person" [v "X", v "Y"])] == some .badArity

-- Unknown constant: status X active
#guard code [clause "p" [v "X"] (call "status" [v "X", c "active"])] == some .unknownName

-- Ambiguous name
#guard code [clause "p" [v "X"] (call "knows" [v "X", c "alice"])] == some .ambiguousName

-- Name from the library: in_team X :- meta.membership team42 X.
-- @tg: verifies:: [[openspec:query-codec#Name table#Name from the library]] {level: unit}
#guard prog? [clause "in_team" [v "X"] (call "meta.membership" [c "team42", v "X"])] ==
  some ⟨[.mk (predId "in_team" 1) [.var 0]
    [.match_ ⟨none, none, some (.const P.Membership), some (.const team42), some (.var 0), true, none⟩]]⟩

-- A new predicate name is created: p X :- reahc X Y.
-- @tg: verifies:: [[openspec:query-codec#Predicates are created on use#A new predicate name is created]] {level: unit}
#guard (norm [clause "p" [v "X"] (call "reahc" [v "X", v "Y"])]).toOption.map (·.2.1) ==
  some [.pred "p" 1, .pred "reahc" 2]

-- One predicate per name and arity
#guard predId "reach" 2 != predId "reach" 1

-- Explicit ids: metastrudel.ref names the element itself
#guard prog? [clause "p" [v "X"] (call "knows" [v "X", ap "metastrudel.ref" [.str "000000000000000000000000000111a2"]])] ==
  some ⟨[.mk (predId "p" 1) [.var 0] [.call (predId "knows" 2) [.var 0, .const ⟨0x111a2⟩]]]⟩
#guard code [clause "p" [v "X"] (call "knows" [v "X", ap "metastrudel.ref" [.str "111A2"]])] == some .badValue

/-! ## Clause heads -/

-- Type as a clause head; of as a clause head
-- @tg: verifies:: [[openspec:query-codec#Clause heads#Type as a clause head]] {level: unit}
#guard code [clause "person" [v "X"] (call "employee" [v "X"])] == some .headNotPredicate
-- @tg: verifies:: [[openspec:query-codec#Clause heads#of as a clause head]] {level: unit}
#guard code [clause "of" [v "S", v "X", c "person"] (call "employee" [v "X"])] == some .headNotPredicate

/-! ## Match sugar -/

-- Full element pattern is exact: el E H owns S O
#guard prog? [clause "p" [v "E"] (call "el" [v "E", v "H", c "owns", v "S", v "O"])] ==
  some ⟨[.mk (predId "p" 1) [.var 0]
    [.match_ ⟨some (.var 0), some (.var 1), some (.const owns), some (.var 2), some (.var 3), false, some .link⟩]]⟩
-- Wildcard slot: el E _ owns _ _
#guard prog? [clause "p" [v "E"] (call "el" [v "E", v "_", c "owns", v "_", v "_"])] ==
  some ⟨[.mk (predId "p" 1) [.var 0]
    [.match_ ⟨some (.var 0), none, some (.const owns), none, none, false, some .link⟩]]⟩
-- Link-type sugar matches subtypes
#guard prog? [clause "p" [v "M", v "X"] (call "part_of" [v "M", v "X"])] ==
  some ⟨[.mk (predId "p" 2) [.var 0, .var 1]
    [.match_ ⟨none, none, some (.const partOf), some (.var 0), some (.var 1), true, none⟩]]⟩
-- Both type slots in the explicit form: q.match E _ owns owns _ _ _
-- @tg: verifies:: [[openspec:query-codec#Match and typing sugar#Both type slots in the explicit form]] {level: unit}
#guard code [clause "p" [v "E"] (call "q.match" [v "E", v "_", c "owns", c "owns", v "_", v "_", v "_"])] ==
  some .badSlot
-- q.atom E H T has shape atom
#guard prog? [clause "p" [v "E"] (call "q.atom" [v "E", v "_", c "person"])] ==
  some ⟨[.mk (predId "p" 1) [.var 0] [.match_ ⟨some (.var 0), none, some (.const person), none, none, false, some .atom⟩]]⟩
-- a Value only in the object slot
#guard code [clause "p" [v "X"] (call "part_of" [.int 5, v "X"])] == some .badSlot
#guard (prog? [clause "p" [v "X"] (call "part_of" [v "X", .int 5])]).isSome
-- el with another arity
#guard code [clause "p" [v "E"] (call "el" [v "E", v "H"])] == some .badArity

/-! ## Goal sugar and calls -/

-- Fact written with true: p 1 :- true.  and  p 1.  give the same clause, no body
-- @tg: verifies:: [[openspec:query-codec#Goal sugar#Fact written with true]] {level: unit}
#guard prog? [clause "p" [.int 1] .true] == prog? [clause "p" [.int 1]]
#guard prog? [clause "p" [.int 1]] == some ⟨[.mk (predId "p" 1) [.val (.int 1)] []]⟩
-- Disjunction branches: p X :- (a X ; b X, c X).
#guard prog? [clause "p" [v "X"] (.disj (call "a" [v "X"]) (.conj [call "b" [v "X"], call "c" [v "X"]]))] ==
  some ⟨[.mk (predId "p" 1) [.var 0]
    [.or [.call (predId "a" 1) [.var 0]] [.call (predId "b" 1) [.var 0], .call (predId "c" 1) [.var 0]]]]⟩
-- Hypothetical clause: p X :- (q X :- r X) => s X.   (q:HypClause, no other q:Clause)
#guard prog? [clause "p" [v "X"] (.impl [.mk (ap "q" [v "X"]) (call "r" [v "X"])] (call "s" [v "X"]))] ==
  some ⟨[.mk (predId "p" 1) [.var 0]
    [.hyp [.mk (predId "q" 1) [.var 0] [.call (predId "r" 1) [.var 0]]] [.call (predId "s" 1) [.var 0]]]]⟩
-- Comparison is a builtin Call: N != ""
#guard prog? [clause "p" [v "N"] (.builtin "!=" [v "N", .str ""])] ==
  some ⟨[.mk (predId "p" 1) [.var 0] [.call 32904 [.var 0, .val (strV "")]]]⟩
-- a builtin with the wrong arity; an unshipped builtin
#guard code [clause "p" [v "N"] (.builtin "<" [v "N"])] == some .badArity
-- @tg: verifies:: [[openspec:query-codec#Unsupported constructs are rejected#Unknown builtin]] {level: unit}
#guard code [clause "p" [v "N"] (.builtin "std.length" [v "N", v "L"])] == some .unsupportedBuiltin
-- fail and cut
#guard prog? [clause "p" [] (.conj [.cut, .fail])] == some ⟨[.mk (predId "p" 0) [] [.call 32897 [], .call 32896 []]]⟩
-- q.call keeps a type as the predicate: q.call person X
#guard prog? [clause "p" [v "X"] (call "q.call" [c "person", v "X"])] ==
  some ⟨[.mk (predId "p" 1) [.var 0] [.call person [.var 0]]]⟩

/-! ## Terms -/

-- List terms: len [A, B] 2
#guard prog? [clause "p" [] (call "len" [ap "::" [v "A", ap "::" [v "B", c "[]"]], .int 2])] ==
  some ⟨[.mk (predId "p" 0) [] [.call (predId "len" 2)
    [.app 32916 [.var 0, .app 32916 [.var 1, .const 32915]], .val (.int 2)]]]⟩
-- function symbols are library q:Sym nodes
#guard prog? [clause "p" [ap "f" [v "X"]]] == some ⟨[.mk (predId "p" 1) [.app (symId "f") [.var 0]] []]⟩
#guard (norm [clause "p" [ap "f" [v "X"]]]).toOption.map (·.2.1) == some [.pred "p" 1, .sym "f"]
-- variable-headed terms and variable goals are unsupported
#guard code [clause "p" [v "X"] (call "q" [.app (v "F") [v "X"]])] == some .unsupportedConstruct
#guard code [clause "call_it" [v "G"] (.other (v "G"))] == some .unsupportedConstruct

/-! ## Values -/

def valOf (t : A) : Option Value :=
  match prog? [clause "p" [t]] with
  | some ⟨[.mk _ [.val x] []]⟩ => some x
  | _ => none

def valCode (t : A) : Option CodecErrorCode := code [clause "p" [t]]

-- Float is rejected; out-of-range Int
#guard valCode (.float 1.5) == some .floatNumber
#guard valCode (.int 9223372036854775808) == some .badValue
#guard valOf (.int 9223372036854775807) == some (.int 9223372036854775807)
-- Negative Int in tagged form
#guard valOf (ap "metastrudel.int" [.str "-5"]) == some (.int (-5))
#guard valCode (ap "metastrudel.int" [.str "05"]) == some .badValue
-- Bool payload
-- @tg: verifies:: [[openspec:query-codec#Int and Bool payloads#Bool payload]] {level: unit}
#guard valOf (ap "metastrudel.bool" [.str "true"]) == some (.bool true)
#guard valCode (ap "metastrudel.bool" [.str "yes"]) == some .badValue
-- Dec is normalised; a leading zero is rejected
#guard valOf (ap "metastrudel.dec" [.str "1.50"]) == some (.dec 15 1)
#guard valOf (ap "metastrudel.dec" [.str "1.5"]) == valOf (ap "metastrudel.dec" [.str "1.50"])
#guard valOf (ap "metastrudel.dec" [.str "-0.25"]) == some (.dec (-25) 2)
#guard valOf (ap "metastrudel.dec" [.str "0.0"]) == some (.dec 0 0)
-- @tg: verifies:: [[openspec:query-codec#Dec payload#Dec with a leading zero is rejected]] {level: unit}
#guard valCode (ap "metastrudel.dec" [.str "01.5"]) == some .badValue
#guard valCode (ap "metastrudel.dec" [.str "1."]) == some .badValue
-- Bytes are lowercase hex
-- @tg: verifies:: [[openspec:query-codec#Bytes and Iri payloads#Bytes are lowercase hex]] {level: unit}
#guard valOf (ap "metastrudel.bytes" [.str "00ff"]) == some (.bytes [0x00, 0xff])
#guard valCode (ap "metastrudel.bytes" [.str "00FF"]) == some .badValue
#guard valOf (ap "metastrudel.bytes" [.str ""]) == some (.bytes [])
-- Empty Iri is rejected
-- @tg: verifies:: [[openspec:query-codec#Bytes and Iri payloads#Empty Iri is rejected]] {level: unit}
#guard valCode (ap "metastrudel.iri" [.str ""]) == some .badValue
#guard valOf (ap "metastrudel.iri" [.str "http://x"]) == some (Value.iriOf "http://x")
-- Time payload, native and in Str
#guard valOf (ap "metastrudel.time" [.int 1735689600000000]) == some (.time 1735689600000000)
#guard valOf (ap "metastrudel.time" [.str "-1"]) == some (.time (-1))
#guard valOf (ap "metastrudel.duration" [.int 5]) == some (.duration 5)
-- an unknown tag, a wrong payload kind
#guard valCode (ap "metastrudel.float" [.str "1"]) == some .badValue
#guard valCode (ap "metastrudel.int" [.int 5]) == some .badValue

/-! ## Alpha-normal form and hints -/

-- Renaming variables keeps the id
-- @tg: verifies:: [[openspec:query-codec#Alpha-normal form#Renaming variables keeps the id]] {level: unit}
#guard prog? [clause "owners" [v "Y"] (.conj [call "owns" [v "F"], call "owner" [v "F", v "Y"]])] ==
  prog? ownersSrc
-- Binders are numbered where they stand: p X :- pi y\ q X y.
#guard prog? [clause "p" [v "X"] (.pi "y" (call "q" [v "X", c "y"]))] ==
  some ⟨[.mk (predId "p" 1) [.var 0] [.pi 1 [.call (predId "q" 2) [.var 0, .var 1]]]]⟩
-- the surface order of G <= H does not change the numbering (head, then assumed clauses, then body)
#guard prog? [clause "p" [] (.impl [.mk (ap "q" [v "B"]) .true] (call "r" [v "A", v "B"]))] ==
  some ⟨[.mk (predId "p" 0) [] [.hyp [.mk (predId "q" 1) [.var 0] []] [.call (predId "r" 2) [.var 1, .var 0]]]]⟩
-- each _ is a fresh variable outside a Match slot
#guard prog? [clause "p" [v "_", v "_"]] == some ⟨[.mk (predId "p" 2) [.var 0, .var 1] []]⟩
-- Parse returns one hint per clause: p X :- q X Y.  p Z :- r Z.
#guard (norm [clause "p" [v "X"] (call "q" [v "X", v "Y"]), clause "p" [v "Z"] (call "r" [v "Z"])]).toOption.map
  (·.2.2) == some ["X Y", "Z"]
-- lambda binders
#guard prog? [clause "p" [.lam "x" (ap "f" [c "x", v "Y"])]] ==
  some ⟨[.mk (predId "p" 1) [.lam 0 (.app (symId "f") [.var 0, .var 1])] []]⟩

/-! ## Ad-hoc goals -/

-- Goal with two variables: owns E, owner E X  →  head q.answer E X
#guard (normalize blake3 names lib (adHocProgram (.conj [call "owns" [v "E"], call "owner" [v "E", v "X"]]))).toOption.map
  (·.1) == some ⟨[.mk answer [.var 0, .var 1]
    [.call 32898 [.const 32900, .var 0, .const owns], .call (predId "owner" 2) [.var 0, .var 1]]]⟩
-- q.answer is a head only for a single clause
#guard code [clause "q.answer" [v "X"] (call "a" [v "X"]), clause "b" [v "X"]] == some .headNotPredicate
-- q.answer is never a body Call
#guard code [clause "p" [v "X"] (call "q.answer" [v "X"])] == some .unsupportedConstruct

/-! ## Unsupported constructs -/

-- Mode and type declarations (the Host view of `pred …` and `type …`)
#guard (match normalize blake3 names lib { prog [clause "p" []] with kinds := #[("node", 0)] } with
  | .error e => e.code == .unsupportedConstruct | .ok _ => false)
-- a named clause
#guard code [{ clause "p" [] with name? := some "c1" }] == some .unsupportedConstruct
-- errors carry the clause position
#guard (match norm [clause "p" [v "X"] (call "status" [v "X", c "active"]) 7] with
  | .error e => e.at_ == .pos 7 0 | .ok _ => false)

/-! ## Normalised programs round-trip through the codec -/

#guard (norm ownersSrc).toOption.all fun (q, ls, _) =>
  (decode blake3 lib (rootId blake3 lib q) ((encode blake3 lib q ls).map toElement)).toOption == some q

-- shipped names are distinct
#guard (shippedNames.map (·.1)).eraseDups.length == shippedNames.length
#guard List.lookup "meta.link_type" shippedNames == some P.LinkType
#guard List.lookup "q.Match" shippedNames == some Q.Match
#guard List.lookup "q.clause" shippedNames == some Q.clause

/-! ## Bound names shadow reserved spellings (`encode_alpha`)

A binder named like a reserved goal form is a variable, so renaming it changes
nothing. Before the fix each pair normalised differently. -/

-- p A B C :- pi el\ el A B C.   ~   p A B C :- pi x\ x A B C.
#guard code [clause "p" [v "A", v "B", v "C"] (.pi "el" (call "el" [v "A", v "B", v "C"]))] ==
  some .unsupportedConstruct
#guard code [clause "p" [v "A", v "B", v "C"] (.pi "x" (call "x" [v "A", v "B", v "C"]))] ==
  some .unsupportedConstruct
-- p M :- M |- (pi true\ true).   ~   p M :- M |- (pi y\ y).
#guard code [clause "p" [v "M"] (call "|-" [v "M", ap "pi" [.lam "true" (c "true")]])] ==
  some .unsupportedConstruct
#guard code [clause "p" [v "M"] (call "|-" [v "M", ap "pi" [.lam "y" (c "y")]])] ==
  some .unsupportedConstruct
#guard (norm [clause "p" [v "M"] (call "|-" [v "M", ap "pi" [.lam "true" (c "true")]])] matches
  .error ⟨_, _, "a goal headed by a bound variable"⟩)

end Metastrudel.Query.NormalizeTests
