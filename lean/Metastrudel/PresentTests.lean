import Metastrudel.SurfaceTests

/-!
# Presentation checks

`#guard`s for the printing scenarios of task 3.5, and the round trip of task
4.1: for every text of a corpus, the program it normalises to is presented,
printed, parsed and normalised again, with and without hints, and must give
the same program and locals.
-/
namespace Metastrudel.Query.PresentTests

open NormalizeTests (names person)
open SurfaceTests (pn corpus)
open Examples (lib owns)

/-- The text of a stored program, with its hints or without. -/
def shown (t : String) (useHints : Bool := true) : Option String :=
  match pn t with
  | .ok (q, ls, hs) => some (presentText blake3 names lib ls (if useHints then hs.map some else []) q)
  | .error _ => none

/-- Present, print, parse and normalise give the program and locals back. -/
def survives (useHints : Bool) (q : Program) (ls : List Local) (hs : Hints) : Bool :=
  match parseNormalize blake3 names lib (presentText blake3 names lib ls (if useHints then hs.map some else []) q) with
  | .ok (q', ls', _) => q' == q && ls' == ls
  | .error _ => false

def roundTrips (t : String) : Bool :=
  match pn t with
  | .ok (q, ls, hs) => presentError blake3 names lib ls q == none && survives true q ls hs && survives false q ls hs
  | .error _ => false

/-- The corpus of `SurfaceTests` and the printing scenarios. -/
def texts : List String :=
  corpus ++
  ["p X :- person X, \\+ owner_of X _.", "delta X (metastrudel.int \"-5\").",
   "q (metastrudel.dec \"-0.050\") (metastrudel.bytes \"0aff\") (metastrudel.bool \"true\") (metastrudel.time \"-3\") (metastrudel.duration 7) (metastrudel.iri \"http://x\").",
   "p X :- q.call person X.", "p :- q.call (metastrudel.ref \"000000000000000000000000000111d1\") 1.",
   "p X :- el X _ owns _ _, q.atom X _ _, el X _ _, q.match X _ _ person _ _ q.atom.",
   "p X :- q.match X _ owner_of _ _ _ _, q.match X team42 _ _ _ _ _.", "?- team42 = X.",
   "p X :- q.call name X.", "p X :- q.call true X, q.call el X.", "r :- (q.call fail 1 :- true) => s.",
   "p X :- pi x\\ pi y\\ (q x :- r y) => s X x.", "p (x\\ y\\ g y x).", "p A B C :- q C B A."]

-- @tg: verifies:: [[openspec:query-codec#Surface round trip#Text survives a round trip]] {level: unit}
#guard texts.all roundTrips

-- @tg: verifies:: [[openspec:query-codec#Canonical printing#Sugar is not printed back]] {level: unit}
#guard shown "p X :- \\+ owner_of X _." false == some "p X0 :- not (owner_of X0 _).\n"
-- typing sugar is never printed back: `of q.here X person`
#guard shown "adult X :- person X." == some "adult X :- of q.here X person.\n"

-- @tg: verifies:: [[openspec:query-codec#Canonical printing#Call of a type prints explicitly]] {level: unit}
#guard shown "p X :- q.call person X." false == some "p X0 :- q.call person X0.\n"

-- @tg: verifies:: [[openspec:query-codec#Canonical printing#Unnamed predicate prints in explicit form]] {level: unit}
#guard shown "p :- q.call (metastrudel.ref \"000000000000000000000000000111d1\") 1." ==
  some "p :- q.call (metastrudel.ref \"000000000000000000000000000111d1\") 1.\n"

-- @tg: verifies:: [[openspec:query-codec#Name resolution#Printing falls back to an explicit id]] {level: unit}
/-- `p X :- X = bob` with bob (id 70999) not in the name table. -/
def bobQ : Program := ⟨[.mk (localId blake3 lib (.pred "p" 1)) [.var 0] [.call 32903 [.var 0, .const 70999]]]⟩
#guard presentText blake3 names lib [.pred "p" 1] [] bobQ ==
  "p X0 :- X0 = metastrudel.ref \"00000000000000000000000000011557\".\n"
#guard (parseNormalize blake3 names lib (presentText blake3 names lib [.pred "p" 1] [] bobQ)).toOption.map (·.1) ==
  some bobQ

-- @tg: verifies:: [[openspec:query-codec#Surface round trip#Printing without hints]] {level: unit}
#guard shown "len [A, B] 2." false == some "len [X0, X1] 2.\n"

-- @tg: verifies:: [[openspec:query-codec#Variable name hints#Hints restore names]] {level: unit}
#guard shown "owners X :- owns E, owner E X." == some "owners X :- of q.here E owns, owner E X.\n"
-- a hint with `_` (an anonymous variable) is not usable
#guard shown "p X :- q X _." == some "p X0 :- q X0 X1.\n"
-- a hint that clashes with a constant of the clause is not usable: `pi owns\ …`
#guard (pn "p :- pi y\\ q y owns.").toOption.map (fun (q, ls, _) =>
  presentText blake3 names lib ls [some "owns"] q) == some "p :- pi X0\\ q X0 owns.\n"

-- @tg: verifies:: [[openspec:query-codec#Int and Bool payloads#Negative Int prints in tagged form]] {level: unit}
#guard shown "delta X (metastrudel.int \"-5\")." == some "delta X (metastrudel.int \"-5\").\n"
-- canonical Value forms: Dec normalised, Time negative as Str, Duration native
#guard shown "q (metastrudel.dec \"1.50\") (metastrudel.time \"-3\") (metastrudel.duration 7)." ==
  some "q (metastrudel.dec \"1.5\") (metastrudel.time \"-3\") (metastrudel.duration 7).\n"

-- @tg: verifies:: [[openspec:query-codec#Dec payload#Dec is normalised]] {level: unit}
#guard NormalizeTests.valOf (NormalizeTests.ap "metastrudel.dec" [.str "1.50"]) == some (.dec 15 1) &&
  shown "price X (metastrudel.dec \"1.50\")." == some "price X (metastrudel.dec \"1.5\").\n"
-- @tg: verifies:: [[openspec:query-codec#Time and Duration payloads#Time payload]] {level: unit}
#guard NormalizeTests.valOf (NormalizeTests.ap "metastrudel.time" [.int 1735689600000000]) == some (.time 1735689600000000) &&
  NormalizeTests.valOf (NormalizeTests.ap "metastrudel.time" [.str "-1"]) == some (.time (-1)) &&
  shown "at X (metastrudel.time 1735689600000000)." == some "at X (metastrudel.time 1735689600000000).\n" &&
  shown "at X (metastrudel.time \"-1\")." == some "at X (metastrudel.time \"-1\").\n"

-- a library predicate the parser reads as a builtin is written with q.call
#guard shown "p X :- q.call name X." == some "p X :- q.call name X.\n"

-- an ad-hoc goal prints as a query
#guard shown "?- team42 = X." == some "?- team42 = X."
-- @tg: verifies:: [[openspec:query-codec#Ad-hoc goals#Ad-hoc goal prints as a query]] {level: unit}
#guard match pn "?- owns E, owner E X." with
  | .ok (q, ls, _) =>
    let t := presentText blake3 names lib ls [] q
    t == "?- of q.here X0 owns, owner X0 X1." && (pn t).toOption.map (·.1) == some q
  | .error _ => false

/-! ## Generated programs

A linear congruential generator draws surface programs from a small grammar;
those that normalise are the generated normal programs, and each must survive
the text round trip with and without hints. -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A choice below `n` and the next seed. -/
def pick (s n : Nat) : Nat × Nat := let s' := lcg s; ((s' / 65536) % n, s')

abbrev GA := Elpi.Host.Ast.Term
abbrev GG := Elpi.Host.Ast.Goal

partial def genTerm (bs : List String) : Nat → Nat → GA × Nat
  | 0, s =>
    let (k, s) := pick s 6
    match k with
    | 0 => (.var "A", s) | 1 => (.var "B", s) | 2 => (.const "team42", s)
    | 3 => (.int 7, s) | 4 => (.str "s", s)
    | _ => (match bs with | b :: _ => .var b | [] => .var "C", s)
  | d + 1, s =>
    let (k, s) := pick s 4
    match k with
    | 0 =>
      let (a, s) := genTerm bs d s
      let (b, s) := genTerm bs d s
      (.app (.const "f") [a, b], s)
    | 1 => let (a, s) := genTerm ("y" :: bs) d s; (.lam "y" a, s)
    | _ => genTerm bs 0 s

def slotVar (s : Nat) : GA × Nat :=
  let (k, s) := pick s 4
  (match k with | 0 => .var "A" | 1 => .var "B" | 2 => .var "_" | _ => .const "team42", s)

partial def genGoal (bs : List String) : Nat → Nat → GG × Nat
  | 0, s =>
    let (k, s) := pick s 7
    match k with
    | 0 => let (a, s) := genTerm bs 1 s; (.call "q" [a], s)
    | 1 => let (a, s) := slotVar s; (.call "person" [a], s)
    | 2 => let (a, s) := slotVar s; let (b, s) := slotVar s; (.call "owner_of" [a, b], s)
    | 3 => let (a, s) := genTerm bs 0 s; let (b, s) := genTerm bs 0 s; (.builtin "=" [a, b], s)
    | 4 => let (a, s) := genTerm bs 0 s; (.builtin "!=" [a, .int 1], s)
    | 5 => let (a, s) := slotVar s; let (b, s) := slotVar s; (.call "el" [a, .var "_", .const "owns", b, .var "_"], s)
    | _ => (.cut, s)
  | d + 1, s =>
    let (k, s) := pick s 7
    match k with
    | 0 => let (a, s) := genGoal bs d s; let (b, s) := genGoal bs d s; (.conj [a, b], s)
    | 1 => let (a, s) := genGoal bs d s; let (b, s) := genGoal bs d s; (.disj a b, s)
    | 2 => let (a, s) := genGoal bs d s; (.not a, s)
    | 3 => let (a, s) := genGoal ("x" :: bs) d s; (.pi "x" a, s)
    | 4 => let (a, s) := genGoal bs d s; (.call "|-" [.var "M", goalTerm a], s)
    | 5 => let (a, s) := genGoal bs d s; (.impl [.mk (.app (.const "h") [.var "A"]) .true] a, s)
    | _ => genGoal bs 0 s

def genProgram (seed : Nat) : Elpi.Host.Ast.Program :=
  let (n, s) := pick seed 2
  let (cs, _) := (List.range (n + 1)).foldl (fun (acc, s) (_ : Nat) =>
    let (b, s) := genGoal [] 3 s
    let (a, s) := genTerm [] 1 s
    (acc ++ [({ pred := "p", head := .app (.const "p") [.var "A", a], body := b, pos := {} } : Elpi.Host.Ast.Clause)], s))
    ([], s)
  { clauses := cs.toArray }

def generated : List (Program × List Local × Hints) :=
  (List.range 300).filterMap fun i => (normalize blake3 names lib (genProgram (i + 1))).toOption

-- at least half of the drawn programs are normal programs
#guard generated.length ≥ 150
-- @tg: verifies:: [[openspec:query-codec#Parsing through Elpi.Host only]] {level: unit}
#guard generated.all fun (q, ls, hs) =>
  presentError blake3 names lib ls q == none && survives true q ls hs && survives false q ls hs

/-! ## Programs with no surface spelling -/

-- a library predicate whose name the name table shadows
-- @tg: verifies:: [[openspec:query-codec#Surface round trip#Shadowed library name]] {level: unit}
#guard (presentError blake3 names lib [.pred "owns" 1]
  ⟨[.mk (localId blake3 lib (.pred "owns" 1)) [.var 0] []]⟩).map (·.code) == some .ambiguousName
-- a function symbol nothing names
#guard (presentError blake3 names lib [.pred "p" 1]
  ⟨[.mk (localId blake3 lib (.pred "p" 1)) [.app 70999 [.var 0]] []]⟩).map (·.code) == some .unknownName
-- a binder index used outside its binder
#guard (presentError blake3 names lib [.pred "p" 1, .pred "q" 1]
  ⟨[.mk (localId blake3 lib (.pred "p" 1)) [.var 0]
     [.pi 1 [.call (localId blake3 lib (.pred "q" 1)) [.var 1]], .call (localId blake3 lib (.pred "q" 1)) [.var 1]]]⟩).map
  (·.code) == some .nonCanonical

/-! ## Regressions -/

-- a binder's fallback name must stay fresh even when the name table holds
-- `X_0`, `X__0`, …: `p (X0\ X0 X0)` with `X0` a library function symbol
-- once printed the binder as `X0`, capturing the symbol
#guard
  let ls : List Local := [.pred "p" 1, .sym "X0"]
  let q : Program := ⟨[.mk (localId blake3 lib (.pred "p" 1))
    [.lam 0 (.app (localId blake3 lib (.sym "X0")) [.var 0])] []]⟩
  let N : NameTable := [("X_0", 5, 5), ("X__0", 5, 5)]
  q.isNormal && isEncodable blake3 lib ls q && isLocalsOk blake3 lib ls q &&
    presentError blake3 N lib ls q == none &&
    match normalize blake3 N lib (present blake3 N lib ls [none] q) with
    | .ok (q', ls', _) => q' == q && ls' == ls
    | .error _ => false

-- a program with no clause is `Good` but has no spelling `normalize` accepts
#guard (presentError blake3 names lib [] ⟨[]⟩).map (·.code) == some .notAProgram

end Metastrudel.Query.PresentTests
