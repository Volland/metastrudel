import Metastrudel.Surface
import Metastrudel.NormalizeTests

/-!
# Surface checks

The parser is not verified, so these `#guard`s test it (task 4.1): scenarios
that need real text, and `parse ∘ print` over a corpus, which must normalise
back to the same program.
-/
namespace Metastrudel.Query.SurfaceTests

open NormalizeTests (names)
open Examples (lib owns)

def pn (t : String) := parseNormalize blake3 names lib t

def codeOf (t : String) : Option CodecErrorCode :=
  match pn t with
  | .error e => some e.code
  | .ok _ => none

def posOf (t : String) : Option ErrorAt :=
  match pn t with
  | .error e => some e.at_
  | .ok _ => none

/-! ## Scenarios that need text -/

-- Parse returns one hint per clause
-- @tg: verifies:: [[openspec:query-codec#Variable name hints#Parse returns one hint per clause]] {level: unit}
#guard (pn "p X :- q X Y. p Z :- r Z.").toOption.map (·.2.2) == some ["X Y", "Z"]

-- Mode declaration; type declaration: unsupported-construct at the declaration
-- @tg: verifies:: [[openspec:query-codec#Unsupported constructs are rejected#Mode declaration]] {level: unit}
#guard codeOf "pred reach i:node, o:node.\nreach X Y :- edge X Y." == some .unsupportedConstruct &&
  posOf "pred reach i:node, o:node.\nreach X Y :- edge X Y." == some (.pos 1 0)
-- @tg: verifies:: [[openspec:query-codec#Unsupported constructs are rejected#Type declaration]] {level: unit}
#guard codeOf "p X.\ntype node type." == some .unsupportedConstruct &&
  posOf "p X.\ntype node type." == some (.pos 2 0)
-- @tg: verifies:: [[openspec:query-codec#Unsupported constructs are rejected#Variable goal]] {level: unit}
#guard codeOf "call_it G :- G." == some .unsupportedConstruct
-- clause names, accumulate, spills
#guard codeOf ":name \"c1\" p 1." == some .unsupportedConstruct
#guard codeOf "accumulate lib.\np 1." == some .unsupportedConstruct
#guard codeOf "p X :- q {r X}." == some .unsupportedConstruct

-- Float is rejected, at the clause's position
-- @tg: verifies:: [[openspec:query-codec#Value syntax#Float is rejected]] {level: unit}
#guard codeOf "p 1.\nprice X 1.5." == some .floatNumber && posOf "p 1.\nprice X 1.5." == some (.pos 2 0)
-- @tg: verifies:: [[openspec:query-codec#Value syntax#Out-of-range Int]] {level: unit}
#guard codeOf "age X 9223372036854775808." == some .badValue

-- a syntax error is parse-error with its position
#guard codeOf "p (" == some .parseError

-- bracket nesting past maxDepth is refused before the Host parser runs
#guard codeOf ("p " ++ String.ofList (List.replicate 4097 '(') ++ "1" ++
  String.ofList (List.replicate 4097 ')') ++ ".") == some .tooLarge
#guard (pn ("p " ++ String.ofList (List.replicate 50 '(') ++ "1" ++ String.ofList (List.replicate 50 ')') ++ ".")).toOption.isSome
-- brackets inside strings and comments do not count
#guard (bracketScan "p \"((((\" % ((((\n." 2).isNone && (bracketScan "p (((x)))." 2).isSome

-- Ad-hoc goal with two variables
-- @tg: verifies:: [[openspec:query-codec#Ad-hoc goals#Goal with two variables]] {level: unit}
#guard (pn "?- owns E, owner E X.").toOption.map (·.1) ==
  some ⟨[.mk answer [.var 0, .var 1]
    [.call 32898 [.const 32900, .var 0, .const owns], .call (localId blake3 lib (.pred "owner" 2)) [.var 0, .var 1]]]⟩

/-! ## The DSL operators `|-`, `!=` and `\+` -/

def hasWithin : Goal → Bool
  | .within _ _ => true
  | _ => false

def hasNot : Goal → Bool
  | .not _ => true
  | _ => false

def bodyHas (f : Goal → Bool) (p : Program × List Local × Hints) : Bool :=
  p.1.clauses.all fun | .mk _ _ b => b.any f

-- `M |- G` is a scoped goal whose body resolves the typing sugar in scope M
#guard (pn "p M X :- M |- person X.").toOption.map
  (bodyHas hasWithin) == some true
-- `!=` is the shipped builtin, `\+ G` is negation
#guard (pn "p N :- label N, N != \"\".").toOption.isSome
#guard (pn "p X :- person X, \\+ owner X _.").toOption.map
  (bodyHas hasNot) == some true
-- the scope of `|-` is a slot, not a compound term
#guard codeOf "p X :- (f X) |- person X." == some .badSlot

/-! ## Printing parses back

For each text, the printed surface AST parses and normalises to the same program. -/

def corpus : List String :=
  ["owners X :- owns E, owner E X.", "p X :- pi y\\ q X y.", "len [A, B] 2.",
   "p X :- (q X :- r X) => s X.", "p X :- X =< 3, X >= 1, X is 2 + 1.", "p X :- (a X ; b X, c X).",
   "p X :- not (part_of X _).", "p E :- el E _ owns _ _.", "p 1 :- true.", "p :- !, fail.",
   "f (g X) [] \"s\" (metastrudel.dec \"1.5\").", "p (x\\ f x Y).", "?- owns E, owner E X.",
   "?- p.", "p X :- sigma Y\\ q X Y.", "p X Y :- q.call person X, q.match X _ _ part_of Y _ _.",
   "p M X :- M |- person X.", "p N :- label N, N != \"\".", "p X :- person X, \\+ owner X _.",
   "p M X :- M |- (person X, owner X _)."]

def roundTrips (t : String) : Bool :=
  match parse t with
  | .ok a =>
    match normalize blake3 names lib a, parse (print a) with
    | .ok r, .ok a' => match normalize blake3 names lib a' with
      | .ok r' => r.1 == r'.1 && r.2.1 == r'.2.1
      | .error _ => false
    | _, _ => false
  | .error _ => false

#guard corpus.all roundTrips
-- an ad-hoc goal prints as a query
#guard (parse "?- owns E, owner E X.").toOption.map print == some "?- owns E, owner E X."

end Metastrudel.Query.SurfaceTests
