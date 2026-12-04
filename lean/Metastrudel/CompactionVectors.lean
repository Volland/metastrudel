import Metastrudel.Vectors

/-!
# Format 3 vectors: compaction and reopen (task 3.2 of `add-persistent-stores`)

One vector per scenario of the ADDED and MODIFIED `store` requirements that a
sequence of commits, `compact` and `reopen` steps, scans, lookups and history
entries can express (design D9). `metastrudel-ref gen` writes each to
`testvectors/v3/store/<requirement>/<scenario>.json`. Scenarios about open
views, races, atomicity, faults and the suite itself are integration tests.

Times are small integers: `t1` is `1`, and so on. Each GIVEN sequence replays
from the prelude, so every graph is reachable.
-/
namespace Metastrudel.CompactionVectors
open Metastrudel.Sc Metastrudel.Js Metastrudel.Vectors

def carol := 70040
def dave := 70041
def team43 := 70042
def filler := 70043
def xAtom := 70044
def nameLink := 70010

/-- Person, name and the Contexts team42 and team43. -/
def schemaD : Delta := [atom person 1 2, atom name 1 7, atom team42 1 10, atom team43 1 10]

/-- alice and bob asserted at t1, alice retracted at t3, carol asserted at t5. -/
def s0 : List ReqStep :=
  [.commit (schemaD ++ [atom alice 1 person, atom bob 1 person]) 1, .commit [retract alice] 3,
   .commit [atom carol 1 person] 5]

def compactAt (h : Int) : ReqStep := .maint (.compact h)
def reopen : ReqStep := .maint .reopen

/-- A format 3 vector; `history` entries run after the last step. -/
def v3 (req scen : String) (steps : List ReqStep) (scans : List ScanSpec := []) (lookups : List LookupSpec := [])
    (history : List HistoryQ := []) : Named :=
  let commits := steps.filterMap fun | .commit d t => some (d, t) | .maint _ => none
  let queries := if history.isEmpty then [] else List.replicate (steps.length - 1) ({} : CommitQ) ++ [{ history := history : CommitQ }]
  ⟨"store", req, scen, { format := 3, commits, steps, scans, lookups, queries }⟩

def lookAlice (n : String) (tx : Int) (valid : Option Int := none) : LookupSpec := lookAt n (some tx) valid alice

def hq (name : String) (lo hi : Int) : HistoryQ := { name := name, lo := lo, hi := hi }

def sec (n : Int) : Int := n * 1000000
def retainAt (now : Int) (keepFor : Option Int := none) (keepCommits : Option Nat := none) : ReqStep :=
  .maint (.retain ⟨keepFor, keepCommits, Retention.keepAll.maxSkew⟩ now)

/-- Retention vectors (task 3.4): `persistence` scenarios a `retain` step expresses. -/
def retention : List Named :=
  let p := "persistence"
  let rt (scen : String) (steps : List ReqStep) (lookups : List LookupSpec := []) : Named :=
    { v3 "Retention target" scen steps [] lookups with capability := p }
  [rt "Duration rule"
      [.commit (schemaD ++ [atom alice 1 person]) (sec 10), .commit [retract alice, atom bob 1 person] (sec 50),
       .commit [retract bob] (sec 100), retainAt (sec 105) (keepFor := sec 30)]
      [lookAlice "alice-10s" (sec 10), lookAt "bob-70s" (some (sec 70)) none bob],
   rt "Commit-count rule"
      [.commit (schemaD ++ [atom alice 1 person]) 1, .commit [atom bob 1 person] 2, .commit [retract alice] 3,
       .commit [atom carol 1 person] 4, .commit [atom dave 1 person] 5, retainAt 6 (keepCommits := some 2)]
      [lookAlice "alice-t2" 2, lookAt "carol-t4" (some 4) none carol],
   rt "Both rules keep the longer history"
      [.commit (schemaD ++ [atom alice 1 person]) (sec 10), .commit [atom bob 1 person] (sec 50),
       .commit [atom carol 1 person] (sec 100), retainAt (sec 105) (keepFor := sec 30) (keepCommits := some 2)],
   rt "Target never passes the last commit"
      [.commit (schemaD ++ [atom alice 1 person]) (sec 10), .commit [atom bob 1 person] (sec 100),
       retainAt (sec 500) (keepCommits := some 1)],
   rt "Clock jump does not move the duration target"
      [.commit (schemaD ++ [atom alice 1 person]) (sec 10), .commit [retract alice] (sec 80),
       .commit [atom bob 1 person] (sec 100), retainAt (sec 105) (keepFor := sec 30),
       retainAt (sec 1000) (keepFor := sec 30)]
      [lookAlice "alice-70s" (sec 70)],
   { v3 "Clock far ahead skips the run" "Clock far ahead skips the run"
      [.commit (schemaD ++ [atom alice 1 person]) (sec 10), .commit [retract alice] (sec 50),
       .commit [atom bob 1 person] (sec 100), retainAt (sec 100 + sec 7200) (keepFor := sec 30)]
      [] [lookAlice "alice-10s" (sec 10)] with capability := p }]

def all : List Named := retention ++ [
  -- Compaction horizon
  v3 "Compaction horizon" "Future horizon is refused" (s0 ++ [compactAt 6]) [] [lookAlice "alice-t2" 2],
  v3 "Compaction horizon" "Horizon never decreases" (s0 ++ [compactAt 4, compactAt 2]),
  -- Compaction removes closed history
  v3 "Compaction removes closed history" "Retracted history below the horizon is removed" (s0 ++ [compactAt 4])
    [] [lookAlice "alice-t2" 2],
  v3 "Compaction removes closed history" "Versions closed after the horizon are kept" (s0 ++ [compactAt 3])
    [] [lookAlice "alice-t2" 2, lookAlice "alice-t3" 3],
  v3 "Compaction removes closed history" "Live versions are never removed" (s0 ++ [compactAt 5])
    [] [lookAt "bob-now" none none bob],
  v3 "Compaction removes closed history" "Compaction keeps the last commit time"
    [.commit (schemaD ++ [atom alice 1 person]) 1, .commit [retract alice] 5, compactAt 5,
     .commit [] 2, .commit [atom bob 1 person] 2],
  -- Views are bounded by the compaction horizon
  v3 "Views are bounded by the compaction horizon" "Transaction-time view below the horizon is refused"
    (s0 ++ [compactAt 3]) [] [lookAlice "alice-t2" 2],
  v3 "Views are bounded by the compaction horizon" "Bitemporal view below the horizon is refused"
    (s0 ++ [compactAt 3]) [scanAt "all-t2-valid-0" (some 2) (some 0) {}] [lookAlice "alice-t2-valid-0" 2 (some 0)],
  v3 "Views are bounded by the compaction horizon" "View at the horizon opens"
    (s0 ++ [compactAt 3]) [] [lookAt "bob-t3" (some 3) none bob, lookAlice "alice-t3" 3],
  -- Compaction preserves views at or above the horizon
  v3 "Compaction preserves views at or above the horizon" "Views after the horizon are unchanged"
    (s0 ++ [.commit [retract bob] 6, compactAt 3])
    [scanAt "all-t3" (some 3) none {}, scanAt "all-t5" (some 5) none {}, scanAt "all-t6" (some 6) none {},
     scanAt "persons-t5" (some 5) none { type := some (.exact ⟨person⟩) },
     scanAt "atoms-t3-valid-0" (some 3) (some 0) { shape := some .atom }],
  -- Compaction is idempotent
  v3 "Compaction is idempotent" "Second compaction removes nothing" (s0 ++ [compactAt 3, compactAt 3])
    [scanAt "all-t3" (some 3) none {}, scanAt "all-now" none none {}],
  -- Compaction keeps the graph well-formed
  v3 "Compaction keeps the graph well-formed" "Retained links keep their endpoints"
    [.commit (schemaD ++ [atom alice 1 person]) 1, .commit [link nameLink 1 name alice (.val (.ofString "Alice"))] 2,
     .commit [retract alice] 4, compactAt 3]
    [scanAt "alice-and-links-t3" (some 3) none { subject := some ⟨alice⟩ }] [lookAlice "alice-t3" 3],
  v3 "Compaction keeps the graph well-formed" "Removal follows the cascade"
    [.commit (schemaD ++ [atom alice 1 person]) 1, .commit [link nameLink 1 name alice (.val (.ofString "Alice"))] 2,
     .commit [retract alice] 4, .commit [atom carol 1 person] 5, compactAt 5]
    [scanAt "all-t5" (some 5) none {}],
  -- Commits after compaction
  v3 "Commits after compaction" "Accepted delta is accepted after compaction"
    (s0 ++ [compactAt 5, .commit [atom dave 1 person] 6]),
  v3 "Commits after compaction" "Removed id is forgotten"
    [.commit (schemaD ++ [atom xAtom team42 person]) 1, .commit [retract xAtom] 2, .commit [atom filler 1 person] 3,
     .commit [atom xAtom team43 person] 4, compactAt 3, .commit [atom xAtom team43 person] 4]
    [] [lookAt "x-now" none none xAtom],
  v3 "Commits after compaction" "Key marks unfreeze when every instance is removed"
    [.commit (schemaD ++ moneySchema ++ money5) 1, .commit [.retract (moneyId shop 5)] 2,
     .commit [atom filler 1 person] 3, .commit [retract 70101] 4, compactAt 3, .commit [retract 70101] 4],
  -- Transaction time (MODIFIED)
  v3 "Transaction time" "Clock steps back" [.commit schemaD 5, .commit [atom bob 1 person] 2],
  v3 "Transaction time" "Clock steps back after reopen" [.commit schemaD 5, reopen, .commit [atom bob 1 person] 2],
  -- Retraction never deletes (MODIFIED)
  v3 "Retraction never deletes" "Retracted element in history" s0 [] [lookAlice "alice-t2" 2, lookAt "alice-now" none none alice],
  v3 "Retraction never deletes" "Retracted element survives until compaction passes it" (s0 ++ [compactAt 2])
    [] [lookAlice "alice-t2" 2],
  -- History scans below the horizon (add-query-engine), now that a store can compact
  v3 "History scans below the horizon" "Range below the horizon" (s0 ++ [compactAt 3]) [] []
    [hq "t2-t5" 2 5, hq "t3-t6" 3 6]]

end Metastrudel.CompactionVectors
