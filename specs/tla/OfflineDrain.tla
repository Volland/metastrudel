------------------------- MODULE OfflineDrain -------------------------
(* The offline drain loop of add-certified-checking (design D7, task 8.6):
   a client writer, the offline checker, the cascade and compaction.

   A client commit toggles whether an obligation is live or edits a Context's frame (which
   makes every Verdict of that Context stale), and may cascade-retract the Verdict of a
   carrier it kills. The offline checker judges a batch outside the write transaction against
   a snapshot of the last client commit, then proposes one Ledger commit computed on that
   snapshot. The kernel rejects it if a client commit came between; the checker rebuilds it
   from the newest snapshot. Compaction removes retracted history only.

   Checked: at most one live Verdict per obligation always; once client commits stop the
   Ledger reaches quiescence; no Ledger commit is rejected forever. *)
EXTENDS Naturals, FiniteSets

CONSTANTS Ctxs, Obls, ctxOf, MaxClient, BatchSize

ASSUME ctxOf \in [Obls -> Ctxs]

VARIABLES
  live,      \* Obls -> BOOLEAN: the obligation is live
  frame,     \* Ctxs -> Nat: version of the Context's judging view
  V,         \* the live Verdicts: set of <<obligation, frame version it was judged at>>
  clientTx,  \* number of client commits so far
  batch,     \* the checker's judged batch: a function obligation -> frame version, or NoBatch
  snap,      \* clientTx when the batch was last computed
  retracted  \* retracted versions not yet compacted

vars == <<live, frame, V, clientTx, batch, snap, retracted>>

\* The model: obligations 1 and 2 are in Context 1, 3 in Context 2, 4 in Context 3.
CtxOfModel == [o \in 1..4 |-> IF o <= 2 THEN 1 ELSE o - 1]

NoBatch == [o \in {} |-> 0]
HasBatch == DOMAIN batch # {}

Init ==
  /\ live \in [Obls -> BOOLEAN]
  /\ frame = [c \in Ctxs |-> 0]
  /\ V = {}
  /\ clientTx = 0
  /\ batch = NoBatch
  /\ snap = 0
  /\ retracted = 0

VerdictOf(o) == {v \in V : v[1] = o}
Current(v) == v[2] = frame[ctxOf[v[1]]]
Pending == {o \in Obls : live[o] /\ ~(\E v \in VerdictOf(o) : Current(v))}

\* --- the client writer ---------------------------------------------------------------------
ClientToggle(o) ==
  /\ clientTx < MaxClient
  /\ live' = [live EXCEPT ![o] = ~live[o]]
  /\ frame' = [frame EXCEPT ![ctxOf[o]] = @ + 1]
  /\ clientTx' = clientTx + 1
  /\ UNCHANGED <<V, batch, snap, retracted>>
  /\ TRUE

\* Killing a carrier cascades: its Verdicts are retracted with it (or left as orphans).
ClientKill(o) ==
  /\ clientTx < MaxClient /\ live[o]
  /\ live' = [live EXCEPT ![o] = FALSE]
  /\ frame' = [frame EXCEPT ![ctxOf[o]] = @ + 1]
  /\ V' = V \ VerdictOf(o)
  /\ retracted' = retracted + Cardinality(VerdictOf(o))
  /\ clientTx' = clientTx + 1
  /\ UNCHANGED <<batch, snap>>

ClientEdit(c) ==
  /\ clientTx < MaxClient
  /\ frame' = [frame EXCEPT ![c] = @ + 1]
  /\ clientTx' = clientTx + 1
  /\ UNCHANGED <<live, V, batch, snap, retracted>>

\* --- compaction: drops retracted history, never a live Verdict ---------------------------------
Compact ==
  /\ retracted > 0
  /\ retracted' = 0
  /\ UNCHANGED <<live, frame, V, clientTx, batch, snap>>

\* --- the offline checker -------------------------------------------------------------------
\* Judge a batch of pending obligations against the last client commit.
Judge ==
  /\ ~HasBatch
  /\ Pending # {}
  /\ \E S \in SUBSET Pending :
       /\ S # {} /\ Cardinality(S) <= BatchSize
       /\ batch' = [o \in S |-> frame[ctxOf[o]]]
  /\ snap' = clientTx
  /\ UNCHANGED <<live, frame, V, clientTx, retracted>>

\* The Ledger commit: drop results whose obligation died, retract each previous Verdict of a
\* judged obligation and every orphan, assert the new Verdicts.
Commit ==
  /\ HasBatch
  /\ snap = clientTx                           \* the kernel accepts it
  /\ LET kept == {o \in DOMAIN batch : live[o]}
         gone == {v \in V : v[1] \in kept \/ ~live[v[1]]}
     IN /\ V' = (V \ gone) \cup {<<o, batch[o]>> : o \in kept}
        /\ retracted' = retracted + Cardinality(gone)
  /\ batch' = NoBatch
  /\ UNCHANGED <<live, frame, clientTx, snap>>

\* A client commit came between: the kernel rejects it and the checker rebuilds it from the
\* newest snapshot, dropping the results whose obligations died.
Rebuild ==
  /\ HasBatch
  /\ snap # clientTx
  /\ snap' = clientTx
  /\ batch' = [o \in {x \in DOMAIN batch : live[x]} |-> batch[o]]
  /\ UNCHANGED <<live, frame, V, clientTx, retracted>>

\* Orphans are retracted even when nothing is pending.
Sweep ==
  /\ ~HasBatch
  /\ \E v \in V : ~live[v[1]]
  /\ LET gone == {v \in V : ~live[v[1]]}
     IN /\ V' = V \ gone
        /\ retracted' = retracted + Cardinality(gone)
  /\ UNCHANGED <<live, frame, clientTx, batch, snap>>

Next ==
  \/ \E o \in Obls : ClientToggle(o) \/ ClientKill(o)
  \/ \E c \in Ctxs : ClientEdit(c)
  \/ Compact \/ Judge \/ Commit \/ Rebuild \/ Sweep

\* The checker and the kernel are fair; clients are not (they may stop).
Fairness == WF_vars(Judge) /\ WF_vars(Commit) /\ WF_vars(Rebuild) /\ WF_vars(Sweep)

Spec == Init /\ [][Next]_vars /\ Fairness

\* --- properties ----------------------------------------------------------------------------
TypeOK ==
  /\ live \in [Obls -> BOOLEAN]
  /\ clientTx \in 0..MaxClient

\* No Ledger commit asserts a second live Verdict for an obligation (it would be rejected as a
\* duplicate id forever, the bug found by the generated replay).
AtMostOneVerdict == \A o \in Obls : Cardinality(VerdictOf(o)) <= 1

Quiescent ==
  /\ ~HasBatch
  /\ \A o \in Obls : live[o] => (Cardinality(VerdictOf(o)) = 1 /\ \A v \in VerdictOf(o) : Current(v))
  /\ \A v \in V : live[v[1]]

\* Client commits are bounded (they stop); then the Ledger reaches quiescence and stays there.
ReachesQuiescence == <>[]Quiescent

\* A proposed Ledger commit is eventually accepted.
NoCommitRejectedForever == HasBatch ~> ~HasBatch

=============================================================================
