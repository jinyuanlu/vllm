\* SPDX-License-Identifier: Apache-2.0
\* SPDX-FileCopyrightText: Copyright contributors to the vLLM project
---------------------------- MODULE RevokeFence ----------------------------
(***************************************************************************)
(* Regression spec for the pull-mode REVOKE fence of RFC #72414, step 3.  *)
(* One request on one prefill (P) engine and one decode (D) engine,       *)
(* heterogeneous TP, no DCP, PCP or PP. Paths below are relative to       *)
(* vllm/distributed/kv_transfer/kv_connector/. Worker and scheduler files *)
(* and kv_lease_extension are under v1/nixl/.                             *)
(*                                                                        *)
(* P frees on lease expiry or once it has a completion or revoke ACK      *)
(* from each expected D rank. Both count toward the same set. Expiry      *)
(* can overlap a READ. D checks its mirror before it posts a READ and     *)
(* again before it accepts the result (_is_remote_read_expired and        *)
(* _get_lease_lapsed_recvs). Clocks agree and the initial lease is live.  *)
(* Time constants, in ticks of one second:                                *)
(*   L           kv_lease_duration, the initial lease                     *)
(*   Ext         kv_lease_extension(L) = L * 2 // 3 (utils.py)            *)
(*   M           _lease_safety_margin = min(5, L / 6) (base_worker.py)    *)
(*   MaxHbDelay  P processes each HB strictly before t + MaxHbDelay;      *)
(*               t is the send time. At 1 both events share a tick.       *)
(*   MaxTime     clock bound for model checking                           *)
(*                                                                        *)
(* Protocol variants (RevokeFence.cfg sets the RFC rules):                *)
(*   PCounter  TRUE: P counts completion messages, as                     *)
(*             pull_worker.py _get_new_notifs does today. FALSE: P keeps  *)
(*             a set of sender keys from get_new_notifs().                *)
(*   DFence    TRUE: D records the revocation, stops renewing, and        *)
(*             _read_blocks_for_req declines on the record. FALSE: D      *)
(*             replies once nothing is in flight and forgets the REVOKE.  *)
(*   HBRule    "Always": P applies every renewal (_handle_heartbeat).     *)
(*             "UntilTerminal": P ignores renewals only from a rank whose *)
(*             completion or ACK it already has. "DropAfterRevoke": P     *)
(*             ignores every renewal once it has sent REVOKE.             *)
(*   WaitSet   "Expected": P revokes and waits for every D rank whose     *)
(*             handshake_target_ranks include it. "Seen": only for D      *)
(*             ranks it has received a heartbeat from.                    *)
(*                                                                        *)
(* One lease per (P engine, remote_request_id). P has a return route to   *)
(* every expected D rank. D uses kv_load_failure_policy=recompute.        *)
(* No loss. REVOKE and DONE may arrive in either order, with no delay     *)
(* bound. Each D rank posts at most one READ across all its targets.      *)
(* Run in this directory (TLC reads RevokeFence.cfg by default):          *)
(*   java -cp tla2tools.jar tlc2.TLC RevokeFence.tla                      *)
(*   java -cp tla2tools.jar tlc2.TLC -config <file>.cfg RevokeFence.tla   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS TP_P, TP_D, L, Ext, M, MaxHbDelay, MaxTime,
          PCounter, DFence, HBRule, WaitSet

ASSUME /\ TP_P \in Nat \ {0} /\ TP_D \in Nat \ {0}
       /\ (TP_P % TP_D = 0 \/ TP_D % TP_P = 0)
       /\ {L, Ext, M, MaxHbDelay, MaxTime} \subseteq Nat
       /\ PCounter \in BOOLEAN /\ DFence \in BOOLEAN
       /\ L > Ext /\ Ext > M /\ M >= MaxHbDelay /\ MaxHbDelay >= 1
       /\ HBRule \in {"Always", "UntilTerminal", "DropAfterRevoke"}
       /\ WaitSet \in {"Expected", "Seen"}

PRanks == 0 .. TP_P - 1
DRanks == 0 .. TP_D - 1
CeilDiv(a, b) == (a + b - 1) \div b
\* TransferTopology.handshake_target_ranks with DCP = 1 (utils.py).
Targets(d) == {p \in PRanks : (d * TP_P) \div TP_D <= p
                              /\ p < CeilDiv((d + 1) * TP_P, TP_D)}
Expected(p) == {d \in DRanks : p \in Targets(d)}
Max(a, b) == IF a > b THEN a ELSE b

VARIABLES
  now,       \* clock shared by P and D (clock offset 0)
  pExp,      \* P: _reqs_to_send[req] deadline
  pFreed,    \* P: blocks returned to the pool, free to be reused
  pEarly,    \* ghost: freed through completions or ACKs, not expiry
  pRevoked,  \* P: REVOKE sent under pool pressure
  pCount,    \* P: consumer_notification_counts_by_req (PCounter only)
  pTerm,     \* P: expected senders whose completion or ACK arrived
  pSeen,     \* P: D ranks heard from by heartbeat (WaitSet = "Seen" only)
  dSt,       \* D: Waiting | Reading | Done | Failed
  dPoison,   \* ghost: the READ may have seen reused blocks
  dLease,    \* D: _remote_leases mirror deadline
  dFence,    \* D: revocation record
  dOwe,      \* D: P ranks still owed a REVOKE reply
  msgs       \* network: a set of HB / REVOKE / DONE messages

vars == <<now, pExp, pFreed, pEarly, pRevoked, pCount, pTerm, pSeen,
          dSt, dPoison, dLease, dFence, dOwe, msgs>>
pVars == <<pExp, pFreed, pEarly, pRevoked, pCount, pTerm, pSeen>>
dVars == <<dSt, dPoison, dLease, dFence, dOwe>>

Init ==
  /\ now = 0
  /\ pExp = [p \in PRanks |-> L]
  /\ pFreed = [p \in PRanks |-> FALSE]
  /\ pEarly = [p \in PRanks |-> FALSE]
  /\ pRevoked = [p \in PRanks |-> FALSE]
  /\ pCount = [p \in PRanks |-> 0]
  /\ pTerm = [p \in PRanks |-> {}]
  /\ pSeen = [p \in PRanks |-> {}]
  /\ dSt = [d \in DRanks |-> "Waiting"]
  /\ dPoison = [d \in DRanks |-> FALSE]
  /\ dLease = [d \in DRanks |-> L]
  /\ dFence = [d \in DRanks |-> FALSE]
  /\ dOwe = [d \in DRanks |-> {}]
  /\ msgs = {}

\* A completion and an ACK are the same <remote_request_id>:<expected>
\* notification. The tag keeps both in flight only when P counts messages;
\* with the sender set a second copy changes nothing.
Done(d, p, why) ==
  [t |-> "DONE", d |-> d, p |-> p, why |-> IF PCounter THEN why ELSE "-"]
Live(d) == now + M < dLease[d]       \* ~_is_remote_read_expired
Reading(d) == dSt[d] = "Reading"
Fenced(d) == DFence /\ dFence[d]

Tick ==
  /\ now < MaxTime
  /\ ~\E m \in msgs : m.t = "HB" /\ now + 1 >= m.sent + MaxHbDelay
  /\ now' = now + 1
  /\ UNCHANGED <<pVars, dVars, msgs>>

\* Reused blocks: assume the worst for every overlapping READ.
FreeP(p, early) ==
  /\ pFreed' = [pFreed EXCEPT ![p] = TRUE]
  /\ pEarly' = [pEarly EXCEPT ![p] = early]
  /\ dPoison' = [d \in DRanks |->
                   dPoison[d] \/ (Reading(d) /\ p \in Targets(d))]

\* ---------------------------- D side ---------------------------------
\* The scheduler can still send HB metadata after local completion.
\* Allow extra rounds until fenced, even after all ranks finish.
\* One round per rank in flight. D renews on send, even at equality.
SendHB(d) ==
  /\ ~Fenced(d)
  /\ ~\E m \in msgs : m.t = "HB" /\ m.d = d
  /\ msgs' = msgs \cup {[t |-> "HB", d |-> d, p |-> p, sent |-> now] :
                         p \in Targets(d)}
  /\ dLease' = [dLease EXCEPT ![d] =
                  IF now + M <= @ THEN Max(@, now + Ext) ELSE @]
  /\ UNCHANGED <<now, pVars, dSt, dPoison, dFence, dOwe>>

\* _read_blocks_for_req for a queued request or a handshake callback:
\* decline on the revocation record or a lapsed lease, else post the READ.
ReadBlocks(d) ==
  /\ dSt[d] = "Waiting"
  /\ IF Fenced(d) \/ ~Live(d)
       THEN /\ dSt' = [dSt EXCEPT ![d] = "Failed"]
            /\ UNCHANGED dPoison
       ELSE /\ dSt' = [dSt EXCEPT ![d] = "Reading"]
            /\ dPoison' = [dPoison EXCEPT ![d] =
                             \E p \in Targets(d) : pFreed[p]]
  /\ UNCHANGED <<now, pVars, dLease, dFence, dOwe, msgs>>

\* The READ completes. Queue a notification for each target.
\* D accepts ("Done") unless revoked (drain and discard) or the lease lapsed
\* (_get_lease_lapsed_recvs).
Complete(d) ==
  /\ Reading(d)
  /\ dSt' = [dSt EXCEPT ![d] =
               IF ~Fenced(d) /\ Live(d) THEN "Done" ELSE "Failed"]
  /\ msgs' = msgs \cup {Done(d, p, "read") : p \in Targets(d)}
  /\ UNCHANGED <<now, pVars, dPoison, dLease, dFence, dOwe>>

RecvRevoke(m) ==
  /\ m.t = "REVOKE"
  /\ msgs' = msgs \ {m}
  /\ dFence' = [dFence EXCEPT ![m.d] = TRUE]
  /\ dOwe' = [dOwe EXCEPT ![m.d] = @ \cup {m.p}]
  /\ UNCHANGED <<now, pVars, dSt, dPoison, dLease>>

\* ACK after drain, even on local failure. P deduplicates by sender.
Reply(d, p) ==
  /\ p \in dOwe[d]
  /\ ~Reading(d)
  /\ dOwe' = [dOwe EXCEPT ![d] = @ \ {p}]
  /\ dFence' = IF DFence THEN dFence ELSE [dFence EXCEPT ![d] = FALSE]
  /\ msgs' = msgs \cup {Done(d, p, "ack")}
  /\ UNCHANGED <<now, pVars, dSt, dPoison, dLease>>

\* ---------------------------- P side ---------------------------------
Honor(m) ==
  CASE HBRule = "Always"          -> TRUE
    [] HBRule = "UntilTerminal"   -> m.d \notin pTerm[m.p]
    [] HBRule = "DropAfterRevoke" -> ~pRevoked[m.p]

Peers(p) == IF WaitSet = "Seen" THEN pSeen[p] ELSE Expected(p)

\* _handle_heartbeat: max(old, now + Ext) while the request is leased.
RecvHB(m) ==
  /\ m.t = "HB"
  /\ msgs' = msgs \ {m}
  /\ pExp' = [pExp EXCEPT ![m.p] =
                IF ~pFreed[m.p] /\ Honor(m) THEN Max(@, now + Ext) ELSE @]
  /\ pSeen' = IF WaitSet = "Seen" /\ ~pFreed[m.p] /\ ~pRevoked[m.p]
                THEN [pSeen EXCEPT ![m.p] = @ \cup {m.d}] ELSE pSeen
  /\ UNCHANGED <<now, pFreed, pEarly, pRevoked, pCount, pTerm, dVars>>

\* In the Seen variant, freeze the peer set at REVOKE and still require
\* a DONE event to trigger early release. A full expected set always works.
RecvDone(m) ==
  /\ m.t = "DONE"
  /\ msgs' = msgs \ {m}
  /\ LET p == m.p
         cnt == pCount[p] + 1
         term == pTerm[p] \cup ({m.d} \cap Expected(p))
         full == IF PCounter THEN cnt = Cardinality(Expected(p))
                 ELSE term = Expected(p)
                      \/ (pRevoked[p] /\ term # {} /\ Peers(p) \subseteq term)
     IN /\ pCount' = [pCount EXCEPT ![p] =
                        IF PCounter /\ ~pFreed[p] THEN cnt ELSE @]
        /\ pTerm' = [pTerm EXCEPT ![p] = IF pFreed[p] THEN @ ELSE term]
        /\ IF ~pFreed[p] /\ full
             THEN FreeP(p, TRUE)
             ELSE UNCHANGED <<pFreed, pEarly, dPoison>>
  /\ UNCHANGED <<now, pExp, pRevoked, pSeen, dSt, dLease, dFence, dOwe>>

\* Pool pressure: revoke every peer that has not completed or answered.
Revoke(p) ==
  /\ ~pFreed[p] /\ ~pRevoked[p]
  /\ pRevoked' = [pRevoked EXCEPT ![p] = TRUE]
  /\ msgs' = msgs \cup {[t |-> "REVOKE", p |-> p, d |-> d] :
                         d \in Peers(p) \ pTerm[p]}
  /\ UNCHANGED <<now, pExp, pFreed, pEarly, pCount, pTerm, pSeen, dVars>>

\* _reap_expired_send_leases.
Expire(p) ==
  /\ ~pFreed[p] /\ now >= pExp[p]
  /\ FreeP(p, FALSE)
  /\ UNCHANGED <<now, pExp, pRevoked, pCount, pTerm, pSeen, dSt, dLease,
                 dFence, dOwe, msgs>>

Deliver(m) == RecvRevoke(m) \/ RecvHB(m) \/ RecvDone(m)

Next ==
  \/ Tick
  \/ \E d \in DRanks : \/ SendHB(d) \/ ReadBlocks(d) \/ Complete(d)
                       \/ \E p \in PRanks : Reply(d, p)
  \/ \E m \in msgs : Deliver(m)
  \/ \E p \in PRanks : Revoke(p) \/ Expire(p)

\* Weak fairness rules out a stall while Progress stays enabled.
\* Each rank reads at most once and each pair has at most one REVOKE,
\* so no infinite stream of other Progress steps can starve a reply.
\* Time, heartbeats and expiry need not advance.
Progress ==
  \/ \E d \in DRanks : ReadBlocks(d) \/ Complete(d)
                       \/ \E p \in PRanks : Reply(d, p)
  \/ \E m \in msgs : m.t # "HB" /\ Deliver(m)

Spec == Init /\ [][Next]_vars /\ WF_vars(Progress)

\* Check the clock, D states and membership of the terminal sets.
TypeOK ==
  /\ now \in 0 .. MaxTime
  /\ dSt \in [DRanks -> {"Waiting", "Reading", "Done", "Failed"}]
  /\ \A p \in PRanks : pTerm[p] \subseteq Expected(p)

\* No D rank accepts a READ that observed reused blocks.
NoTornRead == \A d \in DRanks : dSt[d] = "Done" => ~dPoison[d]

\* An early free happens only once no expected D rank can still read.
NoPrematureFree ==
  \A p \in PRanks : pFreed[p] /\ pEarly[p] =>
    \A d \in Expected(p) :
      dSt[d] \in {"Done", "Failed"} \/ (Fenced(d) /\ ~Reading(d))

\* Eventually free after REVOKE. Expiry may win but need never run.
RevokeLeadsToFree == \A p \in PRanks : pRevoked[p] ~> pFreed[p]
=============================================================================
