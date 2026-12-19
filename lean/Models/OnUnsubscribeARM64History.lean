import Models.OnUnsubscribeARM64Parts
import Models.OnUnsubscribeHistory

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure PruneSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.prune
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.pruneRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+80

structure RemoveSite (c : Call) (i j : Nat) (t : State) : Prop where
  pc : t.pc = c.remove
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.removeRet
  cell : t.readReg64 .x0 = c.a.cell i j
  topic : t.readReg64 .x1 = c.a.topic i
  time : t.readReg64 .x2 = c.frame+96
  scoring : t.readReg64 .x3 = c.a.state+920

structure AnnounceSite (c : Call) (t : State) : Prop where
  pc : t.pc = c.announce
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.announceRet
  state : t.readReg64 .x0 = c.a.state
  request : t.readReg64 .x1 = c.frame+56

/-- Evaluate the send and scoring specifications on the preceding state.
    The externally visible projection omits only private stack storage. -/
def pruneState (c : Call) (_j : Nat) (q : PruneTo.Request)
    (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ PruneSite c t ∧
    PruneTo.Inputs t.mem.read64 c.a.state (c.frame+80) q ∧
    project c.a (PruneTo.ARM64.result c.prune t q) = after

def leaveState (c : Call) (i j : Nat) (q : MeshRemove.Request)
    (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ RemoveSite c i j t ∧
    MeshRemove.Inputs t.mem.read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) q ∧
    project c.a (MeshRemove.ARM64.result t q) = after

def publishState (c : Call) (q : GSAnnounce.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : State, before (project c.a t.mem) ∧ AnnounceSite c t ∧
    GSAnnounce.Header t.mem.read64 (c.frame+56) q ∧
    project c.a (GSAnnounce.ARM64.result c.announce t q) = after

def priorRows (c : Call) (_s : State) (i : Nat) :=
  departures (pruneState c) (leaveState c i) c.a.q

def beforeRow (c : Call) (s : State) (i j : Nat) :=
  priorRows c s i j 0 (begun c.a s.mem i)

def afterPrune (c : Call) (s : State) (i j : Nat) :=
  pruneState c j (c.a.q.row j).prune (beforeRow c s i j)

def afterPeers (c : Call) (s : State) (i : Nat) :=
  beforeRow c s i c.a.q.peers

def published (c : Call) (s : State) (i : Nat) :=
  publishState c c.a.q.announce (afterPeers c s i)

def result (c : Call) (s : State) :=
  reference (clearFlags c.a) (pruneState c) (leaveState c ((OnUnsubscribe.target c.a.q).getD 0))
    (publishState c) (tidy c.a) c.a.q (initial c.a s.mem)

end Libp2p.OnUnsubscribe.ARM64
