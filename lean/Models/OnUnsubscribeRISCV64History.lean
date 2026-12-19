import Models.OnUnsubscribeRISCV64Parts
import Models.OnUnsubscribeHistory
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure PruneSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.prune
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.pruneRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+80)

structure RemoveSite (c : Call) (i j : Nat) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.remove
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.removeRet
  cell : t.regs.get? .x10 = some (c.a.cell i j)
  topic : t.regs.get? .x11 = some (c.a.topic i)
  time : t.regs.get? .x12 = some (c.frame+96)
  scoring : t.regs.get? .x13 = some (c.a.state+920)

structure AnnounceSite (c : Call) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some c.announce
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.announceRet
  state : t.regs.get? .x10 = some (c.a.state)
  request : t.regs.get? .x11 = some (c.frame+56)

/-- Evaluate the send and scoring specifications on the preceding state.
    The externally visible projection omits only private stack storage. -/
def pruneState (c : Call) (p : Mapping) (j : Nat) (q : PruneTo.Request)
    (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ PruneSite c t ∧
    PruneTo.Inputs (view p t).read64 c.a.state (c.frame+80) q ∧
    project c.a (view p (PruneTo.RISCV64.result ({c.pruneCall j with q := q}) p t)) = after

def leaveState (c : Call) (p : Mapping) (i j : Nat) (q : MeshRemove.Request)
    (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ RemoveSite c i j t ∧
    MeshRemove.Inputs (view p t).read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) q ∧
    project c.a (view p (MeshRemove.RISCV64.result ({c.leave i j with q := q}) p t)) = after

def publishState (c : Call) (p : Mapping) (q : GSAnnounce.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Machine, before (project c.a (view p t)) ∧ AnnounceSite c t ∧
    GSAnnounce.Header (view p t).read64 (c.frame+56) q ∧
    project c.a (view p (GSAnnounce.RISCV64.result ({c.broadcast with q := q}) p t)) = after

def priorRows (c : Call) (p : Mapping) (_s : Machine) (i : Nat) :=
  departures (pruneState c p) (leaveState c p i) c.a.q

def beforeRow (c : Call) (p : Mapping) (s : Machine) (i j : Nat) :=
  priorRows c p s i j 0 (begun c.a (view p s) i)

def afterPrune (c : Call) (p : Mapping) (s : Machine) (i j : Nat) :=
  pruneState c p j (c.a.q.row j).prune (beforeRow c p s i j)

def afterPeers (c : Call) (p : Mapping) (s : Machine) (i : Nat) :=
  beforeRow c p s i c.a.q.peers

def published (c : Call) (p : Mapping) (s : Machine) (i : Nat) :=
  publishState c p c.a.q.announce (afterPeers c p s i)

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (clearFlags c.a) (pruneState c p) (leaveState c p ((OnUnsubscribe.target c.a.q).getD 0))
    (publishState c p) (tidy c.a) c.a.q (initial c.a (view p s))

end Libp2p.OnUnsubscribe.RISCV64
