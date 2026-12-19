import Models.OnUnsubscribeX86_64Parts
import Models.OnUnsubscribeHistory
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

structure PruneSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.prune
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.pruneRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+80

structure RemoveSite (c : Call) (i j : Nat) (t : Cpu) : Prop where
  pc : t.rip = c.remove
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.removeRet
  cell : t.regs.rdi = c.a.cell i j
  topic : t.regs.rsi = c.a.topic i
  time : t.regs.rdx = c.frame+96
  scoring : t.regs.rcx = c.a.state+920

structure AnnounceSite (c : Call) (t : Cpu) : Prop where
  pc : t.rip = c.announce
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.announceRet
  state : t.regs.rdi = c.a.state
  request : t.regs.rsi = c.frame+56

/-- Evaluate the send and scoring specifications on the preceding state.
    The externally visible projection omits only private stack storage. -/
def pruneState (c : Call) (_j : Nat) (q : PruneTo.Request)
    (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ PruneSite c t ∧
    PruneTo.Inputs (byteView t.mem).read64 c.a.state (c.frame+80) q ∧
    project c.a (byteView (PruneTo.X86_64.result c.prune t q)) = after

def leaveState (c : Call) (i j : Nat) (q : MeshRemove.Request)
    (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ RemoveSite c i j t ∧
    MeshRemove.Inputs (byteView t.mem).read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) q ∧
    project c.a (byteView (MeshRemove.X86_64.result c.remove t q)) = after

def publishState (c : Call) (q : GSAnnounce.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t : Cpu, before (project c.a (byteView t.mem)) ∧ AnnounceSite c t ∧
    GSAnnounce.Header (byteView t.mem).read64 (c.frame+56) q ∧
    project c.a (byteView (GSAnnounce.X86_64.result c.announce t q)) = after

def priorRows (c : Call) (_s : Cpu) (i : Nat) :=
  departures (pruneState c) (leaveState c i) c.a.q

def beforeRow (c : Call) (s : Cpu) (i j : Nat) :=
  priorRows c s i j 0 (begun c.a (byteView s.mem) i)

def afterPrune (c : Call) (s : Cpu) (i j : Nat) :=
  pruneState c j (c.a.q.row j).prune (beforeRow c s i j)

def afterPeers (c : Call) (s : Cpu) (i : Nat) :=
  beforeRow c s i c.a.q.peers

def published (c : Call) (s : Cpu) (i : Nat) :=
  publishState c c.a.q.announce (afterPeers c s i)

def result (c : Call) (s : Cpu) :=
  reference (clearFlags c.a) (pruneState c) (leaveState c ((OnUnsubscribe.target c.a.q).getD 0))
    (publishState c) (tidy c.a) c.a.q (initial c.a (byteView s.mem))

end Libp2p.OnUnsubscribe.X86_64
