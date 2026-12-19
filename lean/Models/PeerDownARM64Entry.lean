import Requirements.PeerDown
import Requirements.GossipPeerDownARM64Equal
import Requirements.ActionReserveARM64Equal
import Requirements.PeerReleaseARM64Equal
import Requirements.CopyARM64Equal
import Models.PeerDownARM64Contract

namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-96
def Call.work (c : Call) := c.frame+48
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88
def Call.stackBytes (c : Call) := covers (c.frame-96) 192
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.changes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.dataWord x ∨ c.a.input x
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ c.a.mutable x
def peek (m : Memory) := Memory.read64 m
def poke (m : Memory) := Memory.write64 m
def imageAt (b : Word) (m : Memory) := HasImage b m

def Call.gossip (c : Call) : GossipPeerDown.ARM64.Call :=
  ⟨c.base-34160,c.a.child,c.frame,c.base+28⟩

def Same (c : Call) (s : State) (m : Memory) :=
  (∀ x, m.perm x = s.mem.perm x) ∧ (∀ x n, s.mem.canRead x n = true → m.canRead x n = true) ∧ (∀ x, ¬c.owned x → m.cells x = s.mem.cells x)

structure Boundary (c : Call) (s : State) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (peek s.mem)
  actions : s.readReg64 .x2 = c.a.actions
  identity : Identity c.a s.mem.read8
  start : s.pc = c.base
  live : s.status = .Running
  state : ptr s = c.a.state
  request : arg s = c.a.request
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 192 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 90320 ≤ c.base.toNat
  upper : c.base.toNat + 244 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬covers c.a.state c.a.q.departure.extent x ∧ ¬covers c.a.request 48 x ∧ ¬c.a.actionBytes x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  isolated : ∀ x, c.writable x → ∀ y, c.readable y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 244 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 244 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0
  gossipEnvironment : ∀ t : State, Same c s t.mem →
    t.pc = c.base-34160 → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+28 → ptr t = c.a.state → arg t = c.a.request →
    GossipPeerDown.Geometry c.a.child → GossipPeerDown.Inputs c.a.child (peek t.mem) →
    GossipPeerDown.ARM64.Boundary c.gossip t
  actionEnvironment : ∀ t : State, Same c s t.mem →
    t.pc = c.base-88544 → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+52 → ptr t = c.a.actions → arg t = c.work →
    ShellEvent.Valid c.a.q.action → ListHeader c.a (peek t.mem) →
    peek t.mem c.work = 80 → peek t.mem (c.work+8) = 8 →
    ShellEvent.ARM64.CallBoundary (c.base-88544) t c.a.q.action
  copyEnvironment : ∀ t : State, Same c s t.mem →
    t.pc = c.base-90320 → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+132 → ptr t = c.work → arg t = c.a.source → t.readReg64 .x2 = c.a.target →
    ShellEvent.Fits c.a.q.action → Descriptor c.a (peek t.mem) c.work → c.a.q.id.length ≤ 48 →
    Copy.ARM64.Entry (c.base-90320) t 48 48
  releaseEnvironment : ∀ t : State, Same c s t.mem →
    t.pc = c.base-57824 → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+232 → ptr t = c.work → arg t = c.a.child.cell → t.readReg64 .x2 = c.a.peer →
    PeerRelease.Valid c.a.q.release → peek t.mem c.work = word c.a.q.release.count →
    PeerRelease.ARM64.CallBoundary (c.base-57824) t c.a.q.release

end Libp2p.PeerDown.ARM64
