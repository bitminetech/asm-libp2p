import Models.GossipPeerDownARM64Contract
import Requirements.GossipPeerDownView
import Requirements.PromiseDropPeerARM64Equal
import Requirements.MeshRemoveARM64Equal

namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-64
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56
def Call.stackBytes (c : Call) := covers (c.frame-32) 96
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.changes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.dataWord x ∨ c.a.input x
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ c.a.mutable x
def peek (m : Memory) := Memory.read64 m
def poke (m : Memory) := Memory.write64 m
def imageAt (b : Word) (m : Memory) := HasImage b m

def Same (c : Call) (s : State) (m : Memory) :=
  (∀ x, m.perm x = s.mem.perm x) ∧ (∀ x n, s.mem.canRead x n = true → m.canRead x n = true) ∧ (∀ x, ¬c.owned x → m.cells x = s.mem.cells x)

structure Boundary (c : Call) (s : State) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (peek s.mem)
  start : s.pc = c.base
  live : s.status = .Running
  state : ptr s = c.a.state
  request : arg s = c.a.request
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 96 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 4176 ≤ c.base.toNat
  upper : c.base.toNat + 20084 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬covers c.a.state c.a.q.extent x ∧ ¬covers c.a.request 40 x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  isolated : ∀ x, c.writable x → ∀ y, c.readable y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 212 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 212 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0
  dropEnvironment : ∀ t : State, Same c s t.mem →
    t.pc = c.base-4176 → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+52 → ptr t = c.a.state → arg t = c.a.request →
    peek t.mem (c.a.state+1440) = word c.a.q.promiseOffset →
    PromiseDropPeer.Geometry (ptr t) (arg t) c.a.q.extent c.a.q.promiseOffset →
    PromiseDropPeer.ARM64.Entry (c.base-4176) t c.a.q.extent c.a.q.promiseOffset
  meshEnvironment : ∀ (t : State) cell topic row, c.a.atRow cell topic row →
    Same c s t.mem → t.pc = c.base+7904 → t.status = .Running →
    t.sp = c.frame → t.readReg64 .lr = c.base+96 →
    ptr t = cell → arg t = topic → t.readReg64 .x2 = c.a.time → t.readReg64 .x3 = c.a.scoring →
    MeshRemove.valid row.leave → MeshRemove.Buffers cell topic c.a.time c.a.scoring →
    MeshRemove.Inputs (peek t.mem) cell topic c.a.time c.a.scoring row.leave →
    MeshRemove.ARM64.CallBoundary (c.base+7904) t row.leave

end Libp2p.GossipPeerDown.ARM64
