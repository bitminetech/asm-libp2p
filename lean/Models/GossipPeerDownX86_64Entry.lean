import Models.GossipPeerDownX86_64Contract
import Requirements.GossipPeerDownView
import Requirements.PromiseDropPeerX86_64Equal
import Requirements.MeshRemoveX86_64Equal

namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-56
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame-8
def Call.stackBytes (c : Call) := covers (c.frame-40) 96
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.changes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.dataWord x ∨ c.a.input x ∨ x = c.stack
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ c.a.mutable x
def peek (m : Mem) := read m
def poke (m : Mem) := write m
def imageAt (b : Word) (m : Mem) := ImageLoaded b m

def Same (c : Call) (s : Cpu) (m : Mem) :=
  (∀ x, ¬c.owned x → m.read x = s.mem.read x)

def dropRights (r : Rights) : PromiseDropPeer.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

structure Boundary (rights : Rights) (c : Call) (s : Cpu) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (peek s.mem)
  start : s.rip = c.base
  live : s.ms = none
  state : ptr s = c.a.state
  request : arg s = c.a.request
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 96 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 4112 ≤ c.base.toNat
  upper : c.base.toNat + 22051 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬covers c.a.state c.a.q.extent x ∧ ¬covers c.a.request 40 x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  isolated : ∀ x, c.writable x → ∀ y, c.readable y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 258 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 258 c.caller
  code : imageAt c.base s.mem
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([63,129,211,251,8896] : List Nat), canonical (c.base+word d) = true
  dropPC : canonical (c.base-4112) = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  dropEnvironment : ∀ t : Cpu, Same c s t.mem →
    t.rip = c.base-4112 → t.ms = none → t.regs.rsp = (c.frame-8) →
    ret t = c.base+63 → ptr t = c.a.state → arg t = c.a.request →
    peek t.mem (c.a.state+1440) = word c.a.q.promiseOffset →
    PromiseDropPeer.Geometry (ptr t) (arg t) c.a.q.extent c.a.q.promiseOffset →
    PromiseDropPeer.X86_64.Boundary (dropRights rights) (c.base-4112) t c.a.q.extent c.a.q.promiseOffset
  meshEnvironment : ∀ (t : Cpu) cell topic row, c.a.atRow cell topic row →
    Same c s t.mem → t.rip = c.base+8896 → t.ms = none →
    t.regs.rsp = (c.frame-8) → ret t = c.base+119 →
    ptr t = cell → arg t = topic → t.regs.rdx = c.a.time → t.regs.rcx = c.a.scoring →
    MeshRemove.valid row.leave → MeshRemove.Buffers cell topic c.a.time c.a.scoring →
    MeshRemove.Inputs (peek t.mem) cell topic c.a.time c.a.scoring row.leave →
    MeshRemove.X86_64.Boundary rights (c.base+8896) t row.leave

end Libp2p.GossipPeerDown.X86_64
