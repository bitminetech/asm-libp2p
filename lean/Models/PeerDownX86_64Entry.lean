import Requirements.PeerDown
import Requirements.GossipPeerDownX86_64Equal
import Requirements.ActionReserveX86_64Equal
import Requirements.PeerReleaseX86_64Equal
import Requirements.CopyX86_64Equal
import Models.PeerDownX86_64Contract

namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-88
def Call.work (c : Call) := c.frame
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame-8
def Call.stackBytes (c : Call) := covers (c.frame-104) 192
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.changes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.dataWord x ∨ c.a.input x ∨ x = c.stack
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ c.a.mutable x
def peek (m : Mem) := read m
def poke (m : Mem) := write m
def imageAt (b : Word) (m : Mem) := ImageLoaded b m

def Call.gossip (c : Call) : GossipPeerDown.X86_64.Call :=
  ⟨c.base-36992,c.a.child,(c.frame-8),c.base+36⟩

def Same (c : Call) (s : Cpu) (m : Mem) :=
  (∀ x, ¬c.owned x → m.read x = s.mem.read x)

def actionRights (r : Rights) : ShellEvent.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

structure Boundary (rights : Rights) (c : Call) (s : Cpu) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (peek s.mem)
  actions : s.regs.rdx = c.a.actions
  identity : Identity c.a s.mem.read
  start : s.rip = c.base
  live : s.ms = none
  state : ptr s = c.a.state
  request : arg s = c.a.request
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 192 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 94480 ≤ c.base.toNat
  upper : c.base.toNat + 323 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬covers c.a.state c.a.q.departure.extent x ∧ ¬covers c.a.request 48 x ∧ ¬c.a.actionBytes x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  isolated : ∀ x, c.writable x → ∀ y, c.readable y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 323 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 323 c.caller
  code : imageAt c.base s.mem
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([36,66,181,289,316] : List Nat), canonical (c.base+word d) = true
  gossipPC : canonical (c.base-36992) = true
  actionPC : canonical (c.base-92816) = true
  copyPC : canonical (c.base-94480) = true
  releasePC : canonical (c.base-61152) = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  gossipEnvironment : ∀ t : Cpu, Same c s t.mem →
    t.rip = c.base-36992 → t.ms = none → t.regs.rsp = (c.frame-8) →
    ret t = c.base+36 → ptr t = c.a.state → arg t = c.a.request →
    GossipPeerDown.Geometry c.a.child → GossipPeerDown.Inputs c.a.child (peek t.mem) →
    GossipPeerDown.X86_64.Boundary rights c.gossip t
  actionEnvironment : ∀ t : Cpu, Same c s t.mem →
    t.rip = c.base-92816 → t.ms = none → t.regs.rsp = (c.frame-8) →
    ret t = c.base+66 → ptr t = c.a.actions → arg t = c.work →
    ShellEvent.Valid c.a.q.action → ListHeader c.a (peek t.mem) →
    peek t.mem c.work = 80 → peek t.mem (c.work+8) = 8 →
    ShellEvent.X86_64.Boundary (actionRights rights) (c.base-92816) t c.a.q.action
  copyEnvironment : ∀ t : Cpu, Same c s t.mem →
    t.rip = c.base-94480 → t.ms = none → t.regs.rsp = (c.frame-8) →
    ret t = c.base+181 → ptr t = c.work → arg t = c.a.source → t.regs.rdx = c.a.target →
    ShellEvent.Fits c.a.q.action → Descriptor c.a (peek t.mem) c.work → c.a.q.id.length ≤ 48 →
    Copy.X86_64.Entry (c.base-94480) t 48 48
  releaseEnvironment : ∀ t : Cpu, Same c s t.mem →
    t.rip = c.base-61152 → t.ms = none → t.regs.rsp = (c.frame-8) →
    ret t = c.base+316 → ptr t = c.work → arg t = c.a.child.cell → t.regs.rdx = c.a.peer →
    PeerRelease.Valid c.a.q.release → peek t.mem c.work = word c.a.q.release.count →
    PeerRelease.X86_64.Boundary rights (c.base-61152) t c.a.q.release

end Libp2p.PeerDown.X86_64
