import Requirements.OnUnsubscribe
import Requirements.PruneToX86_64Equal
import Requirements.GSAnnounceX86_64Equal
import Requirements.MeshRemoveX86_64Equal
import Models.OnUnsubscribeX86_64Contract

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-136
def Call.prune (c : Call) := c.base-32384
def Call.pruneRet (c : Call) := c.base+291
def Call.remove (c : Call) := c.base-29072
def Call.removeRet (c : Call) := c.base+323
def Call.announce (c : Call) := c.base-37248
def Call.announceRet (c : Call) := c.base+395
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88 ∨ x = c.frame+96 ∨ x = c.frame+104 ∨ x = c.frame+112 ∨ x = c.frame+120 ∨ x = c.frame-8
def Call.nested (c : Call) := covers (c.frame-4096) 4096
def Call.stackBytes (c : Call) := covers (c.frame-4096) 4232
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.input+16 ∨ x = c.a.state+1352 ∨ x = c.a.state+1344 ∨
  (∃ i, i < c.a.q.count ∧ (x = c.a.topic i ∨ x = c.a.topic i+16 ∨ x = c.a.topic i+8 ∨
    x = c.a.topic i+312 ∨ x = c.a.topic i+288 ∨ x = c.a.topic i+296)) ∨
  (∃ i, active c.a.q i ∧ ∃ j, j < c.a.q.peers ∧ x = c.a.cell i j) ∨
  x = c.a.state+1328 ∨ x = c.a.state+1336 ∨ x = c.a.state+1360 ∨ x = c.a.now ∨ x = c.a.state+840 ∨ x = c.stack
def Call.byteRead (c : Call) (x : Word) :=
  (∃ j, j < c.a.q.name.length ∧ x = c.a.cursor j) ∨
  ∃ i, i < c.a.q.count ∧ ∃ j, j < (c.a.q.topic i).name.length ∧ x = c.a.topic i+32+word j
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ ∃ i, active c.a.q i ∧ (x = c.a.topic i+8 ∨ x = c.a.topic i)

def peek (m : Mem) := m.readSize .q
def poke (m : Mem) := m.writeSize .q
def imageAt (b : Word) (m : Mem) := ImageLoaded b m

def Same (c : Call) (s : Cpu) (m : Mem) :=
  ∀ x, ¬c.owned x → m.read x = s.mem.read x

structure Boundary (rights : Rights) (c : Call) (s : Cpu) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (read s.mem) s.mem.read
  start : s.rip = c.base
  live : s.ms = none
  input : s.regs.rdi = c.a.input
  state : s.regs.rsi = c.a.state
  now : s.regs.rdx = c.a.now
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 4232 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 37248 ≤ c.base.toNat
  upper : c.base.toNat + 444 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 136 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 444 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 444 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  byteReads : ∀ x, c.byteRead x → rights.read x 1
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([434, 99, 116, 73, 41, 353, 338, 247] : List Nat), canonical (c.base+word d) = true
  prunePC : canonical c.prune = true
  removePC : canonical c.remove = true
  announcePC : canonical c.announce = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

end Libp2p.OnUnsubscribe.X86_64
