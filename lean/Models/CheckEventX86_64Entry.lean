import Requirements.CheckEvent
import Requirements.CheckAddrX86_64Equal
import Models.CheckEventX86_64Contract

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-8
def Call.addr (c : Call) := c.base+1392
def Call.resume (c : Call) := c.base+1372
def Call.localWord (c : Call) (x : Word) := x = c.frame-8
def Call.stackBytes (c : Call) := covers (c.frame-8) 16
def Call.owned (c : Call) := c.stackBytes
def Call.readable (c : Call) (x : Word) := c.localWord x ∨ c.a.readable x ∨ x = c.stack
def Call.byteRead (c : Call) := covers c.a.input c.a.q.extent.toNat
def Call.writable (c : Call) := c.localWord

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
  bound : s.regs.rsi = c.a.bound
  state : s.regs.rdx = c.a.state
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 16 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  upper : c.base.toNat + 1422 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  childApart : ∀ x, c.owned x → ¬covers c.addr 30 x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 1377 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 1377 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  byteReads : ∀ x, c.byteRead x → rights.read x 1
  rightsCode : CodeRights rights c.base
  target : ∀ n : Nat, n < 1422 → canonical (c.base+word n) = true
  canonicalData : ∀ x, c.a.data x → canonical x = true
  canonicalStack : ∀ x, covers (c.frame-8) 24 x → canonical x = true
  child : CheckAddr.X86_64.ImageLoaded c.addr s.mem
  childCode : ∀ n : Nat, n < 30 → rights.execute (c.addr+word n) 1
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

end Libp2p.CheckEvent.X86_64
