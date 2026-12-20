import Requirements.MplexFrame
import Requirements.MuxFindX86_64Equal
import Requirements.StreamNewX86_64Equal
import Requirements.MuxRstX86_64Equal
import Requirements.StreamIndexX86_64Equal
import Requirements.MuxEndFrameX86_64Equal
import Requirements.MuxErrorX86_64Equal
import Models.MplexFrameX86_64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-264
def Call.find (c : Call) := c.base-87488
def Call.findRet (c : Call) := c.base+186
def Call.create (c : Call) := c.base-94720
def Call.createRet (c : Call) := c.base+250
def Call.reset (c : Call) := c.base-87408
def Call.resetRet (c : Call) := c.base+323
def Call.slotIndex (c : Call) := c.base-94896
def Call.slotIndexRet (c : Call) := c.base+358
def Call.finishFrame (c : Call) := c.base-12832
def Call.finishFrameRet (c : Call) := c.base+940
def Call.fail (c : Call) := c.base-87376
def Call.failRet (c : Call) := c.base+967
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 16 ≤ j ∧ j < 256 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-4096) 4096
def Call.stackBytes (c : Call) := covers (c.frame-4096) 4360
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.readWord x ∨ x = c.stack
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.editWord x

def peek (m : Mem) := m.readSize .q
def poke (m : Mem) := m.writeSize .q
def imageAt (b : Word) (m : Mem) := ImageLoaded b m

def Same (c : Call) (s : Cpu) (m : Mem) :=
  ∀ x, ¬c.owned x → m.read x = s.mem.read x

structure Boundary (rights : Rights) (c : Call) (s : Cpu) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (read s.mem)
  start : s.rip = c.base
  live : s.ms = none
  state : s.regs.rdi = c.a.state
  input : s.regs.rsi = c.a.input
  actions : s.regs.rdx = c.a.actions
  now : s.regs.rcx = c.a.now
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 4360 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 94896 ≤ c.base.toNat
  upper : c.base.toNat + 982 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 264 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 982 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 982 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  linkWrite : rights.write (c.frame-8) 8
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([328, 435, 450, 457, 771, 824, 925, 942, 967] : List Nat), canonical (c.base+word d) = true
  findPC : canonical c.find = true
  createPC : canonical c.create = true
  resetPC : canonical c.reset = true
  slotIndexPC : canonical c.slotIndex = true
  finishFramePC : canonical c.finishFrame = true
  failPC : canonical c.fail = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

end Libp2p.MplexFrame.X86_64
