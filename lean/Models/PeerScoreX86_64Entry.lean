import Requirements.PeerScore
import Requirements.PeerIdxX86_64Equal
import Requirements.ParamsX86_64Equal
import Requirements.PeerTopicAtX86_64Equal
import Requirements.IpCountX86_64Equal
import Models.ScoreMeshLeaveX86_64Contract
import Models.PeerScoreX86_64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-152
def Call.peerIndex (c : Call) := c.base-29392
def Call.params (c : Call) := c.base-64
def Call.cell (c : Call) := c.base-29264
def Call.count (c : Call) := c.base+768
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, j < 152 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.stackBytes (c : Call) := covers (c.frame-8) 160
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ covers c.a.output 8 x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.readable x 8 ∨ x = c.stack
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.output
def phase (m : Mem) (a : Word) := (m.readSize .d a).setWidth 32

def peek (m : Mem) := m.readSize .q
def poke (m : Mem) := m.writeSize .q
def imageAt (b : Word) (m : Mem) := ImageLoaded b m

def Same (c : Call) (s : Cpu) (m : Mem) :=
  ∀ x, ¬c.owned x → m.read x = s.mem.read x

structure Boundary (rights : Rights) (c : Call) (s : Cpu) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (read s.mem) (phase s.mem)
  start : s.rip = c.base
  live : s.ms = none
  state : s.regs.rdi = c.a.state
  peer : s.regs.rsi = c.a.peer
  now : s.regs.rdx = c.a.now
  output : s.regs.rcx = c.a.output
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 160 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 29392 ≤ c.base.toNat
  upper : c.base.toNat + 759 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  privateLink : ∀ y, covers (c.frame-8) 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 152 x → ¬covers (c.frame-8) 8 x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 759 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 759 c.caller
  code : imageAt c.base s.mem
  byteReads : ∀ x, c.stackBytes x ∨ c.a.data x → rights.read x 1
  byteWrites : ∀ x, c.owned x → rights.write x 1
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  linkWrite : rights.write (c.frame-8) 8
  rightsCode : CodeRights rights c.base
  phaseRead : ∀ a, c.a.readable a 4 → rights.read a 4
  linkRead : rights.read (c.frame-8) 8
  target : ∀ d ∈ ([101, 300, 336, 341, 361, 367, 371, 431, 520, 528, 576, 582, 586, 683, 733, 737] : List Nat), canonical (c.base+word d) = true
  peerIndexPC : canonical c.peerIndex = true
  peerIndexRet : canonical (c.base+83) = true
  paramsPC : canonical c.params = true
  paramsRet : canonical (c.base+146) = true
  cellPC : canonical c.cell = true
  cellRet : canonical (c.base+222) = true
  countPC : canonical c.count = true
  countRet : canonical (c.base+631) = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

def retained (s : Cpu) :=
  (s.fsBase,s.gsBase,s.mmx,(((((s.xmm.set .x0 0).set .x1 0).set .x2 0).set .x3 0).set .x4 0),
    s.mxcsr &&& 0xffffffc0#32)

def kept (s t : Cpu) := retained t = retained s

end Libp2p.PeerScore.X86_64
