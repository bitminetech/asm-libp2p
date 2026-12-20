import Requirements.RpcMsg
import Requirements.PbNextX86_64Equal
import Requirements.HashX86_64Equal
import Requirements.TopicFindX86_64Equal
import Requirements.ScoreInvalidX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.RpcMsgX86_64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-648
def Call.nextField (c : Call) := c.base-33984
def Call.nextFieldRet (c : Call) := c.base+180
def Call.digest (c : Call) := c.base-120272
def Call.digestRet (c : Call) := c.base+494
def Call.find (c : Call) := c.base-72176
def Call.findRet (c : Call) := c.base+520
def Call.invalid (c : Call) := c.base-26368
def Call.invalidRet (c : Call) := c.base+661
def Call.alloc (c : Call) := c.base-17904
def Call.allocRet (c : Call) := c.base+859
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 16 ≤ j ∧ j < 640 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-4096) 4096
def Call.stackBytes (c : Call) := covers (c.frame-4096) 4744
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
  inputs : Inputs c.a (read s.mem) s.mem.read
  start : s.rip = c.base
  live : s.ms = none
  state : s.regs.rdi = c.a.state
  input : s.regs.rsi = c.a.input
  actions : s.regs.rdx = c.a.actions
  now : s.regs.rcx = c.a.now
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 4744 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 120272 ≤ c.base.toNat
  upper : c.base.toNat + 1226 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 648 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 1226 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 1226 c.caller
  code : imageAt c.base s.mem
  byteReads : ∀ x, c.stackBytes x ∨ c.a.data x → rights.read x 1
  byteWrites : ∀ x, c.owned x → rights.write x 1
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  linkWrite : rights.write (c.frame-8) 8
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([125, 311, 353, 380, 440, 613, 666, 690, 730, 806, 904, 929, 1186, 1211, 1218] : List Nat), canonical (c.base+word d) = true
  nextFieldPC : canonical c.nextField = true
  digestPC : canonical c.digest = true
  findPC : canonical c.find = true
  invalidPC : canonical c.invalid = true
  allocPC : canonical c.alloc = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

end Libp2p.RpcMsg.X86_64
