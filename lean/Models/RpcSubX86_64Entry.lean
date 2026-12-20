import Requirements.RpcSub
import Requirements.PbNextX86_64Equal
import Requirements.HashX86_64Equal
import Requirements.TopicFindX86_64Equal
import Requirements.PeerTopicX86_64Equal
import Requirements.MeshRemoveX86_64Equal
import Models.RpcSubX86_64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-648
def Call.nextField (c : Call) := c.base-32816
def Call.nextFieldRet (c : Call) := c.base+175
def Call.digest (c : Call) := c.base-119104
def Call.digestRet (c : Call) := c.base+521
def Call.find (c : Call) := c.base-71008
def Call.findRet (c : Call) := c.base+547
def Call.notify (c : Call) := c.base-60320
def Call.notifyRet (c : Call) := c.base+779
def Call.remove (c : Call) := c.base-53152
def Call.removeRet (c : Call) := c.base+1051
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
  lower : 119104 ≤ c.base.toNat
  upper : c.base.toNat + 1161 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 648 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 1161 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 1161 c.caller
  code : imageAt c.base s.mem
  byteReads : ∀ x, c.stackBytes x ∨ c.a.data x → rights.read x 1
  byteWrites : ∀ x, c.owned x → rights.write x 1
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  linkWrite : rights.write (c.frame-8) 8
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([120, 306, 335, 345, 378, 407, 467, 605, 641, 751, 886, 926, 951, 974, 1006, 1051, 1146, 1153] : List Nat), canonical (c.base+word d) = true
  nextFieldPC : canonical c.nextField = true
  digestPC : canonical c.digest = true
  findPC : canonical c.find = true
  notifyPC : canonical c.notify = true
  removePC : canonical c.remove = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

end Libp2p.RpcSub.X86_64
