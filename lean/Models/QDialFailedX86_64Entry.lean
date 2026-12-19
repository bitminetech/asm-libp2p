import Requirements.QDialFailed
import Requirements.ConnX86_64Equal
import Requirements.QReasonX86_64Equal
import Requirements.ConnTeardownX86_64Equal
import Requirements.ConnFreeX86_64Equal
import Models.QDialFailedX86_64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

instance connectionPlacement : Conn.X86_64.Placement := ⟨-64,by decide +kernel⟩

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-72
def Call.search (c : Call) := c.base-81488
def Call.searchRet (c : Call) := c.base+34
def Call.reason (c : Call) := c.base-1232
def Call.reasonRet (c : Call) := c.base+102
def Call.teardown (c : Call) := c.base+31472
def Call.teardownRet (c : Call) := c.base+127
def Call.release (c : Call) := c.base-56272
def Call.releaseRet (c : Call) := c.base+142
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 16 ≤ j ∧ j < 64 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-3072) 3072
def Call.stackBytes (c : Call) := covers (c.frame-3072) 3144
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
  space : 3144 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 81488 ≤ c.base.toNat
  upper : c.base.toNat + 154 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 72 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 154 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 154 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  linkWrite : rights.write (c.frame-8) 8
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([142] : List Nat), canonical (c.base+word d) = true
  searchPC : canonical c.search = true
  reasonPC : canonical c.reason = true
  teardownPC : canonical c.teardown = true
  releasePC : canonical c.release = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

end Libp2p.QDialFailed.X86_64
