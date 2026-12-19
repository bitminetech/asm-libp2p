import Requirements.ConnTeardown
import Requirements.StreamKillX86_64Equal
import Requirements.PeerOtherX86_64Equal
import Requirements.GossipPeerUpX86_64Equal
import Requirements.PeerDownX86_64Equal
import Requirements.ActionReserveX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Models.ConnTeardownX86_64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-248
def Call.kill (c : Call) := c.base-3600
def Call.killRet (c : Call) := c.base+467
def Call.search (c : Call) := c.base-82240
def Call.searchRet (c : Call) := c.base+590
def Call.restart (c : Call) := c.base-57760
def Call.restartRet (c : Call) := c.base+710
def Call.depart (c : Call) := c.base-20432
def Call.departRet (c : Call) := c.base+810
def Call.reserve (c : Call) := c.base-113248
def Call.reserveRet (c : Call) := c.base+898
def Call.release (c : Call) := c.base-114192
def Call.releaseRet (c : Call) := c.base+992
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 16 ≤ j ∧ j < 240 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-2048) 2048
def Call.stackBytes (c : Call) := covers (c.frame-2048) 2296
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
  space : 2296 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 114192 ≤ c.base.toNat
  upper : c.base.toNat + 1055 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 248 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 1055 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 1055 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  linkWrite : rights.write (c.frame-8) 8
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([42, 351, 452, 472, 715, 815, 957] : List Nat), canonical (c.base+word d) = true
  killPC : canonical c.kill = true
  searchPC : canonical c.search = true
  restartPC : canonical c.restart = true
  departPC : canonical c.depart = true
  reservePC : canonical c.reserve = true
  releasePC : canonical c.release = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x

end Libp2p.ConnTeardown.X86_64
