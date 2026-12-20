import Requirements.RpcPartial
import Requirements.PbNextARM64Equal
import Requirements.HashARM64Equal
import Requirements.TopicFindARM64Equal
import Requirements.ActionReserveARM64Equal
import Models.ShuffleGeometry
import Models.RpcPartialARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-496
def Call.nextField (c : Call) := c.base-31712
def Call.nextFieldRet (c : Call) := c.base+192
def Call.digest (c : Call) := c.base-114320
def Call.digestRet (c : Call) := c.base+444
def Call.find (c : Call) := c.base-67696
def Call.findRet (c : Call) := c.base+460
def Call.reserve (c : Call) := c.base-113088
def Call.reserveRet (c : Call) := c.base+648
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 0 ≤ j ∧ j < 496 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-4096) 4096
def Call.stackBytes (c : Call) := covers (c.frame-4096) 4592
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.readWord x
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.editWord x

def peek (m : Memory) := m.read64
def poke (m : Memory) := m.write64
def imageAt (b : Word) (m : Memory) := HasImage b m

def Same (c : Call) (s : State) (m : Memory) :=
  Shuffle.Delta c.owned s.mem m

structure Boundary (c : Call) (s : State) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a s.mem.read64 s.mem.read8
  start : s.pc = c.base
  live : s.status = .Running
  state : s.readReg64 .x0 = c.a.state
  input : s.readReg64 .x1 = c.a.input
  actions : s.readReg64 .x2 = c.a.actions
  retained : s.readReg64 .x3 = c.a.retained
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 4592 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 114320 ≤ c.base.toNat
  upper : c.base.toNat + 824 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 496 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 824 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 824 c.caller
  code : imageAt c.base s.mem
  byteReads : ∀ x, c.stackBytes x ∨ c.a.data x → s.mem.canRead x 1 = true
  byteWrites : ∀ x, c.owned x → s.mem.canWrite x 1 = true
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0

end Libp2p.RpcPartial.ARM64
