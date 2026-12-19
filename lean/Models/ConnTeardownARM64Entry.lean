import Requirements.ConnTeardown
import Requirements.StreamKillARM64Equal
import Requirements.PeerOtherARM64Equal
import Requirements.GossipPeerUpARM64Equal
import Requirements.PeerDownARM64Equal
import Requirements.ActionReserveARM64Equal
import Requirements.HeapFreeARM64Equal
import Models.ShuffleGeometry
import Models.ConnTeardownARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-240
def Call.kill (c : Call) := c.base-3120
def Call.killRet (c : Call) := c.base+356
def Call.search (c : Call) := c.base-76176
def Call.searchRet (c : Call) := c.base+456
def Call.restart (c : Call) := c.base-52048
def Call.restartRet (c : Call) := c.base+576
def Call.depart (c : Call) := c.base-17616
def Call.departRet (c : Call) := c.base+656
def Call.reserve (c : Call) := c.base-106160
def Call.reserveRet (c : Call) := c.base+732
def Call.release (c : Call) := c.base-107072
def Call.releaseRet (c : Call) := c.base+820
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 0 ≤ j ∧ j < 240 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-2048) 2048
def Call.stackBytes (c : Call) := covers (c.frame-2048) 2288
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
  inputs : Inputs c.a s.mem.read64
  start : s.pc = c.base
  live : s.status = .Running
  state : s.readReg64 .x0 = c.a.state
  input : s.readReg64 .x1 = c.a.input
  actions : s.readReg64 .x2 = c.a.actions
  now : s.readReg64 .x3 = c.a.now
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 2288 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 107072 ≤ c.base.toNat
  upper : c.base.toNat + 864 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 240 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 864 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 864 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0

end Libp2p.ConnTeardown.ARM64
