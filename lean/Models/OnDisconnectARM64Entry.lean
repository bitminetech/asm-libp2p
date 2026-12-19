import Requirements.OnDisconnect
import Requirements.PeerARM64Equal
import Requirements.PeerOtherARM64Equal
import Requirements.ConnCloseARM64Equal
import Models.ShuffleGeometry
import Models.OnDisconnectARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

instance peerPlacement : Peer.ARM64.Placement := ⟨-208,by decide +kernel⟩

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-96
def Call.search (c : Call) := c.base-24208
def Call.searchRet (c : Call) := c.base+32
def Call.other (c : Call) := c.base+5280
def Call.otherRet (c : Call) := c.base+120
def Call.close (c : Call) := c.base+432
def Call.closeRet (c : Call) := c.base+160
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 0 ≤ j ∧ j < 96 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-3200) 3200
def Call.stackBytes (c : Call) := covers (c.frame-3200) 3296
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
  space : 3296 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 24208 ≤ c.base.toNat
  upper : c.base.toNat + 184 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 96 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 184 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 184 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0

end Libp2p.OnDisconnect.ARM64
