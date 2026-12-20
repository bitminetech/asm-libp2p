import Requirements.PeerScore
import Requirements.PeerIdxARM64Equal
import Requirements.ParamsARM64Equal
import Requirements.PeerTopicAtARM64Equal
import Requirements.IpCountARM64Equal
import Models.ScoreMeshLeaveARM64Contract
import Models.ShuffleGeometry
import Models.PeerScoreARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-160
def Call.peerIndex (c : Call) := c.base-27584
def Call.params (c : Call) := c.base-80
def Call.cell (c : Call) := c.base-27456
def Call.count (c : Call) := c.base+560
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 0 ≤ j ∧ j < 160 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.stackBytes (c : Call) := covers c.frame 160
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ covers c.a.output 8 x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.readable x 8
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.output

def peek (m : Memory) := m.read64
def poke (m : Memory) := m.write64
def imageAt (b : Word) (m : Memory) := HasImage b m

def Same (c : Call) (s : State) (m : Memory) :=
  Shuffle.Delta c.owned s.mem m

structure Boundary (c : Call) (s : State) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a s.mem.read64 s.mem.read32
  start : s.pc = c.base
  live : s.status = .Running
  state : s.readReg64 .x0 = c.a.state
  peer : s.readReg64 .x1 = c.a.peer
  now : s.readReg64 .x2 = c.a.now
  output : s.readReg64 .x3 = c.a.output
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 160 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 27584 ≤ c.base.toNat
  upper : c.base.toNat + 556 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 556 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 556 c.caller
  code : imageAt c.base s.mem
  byteReads : ∀ x, c.stackBytes x ∨ c.a.data x → s.mem.canRead x 1 = true
  byteWrites : ∀ x, c.owned x → s.mem.canWrite x 1 = true
  phase : ∀ a, c.a.readable a 4 → s.mem.canRead a 4 = true
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0


def retained (s : State) := { ScoreMeshLeave.ARM64.retained s with sp := 0 }
def kept (s t : State) :=
  retained t = retained s ∧ t.readReg64 .x18 = s.readReg64 .x18 ∧
  (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 → t.readVReg128 j = s.readVReg128 j)


end Libp2p.PeerScore.ARM64
