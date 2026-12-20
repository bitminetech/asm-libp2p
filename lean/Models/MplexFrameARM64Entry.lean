import Requirements.MplexFrame
import Requirements.MuxFindARM64Equal
import Requirements.StreamNewARM64Equal
import Requirements.MuxRstARM64Equal
import Requirements.StreamIndexARM64Equal
import Requirements.MuxEndFrameARM64Equal
import Requirements.MuxErrorARM64Equal
import Models.ShuffleGeometry
import Models.MplexFrameARM64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-256
def Call.find (c : Call) := c.base-79456
def Call.findRet (c : Call) := c.base+152
def Call.create (c : Call) := c.base-86496
def Call.createRet (c : Call) := c.base+208
def Call.reset (c : Call) := c.base-79360
def Call.resetRet (c : Call) := c.base+268
def Call.slotIndex (c : Call) := c.base-86688
def Call.slotIndexRet (c : Call) := c.base+296
def Call.finishFrame (c : Call) := c.base-10896
def Call.finishFrameRet (c : Call) := c.base+744
def Call.fail (c : Call) := c.base-79312
def Call.failRet (c : Call) := c.base+768
def Call.localWord (c : Call) (x : Word) :=
  ∃ j : Nat, 0 ≤ j ∧ j < 256 ∧ j % 8 = 0 ∧ x = c.frame+word j
def Call.nested (c : Call) := covers (c.frame-4096) 4096
def Call.stackBytes (c : Call) := covers (c.frame-4096) 4352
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
  space : 4352 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 86688 ≤ c.base.toNat
  upper : c.base.toNat + 780 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 256 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 780 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 780 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0

end Libp2p.MplexFrame.ARM64
