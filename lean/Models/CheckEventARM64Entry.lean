import Requirements.CheckEvent
import Requirements.CheckAddrARM64Equal
import Models.CheckEventARM64Contract
import Models.ShuffleGeometry

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-16
def Call.addr (c : Call) := c.base+1264
def Call.resume (c : Call) := c.base+1248
def Call.localWord (c : Call) (x : Word) := x = c.frame ∨ x = c.frame+8
def Call.stackBytes (c : Call) := covers c.frame 16
def Call.owned (c : Call) := c.stackBytes
def Call.readable (c : Call) (x : Word) := c.localWord x ∨ c.a.readable x
def Call.byteRead (c : Call) := covers c.a.input c.a.q.extent.toNat
def Call.writable (c : Call) := c.localWord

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
  input : s.readReg64 .x0 = c.a.input
  bound : s.readReg64 .x1 = c.a.bound
  state : s.readReg64 .x2 = c.a.state
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 16 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  upper : c.base.toNat + 1304 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  childApart : ∀ x, c.owned x → ¬covers c.addr 40 x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 1256 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 1256 c.caller
  child : CheckAddr.ARM64.HasImage c.addr s.mem
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  byteReads : ∀ x, c.byteRead x → s.mem.canRead x 1 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0

end Libp2p.CheckEvent.ARM64
