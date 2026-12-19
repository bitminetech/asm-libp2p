import Requirements.OnUnsubscribe
import Requirements.PruneToARM64Equal
import Requirements.GSAnnounceARM64Equal
import Requirements.MeshRemoveARM64Equal
import Models.ShuffleGeometry
import Models.OnUnsubscribeARM64Contract

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-128
def Call.prune (c : Call) := c.base-30160
def Call.pruneRet (c : Call) := c.base+272
def Call.remove (c : Call) := c.base-27184
def Call.removeRet (c : Call) := c.base+296
def Call.announce (c : Call) := c.base-34384
def Call.announceRet (c : Call) := c.base+352
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88 ∨ x = c.frame+96 ∨ x = c.frame+104 ∨ x = c.frame+112 ∨ x = c.frame+120
def Call.nested (c : Call) := covers (c.frame-4096) 4096
def Call.stackBytes (c : Call) := covers (c.frame-4096) 4224
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.input+16 ∨ x = c.a.state+1352 ∨ x = c.a.state+1344 ∨
  (∃ i, i < c.a.q.count ∧ (x = c.a.topic i ∨ x = c.a.topic i+16 ∨ x = c.a.topic i+8 ∨
    x = c.a.topic i+312 ∨ x = c.a.topic i+288 ∨ x = c.a.topic i+296)) ∨
  (∃ i, active c.a.q i ∧ ∃ j, j < c.a.q.peers ∧ x = c.a.cell i j) ∨
  x = c.a.state+1328 ∨ x = c.a.state+1336 ∨ x = c.a.state+1360 ∨ x = c.a.now ∨ x = c.a.state+840
def Call.byteRead (c : Call) (x : Word) :=
  (∃ j, j < c.a.q.name.length ∧ x = c.a.cursor j) ∨
  ∃ i, i < c.a.q.count ∧ ∃ j, j < (c.a.q.topic i).name.length ∧ x = c.a.topic i+32+word j
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ ∃ i, active c.a.q i ∧ (x = c.a.topic i+8 ∨ x = c.a.topic i)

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
  state : s.readReg64 .x1 = c.a.state
  now : s.readReg64 .x2 = c.a.now
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 4224 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 34384 ≤ c.base.toNat
  upper : c.base.toNat + 404 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 128 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 404 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 404 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  byteReads : ∀ x, c.byteRead x → s.mem.canRead x 1 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0

end Libp2p.OnUnsubscribe.ARM64
