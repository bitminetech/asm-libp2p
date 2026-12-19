import Requirements.PbNextARM64Equal
import Requirements.MeshRemoveARM64Equal
import Models.ShuffleGeometry
import Models.CtlPruneARM64Contract

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-128
def Call.io (c : Call) := c.frame+80
def Call.decoder (c : Call) := c.base-47936
def Call.remove (c : Call) := c.base-67024
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88 ∨ x = c.frame+96 ∨ x = c.frame+104 ∨ x = c.frame+112 ∨ x = c.frame+120
def Call.nested (c : Call) := covers (c.frame-32) 32
def Call.stackBytes (c : Call) := covers (c.frame-32) 160
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.request ∨ x = c.a.request+8 ∨ x = c.a.request+16 ∨
  x = c.a.request+24 ∨ x = c.a.request+32 ∨
  (∃ j, j < c.a.q.count ∧ (x = c.a.topic j ∨ x = c.a.topic j+16 ∨ x = c.a.cell j ∨ x = c.a.cell j+16))
def Call.byteRead (c : Call) (x : Word) :=
  (∃ j, j < c.a.q.input.length ∧ x = c.a.cursor j) ∨
  ∃ i, i < c.a.q.count ∧ ∃ j, j < (c.a.q.row i).name.length ∧ x = c.a.topic i+32+word j
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ ∃ j, target c.a.q = some j ∧ x = c.a.cell j+16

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
  request : s.readReg64 .x1 = c.a.request
  topics : s.readReg64 .x2 = c.a.topics
  cells : s.readReg64 .x3 = c.a.cells
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 160 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 67024 ≤ c.base.toNat
  upper : c.base.toNat + 420 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 128 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 420 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 420 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  byteReads : ∀ x, c.byteRead x → s.mem.canRead x 1 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0
  scanEnvironment : ∀ n, n ≤ c.a.q.input.length → ∀ t : State, Same c s t.mem →
    t.pc = c.decoder → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+92 →
    t.readReg64 .x0 = c.a.chunk n → t.readReg64 .x1 = c.io →
    PbNext.Valid (next c.a.q n) →
    PbNext.Inputs t.mem.read8 t.mem.read64 (c.a.chunk n) c.io (next c.a.q n) →
    PbNext.ARM64.CallBoundary c.decoder t (next c.a.q n)
  removeEnvironment : ∀ i, target c.a.q = some i → ∀ t : State, Same c s t.mem →
    t.pc = c.remove → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+372 →
    t.readReg64 .x0 = c.a.cell i → t.readReg64 .x1 = c.a.topic i →
    t.readReg64 .x2 = c.a.request+32 → t.readReg64 .x3 = c.a.request+40 →
    MeshRemove.valid (c.a.q.row i).mesh →
    MeshRemove.Inputs t.mem.read64 (c.a.cell i) (c.a.topic i) (c.a.request+32) (c.a.request+40) (c.a.q.row i).mesh →
    MeshRemove.ARM64.CallBoundary c.remove t (c.a.q.row i).mesh

end Libp2p.CtlPrune.ARM64
