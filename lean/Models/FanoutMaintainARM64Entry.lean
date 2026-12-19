import Models.FanoutMaintainARM64Contract
import Requirements.CandidatesARM64Equal
import Requirements.ShuffleARM64Equal

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

abbrev Relocation := Shuffle.ARM64.Relocation

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word
  d : Relocation
  r : Relocation
  f : Relocation

def Call.frame (c : Call) := c.stack-96
def Call.rangePtr (c : Call) := c.frame+80
def Call.candidates (c : Call) := c.base-7264
def Call.shuffle (c : Call) := c.base-63664
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88
def Call.nested (c : Call) := covers (c.frame-608) 608
def Call.stackBytes (c : Call) := covers (c.frame-608) 704
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.control x ∨ x = c.a.topic+296 ∨ x = c.a.topic+304 ∨
  x = c.a.topic+8 ∨ x = c.a.topic+312 ∨ x = c.a.topic+288 ∨
  (∃ j, j < c.a.q.count ∧ x = c.a.flags j)
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ c.a.edit x

def peek (m : Memory) := m.read64
def poke (m : Memory) := m.write64
def imageAt (b : Word) (m : Memory) := HasImage b m

def Same (c : Call) (s : State) (m : Memory) :=
  Shuffle.Delta c.owned s.mem m

structure Boundary (c : Call) (s : State) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a s.mem.read64 s.mem.read32 s.mem.read8
  start : s.pc = c.base
  live : s.status = .Running
  peers : s.readReg64 .x0 = c.a.peers
  column : s.readReg64 .x1 = c.a.column
  transfer : s.readReg64 .x2 = c.a.transfer
  list : s.readReg64 .x3 = c.a.list
  topic : s.readReg64 .x4 = c.a.topic
  drbg : s.readReg64 .x5 = c.a.drbg
  sp : s.sp = c.stack
  link : s.readReg64 .lr = c.caller
  space : 704 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 0
  aligned : c.frame.toNat % 16 = 0
  lower : 63664 ≤ c.base.toNat
  upper : c.base.toNat + 364 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 96 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 364 x ∧ ¬covers c.caller 4 x
  outside : ¬covers c.base 364 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → s.mem.canRead a 8 = true
  writes : ∀ a, c.writable a → s.mem.canWrite a 8 = true
  items : ∀ j, j < c.a.q.count → s.mem.canRead (c.a.item j) 4 = true
  resume : s.mem.canExec c.caller 4 = true
  resumeAligned : c.caller.toNat % 4 = 0
  scanEnvironment : ∀ (t : State) (q : Candidates.Request) (k : Word), Same c s t.mem →
    t.pc = c.candidates → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = k → (k = c.base+240 ∨ k = c.base+100) →
    t.readReg64 .x0 = c.a.peers → t.readReg64 .x1 = c.a.column →
    t.readReg64 .x2 = c.a.transfer → t.readReg64 .x3 = c.a.list →
    (q = initial c.a.q ∨ q = intake c.a.q) → Candidates.Valid q →
    Candidates.Inputs t.mem.read64 t.mem.read32 c.a.peers c.a.column q →
    Candidates.Transfer t.mem.read64 c.a.transfer q →
    Candidates.ARM64.CallBoundary c.candidates t q
  drawEnvironment : ∀ t : State, Same c s t.mem →
    t.pc = c.shuffle → t.status = .Running → t.sp = c.frame →
    t.readReg64 .lr = c.base+264 → t.readReg64 .x0 = c.a.list →
    t.readReg64 .x1 = c.rangePtr → t.readReg64 .x2 = c.a.drbg →
    t.mem.read64 c.rangePtr = 0 → t.mem.read64 (c.rangePtr+8) = word (pool c.a.q).length →
    Shuffle.ARM64.Entry c.shuffle c.d c.r c.f t ∧
    (∀ x, (Shuffle.ARM64.buffers c.shuffle c.d c.r c.f t).Scratch x → c.nested x)

end Libp2p.FanoutMaintain.ARM64
