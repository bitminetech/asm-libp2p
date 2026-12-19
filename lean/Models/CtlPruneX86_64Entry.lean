import Requirements.PbNextX86_64Equal
import Requirements.MeshRemoveX86_64Equal
import Models.CtlPruneX86_64Contract

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word

def Call.frame (c : Call) := c.stack-136
def Call.io (c : Call) := c.frame+80
def Call.decoder (c : Call) := c.base-55984
def Call.remove (c : Call) := c.base-76320
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame+80 ∨ x = c.frame+88 ∨ x = c.frame+96 ∨ x = c.frame+104 ∨ x = c.frame+112 ∨ x = c.frame+120 ∨ x = c.frame-8
def Call.nested (c : Call) := covers (c.frame-40) 40
def Call.stackBytes (c : Call) := covers (c.frame-40) 176
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ x = c.a.request ∨ x = c.a.request+8 ∨ x = c.a.request+16 ∨
  x = c.a.request+24 ∨ x = c.a.request+32 ∨
  (∃ j, j < c.a.q.count ∧ (x = c.a.topic j ∨ x = c.a.topic j+16 ∨ x = c.a.cell j ∨ x = c.a.cell j+16)) ∨ x = c.stack
def Call.byteRead (c : Call) (x : Word) :=
  (∃ j, j < c.a.q.input.length ∧ x = c.a.cursor j) ∨
  ∃ i, i < c.a.q.count ∧ ∃ j, j < (c.a.q.row i).name.length ∧ x = c.a.topic i+32+word j
def Call.writable (c : Call) (x : Word) :=
  c.localWord x ∨ ∃ j, CtlPrune.target c.a.q = some j ∧ x = c.a.cell j+16

def peek (m : Mem) := m.readSize .q
def poke (m : Mem) := m.writeSize .q
def imageAt (b : Word) (m : Mem) := ImageLoaded b m

def Same (c : Call) (s : Cpu) (m : Mem) :=
  ∀ x, ¬c.owned x → m.read x = s.mem.read x

structure Boundary (rights : Rights) (c : Call) (s : Cpu) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (read s.mem) s.mem.read
  start : s.rip = c.base
  live : s.ms = none
  input : s.regs.rdi = c.a.input
  request : s.regs.rsi = c.a.request
  topics : s.regs.rdx = c.a.topics
  cells : s.regs.rcx = c.a.cells
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 176 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 76320 ≤ c.base.toNat
  upper : c.base.toNat + 451 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 136 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 451 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 451 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  byteReads : ∀ x, c.byteRead x → rights.read x 1
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([260, 204, 66, 239, 441, 360, 377, 334, 302, 409] : List Nat), canonical (c.base+word d) = true
  decoderPC : canonical c.decoder = true
  removePC : canonical c.remove = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x
  scanEnvironment : ∀ n, n ≤ c.a.q.input.length → ∀ t : Cpu, Same c s t.mem →
    t.rip = c.decoder → t.ms = none → t.regs.rsp = c.frame-8 →
    ret t = c.base+107 →
    t.regs.rdi = c.a.chunk n → t.regs.rsi = c.io →
    PbNext.Valid (next c.a.q n) →
    PbNext.Inputs t.mem.read (read t.mem) (c.a.chunk n) c.io (next c.a.q n) →
    PbNext.X86_64.Boundary rights c.decoder t (next c.a.q n)
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  removeEnvironment : ∀ i, CtlPrune.target c.a.q = some i → ∀ t : Cpu, Same c s t.mem →
    t.rip = c.remove → t.ms = none → t.regs.rsp = c.frame-8 →
    ret t = c.base+409 →
    t.regs.rdi = c.a.cell i → t.regs.rsi = c.a.topic i →
    t.mxcsr &&& 0xffc0#32 = s.mxcsr &&& 0xffc0#32 →
    t.regs.rdx = c.a.request+32 → t.regs.rcx = c.a.request+40 →
    MeshRemove.valid (c.a.q.row i).mesh →
    MeshRemove.Inputs (read t.mem) (c.a.cell i) (c.a.topic i) (c.a.request+32) (c.a.request+40) (c.a.q.row i).mesh →
    MeshRemove.X86_64.Boundary rights c.remove t (c.a.q.row i).mesh

end Libp2p.CtlPrune.X86_64
