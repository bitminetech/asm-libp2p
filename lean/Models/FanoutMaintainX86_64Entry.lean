import Models.FanoutMaintainX86_64Contract
import Requirements.CandidatesX86_64Equal
import Requirements.ShuffleX86_64Equal

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

abbrev Relocation := Shuffle.X86_64.Relocation

structure Call where
  base : Word
  a : Args
  stack : Word
  caller : Word
  d : Relocation
  r : Relocation
  f : Relocation

def Call.frame (c : Call) := c.stack-88
def Call.rangePtr (c : Call) := c.frame+64
def Call.candidates (c : Call) := c.base-8864
def Call.shuffle (c : Call) := c.base-72240
def Call.localWord (c : Call) (x : Word) :=
  x = c.frame ∨ x = c.frame+8 ∨ x = c.frame+16 ∨ x = c.frame+24 ∨ x = c.frame+32 ∨ x = c.frame+40 ∨ x = c.frame+48 ∨ x = c.frame+56 ∨ x = c.frame+64 ∨ x = c.frame+72 ∨ x = c.frame-8
def Call.nested (c : Call) := covers (c.frame-688) 688
def Call.stackBytes (c : Call) := covers (c.frame-688) 776
def Call.owned (c : Call) (x : Word) := c.stackBytes x ∨ c.a.writes x
def Call.readable (c : Call) (x : Word) :=
  c.localWord x ∨ c.a.control x ∨ x = c.a.topic+296 ∨ x = c.a.topic+304 ∨
  x = c.a.topic+8 ∨ x = c.a.topic+312 ∨ x = c.a.topic+288 ∨
  (∃ j, j < c.a.q.count ∧ x = c.a.flags j) ∨ x = c.stack
def Call.writable (c : Call) (x : Word) := c.localWord x ∨ c.a.edit x

def peek (m : Mem) := m.readSize .q
def poke (m : Mem) := m.writeSize .q
def imageAt (b : Word) (m : Mem) := ImageLoaded b m

def Same (c : Call) (s : Cpu) (m : Mem) :=
  ∀ x, ¬c.owned x → m.read x = s.mem.read x

structure Boundary (rights : Rights) (c : Call) (s : Cpu) : Prop where
  geometry : Geometry c.a
  inputs : Inputs c.a (byteView s.mem).read64 (byteView s.mem).read32 (byteView s.mem).read8
  start : s.rip = c.base
  live : s.ms = none
  peers : s.regs.rdi = c.a.peers
  column : s.regs.rsi = c.a.column
  transfer : s.regs.rdx = c.a.transfer
  list : s.regs.rcx = c.a.list
  topic : s.regs.r8 = c.a.topic
  drbg : s.regs.r9 = c.a.drbg
  sp : s.regs.rsp = c.stack
  link : ret s = c.caller
  space : 776 ≤ c.stack.toNat
  alignment : c.stack.toNat % 16 = 8
  aligned : c.frame.toNat % 16 = 0
  lower : 72240 ≤ c.base.toNat
  upper : c.base.toNat + 421 ≤ 2^64
  stackApart : ∀ x, c.stackBytes x → ¬c.a.data x
  slot : ∀ x, c.localWord x → ∀ y, covers x 8 y → c.stackBytes y
  splitStack : ∀ x, covers c.frame 88 x → ¬c.nested x
  isolated : ∀ x, c.localWord x → ∀ y, c.localWord y → x ≠ y → disjoint y 8 x 8
  apart : ∀ x, c.owned x → ¬covers c.base 421 x ∧ ¬covers c.caller 1 x
  outside : ¬covers c.base 421 c.caller
  code : imageAt c.base s.mem
  reads : ∀ a, c.readable a → rights.read a 8
  writes : ∀ a, c.writable a → rights.write a 8
  items : ∀ j, j < c.a.q.count → rights.read (c.a.item j) 4
  rightsCode : CodeRights rights c.base
  target : ∀ d ∈ ([115,120,190,166,224,192,414,359,382] : List Nat), canonical (c.base+word d) = true
  candidatesPC : canonical c.candidates = true
  shufflePC : canonical c.shuffle = true
  resume : canonical c.caller = true
  returnSpan : c.stack.toNat + 8 ≤ 2^64
  returnApart : ∀ x, c.owned x → ¬covers c.stack 8 x
  scanEnvironment : ∀ (t : Cpu) (q : Candidates.Request) (k : Word), Same c s t.mem →
    t.rip = c.candidates → t.ms = none → t.regs.rsp = c.frame-8 →
    ret t = k → (k = c.base+275 ∨ k = c.base+120) →
    t.regs.rdi = c.a.peers → t.regs.rsi = c.a.column →
    t.regs.rdx = c.a.transfer → t.regs.rcx = c.a.list →
    (q = initial c.a.q ∨ q = intake c.a.q) → Candidates.Valid q →
    Candidates.Inputs (byteView t.mem).read64 (byteView t.mem).read32 c.a.peers c.a.column q →
    Candidates.Transfer (byteView t.mem).read64 c.a.transfer q →
    Candidates.X86_64.Boundary rights c.candidates t q
  drawEnvironment : ∀ t : Cpu, Same c s t.mem →
    t.rip = c.shuffle → t.ms = none → t.regs.rsp = c.frame-8 →
    ret t = c.base+317 → t.regs.rdi = c.a.list →
    t.regs.rsi = c.rangePtr → t.regs.rdx = c.a.drbg →
    (byteView t.mem).read64 c.rangePtr = 0 → (byteView t.mem).read64 (c.rangePtr+8) = word (pool c.a.q).length →
    Shuffle.X86_64.Entry c.shuffle c.d c.r c.f t ∧
    (∀ x, (Shuffle.X86_64.buffers c.shuffle c.d c.r c.f t).Scratch x → c.nested x)

end Libp2p.FanoutMaintain.X86_64
