import Models.MsIsRISCV64
import Reference.MsIs
import Requirements.ByteComparisonRISCV64Equal
import Proofs.MplexHeaderRISCV64Frame

noncomputable section

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Observation granulesAt Machine)
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (DecodeProfile OrdinaryWordWrite)

structure Call where
  base : Address
  record : Address
  right : Address
  length : Address
  out : Address
  stack : Address
  returnPC : Address
  held : BitVec 64
  header : BitVec 64
  count : BitVec 64

def Call.stackBase (c : Call) : Address := c.stack - 80
def Call.job (c : Call) : Address := c.stack - 64
def Call.slot (c : Call) (i : Nat) : Address := c.stackBase + BitVec.ofNat 64 (8 * i)
def Call.left (c : Call) : Address := c.record + 24
def Call.frame (c : Call) : Region := ⟨c.stackBase, 80⟩
def Call.recordRegion (c : Call) : Region := ⟨c.record, 160⟩
def Call.leftRegion (c : Call) : Region := ⟨c.left, bufferBytes⟩
def Call.rightRegion (c : Call) : Region :=
  ⟨c.right, if c.count.toNat ≤ maximumComparedBytes then c.count.toNat else 0⟩
def Call.lengthRegion (c : Call) : Region := ⟨c.length, 8⟩
def Call.outputRegion (c : Call) : Region := ⟨c.out, 8⟩
def Call.text (c : Call) : Region := ⟨c.base, executableExtent⟩
def Call.compareText (c : Call) : Region :=
  ⟨callee c.base, ByteComparison.RISCV64.executableExtent⟩
def Call.equalText (c : Call) : Region :=
  ⟨ByteComparison.RISCV64.callee (callee c.base), ByteEquality.RISCV64.executableExtent⟩
def Call.returnText (c : Call) : Region := ⟨c.returnPC, 2⟩
def Call.code (c : Call) : List Region := [c.text, c.compareText, c.equalText]
def Call.inputs (c : Call) : List Region := [c.recordRegion, c.rightRegion, c.lengthRegion]
def Call.protected (c : Call) : List Region := c.code ++ c.inputs ++
  [c.frame, c.outputRegion, c.returnText]
def Call.frameWord (c : Call) (addr : Address) : Prop := ∃ i : Fin 10, addr = c.slot i.val
def Call.readable (c : Call) (addr : Address) : Prop :=
  c.frameWord addr ∨ addr = c.length ∨ addr = c.record + 8 ∨ addr = c.record + 16
def Call.writable (c : Call) (addr : Address) : Prop := c.frameWord addr ∨ addr = c.out

def result (p : Placement) (c : Call) (s : Machine) : Address :=
  if isMatch c.held.toNat c.header.toNat c.count.toNat
      (ByteEquality.RISCV64.snapshot p s c.left bufferBytes)
      (ByteEquality.RISCV64.snapshot p s c.right c.rightRegion.size) then 1 else 0

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x28 | .x10 | .x11 | .x12
  | .x13 | .x14 | .x15 | .x16 | .x17 | .x29 => true
  | _ => false

structure Stable (p : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  recordArg : s.regs.get? .x10 = some c.record
  rightArg : s.regs.get? .x11 = some c.right
  lengthArg : s.regs.get? .x12 = some c.length
  outputArg : s.regs.get? .x13 = some c.out
  stackReg : s.regs.get? .x2 = some c.stack
  link : s.regs.get? .x1 = some c.returnPC
  valid : ∀ r ∈ c.protected, r.Valid
  stackLower : 80 ≤ c.stack.toNat
  stackAligned : c.stack.toNat % 16 = 0
  abiAligned : ∀ a ∈ [c.record, c.right, c.length, c.out], a.toNat % 8 = 0
  codeAligned : ∀ r ∈ c.code, r.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.returnPC 0 = 0#1
  returnExecutable : p.executable c.returnPC
  resumeExecutable : p.executable (resume c.base)
  returnAway : ∀ r ∈ c.code, ¬ r.Contains c.returnPC
  codeApart : c.code.Pairwise Region.Disjoint
  codePhysical : c.code.Pairwise (physicalApart p)
  framePrivate : ∀ r ∈ c.code ++ c.inputs ++ [c.outputRegion, c.returnText], physicalApart p c.frame r
  outputPrivate : ∀ r ∈ c.code ++ c.inputs ++ [c.returnText], physicalApart p c.outputRegion r
  injectiveFrame : ∀ a b, c.frame.Contains a → c.frame.Contains b → a ≠ b → p.physical a ≠ p.physical b
  wrapper : ImageMapped (p.view s) c.base
  compare : ByteComparison.RISCV64.ImageMapped (p.view s) (callee c.base)
  equal : ByteEquality.RISCV64.ImageMapped (p.view s) (ByteComparison.RISCV64.callee (callee c.base))
  countWord : mappedBytes (p.view s) c.length 8 = c.count
  heldWord : mappedBytes (p.view s) (c.record + 8) 8 = c.held
  headerWord : mappedBytes (p.view s) (c.record + 16) 8 = c.header
  profile : ∀ t, Stable p s t → DecodeProfile t
  userRAM : ∀ t, Stable p s t → Libp2p.Copy.RISCV64.UserRAM t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    (∃ r ∈ c.code, Span r a n) →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, c.readable a → ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  mappedData : ∀ t, Stable p s t → ∀ a n, (n = 1 ∨ n = 8) →
    (∃ r ∈ [c.frame, c.leftRegion, c.rightRegion], Span r a n) →
    (n = 8 → a.toNat % 8 = 0) →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  unmasked : ∀ t, Stable p s t → ∀ a,
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  write : ∀ t, Stable p s t → ∀ a, c.writable a → OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i
  ordinary : ∀ a, c.writable a → ∀ i < 8, p.ordinary (p.physical a + BitVec.ofNat 64 i)

def PeerSafe (c : Call) (p : Placement) (physical : Address) : Prop :=
  p.ordinary physical ∧ ∀ r ∈ c.protected, ∀ a, r.Contains a → p.physical a ≠ physical

def wrapperEvent (c : Call) (i : Fin 24) : Observation :=
  let pc := sitePC c.base i
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => some (true, c.slot 8, 8)
    | 2 => some (false, c.length, 8)
    | 3 => some (true, c.out, 8)
    | 6 => some (false, c.record + 16, 8)
    | 7 => some (false, c.record + 8, 8)
    | 10 => some (true, c.slot 2, 8)
    | 11 => some (true, c.slot 3, 8)
    | 12 => some (true, c.slot 4, 8)
    | 13 => some (true, c.slot 5, 8)
    | 14 => some (true, c.slot 6, 8)
    | 15 => some (true, c.slot 7, 8)
    | 21 => some (false, c.slot 8, 8)
    | _ => none⟩

def observed (c : Call) (i : Fin 24) (s : Machine) : Observation :=
  let pc := sitePC c.base i
  let stack := s.regs.get? .x2
  ⟨pc, granulesAt pc (siteAt i).encoding,
    match i.val with
    | 1 => stack.map fun a => (true, a + 48, 8)
    | 2 => (s.regs.get? .x12).map fun a => (false, a, 8)
    | 3 => (s.regs.get? .x13).map fun a => (true, a, 8)
    | 6 => (s.regs.get? .x10).map fun a => (false, a + 16, 8)
    | 7 => (s.regs.get? .x10).map fun a => (false, a + 8, 8)
    | 10 => stack.map fun a => (true, a, 8)
    | 11 => stack.map fun a => (true, a + 8, 8)
    | 12 => stack.map fun a => (true, a + 16, 8)
    | 13 => stack.map fun a => (true, a + 24, 8)
    | 14 => stack.map fun a => (true, a + 32, 8)
    | 15 => stack.map fun a => (true, a + 40, 8)
    | 21 => stack.map fun a => (false, a + 48, 8)
    | _ => none⟩

def compareInputs (c : Call) : List Region := [⟨c.job,40⟩, c.leftRegion, c.rightRegion]

def compareDescriptor (c : Call) : ByteComparison.RISCV64.Descriptor :=
  ⟨⟨136,c.header,c.count,0,c.held-c.header⟩,c.count⟩

abbrev Peer := Address × BitVec 8

end Libp2p.MsIs.RISCV64
