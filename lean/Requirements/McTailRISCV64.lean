import Models.McTailRISCV64
import Models.RISCV64Placement
import Reference.McTail

namespace Libp2p.McTail.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x12 | .x13 | .x14 | .x15 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Profile (s : Machine) : Prop :=
  (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
  (currentlyEnabled .Ext_M).run s = .ok true s ∧
  ∃ subset, (currentlyEnabled .Ext_Zmmul).run s = .ok subset s

def word (p : Placement) (s : Machine) (address : Address) : BitVec 64 :=
  mappedBytes (p.view s) address 8


structure Call where
  base : Address
  state : Address
  output : Fin 2 → Address
  stop : Address
  extent : Nat

def Call.indexField (c : Call) : Address := c.state + 1408
def Call.countField (c : Call) : Address := c.state + 1400
def Call.entriesField (c : Call) : Address := c.state + 1392
def Call.headField (c : Call) : Address := c.state + 1544
def Call.usedField (c : Call) : Address := c.state + 1552

def Call.strideField (c : Call) : Address := c.state + 1416

def Call.expected (c : Call) (p : Placement) (s : Machine) : Nat × Nat :=
  result (word p s c.entriesField).toNat (word p s c.countField).toNat
    (word p s c.strideField).toNat (word p s c.headField).toNat (word p s c.usedField).toNat

def Call.result (c : Call) (p : Placement) (s : Machine) (out : Fin 2) : Address :=
  BitVec.ofNat 64 (if out.val = 0 then (c.expected p s).1 else (c.expected p s).2)

def Readable (c : Call) (address : Address) (size : Nat) : Prop :=
  size = 8 ∧ (address = c.usedField ∨ address = c.headField ∨
    address = c.countField ∨ address = c.entriesField ∨ address = c.strideField)

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  layout : Layout c.extent (word p s c.entriesField).toNat (word p s c.countField).toNat
    (word p s c.indexField).toNat (word p s c.strideField).toNat (word p s c.headField).toNat (word p s c.usedField).toNat
  sizeWord : (word p s c.state).toNat = c.extent
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stateValid : (⟨c.state, c.extent⟩ : Region).Valid
  stateReadable : ∀ i < c.extent, p.readable (c.state + BitVec.ofNat 64 i)
  adjacentOutput : c.output 0 + 8 = c.output 1
  separateOutputs : ∀ i < 8, ∀ j < 8,
    p.physical (c.output 0) + BitVec.ofNat 64 i ≠ p.physical (c.output 1) + BitVec.ofNat 64 j
  outputValid : ∀ out, (⟨c.output out, 8⟩ : Region).Valid
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.stop
  stateAligned : c.state.toNat % 8 = 0
  outputAligned : ∀ out, (c.output out).toNat % 8 = 0
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, Readable c a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, Readable c a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ out,
    VarintLength.RISCV64.OrdinaryWordWrite t (c.output out) (p.physical (c.output out))
  contiguous : ∀ out, ∀ i < 8, p.physical (c.output out + BitVec.ofNat 64 i) =
    p.physical (c.output out) + BitVec.ofNat 64 i
  ordinaryOutput : ∀ out, ∀ i < 8, p.ordinary (p.physical (c.output out) + BitVec.ofNat 64 i)
  separateCode : ∀ out, ∀ i < executableExtent, ∀ j < 8,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical (c.output out) + BitVec.ofNat 64 j
  separateState : ∀ out, ∀ i < c.extent, ∀ j < 8,
    p.physical (c.state + BitVec.ofNat 64 i) ≠ p.physical (c.output out) + BitVec.ofNat 64 j
  separateReturn : ∀ out, ∀ i < 2, ∀ j < 8,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical (c.output out) + BitVec.ofNat 64 j
def path : List (Fin 19) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def expectedEvent (c : Call) (site : Fin 19) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (c.usedField, 8)
    | 1 => some (c.headField, 8)
    | 2 => some (c.countField, 8)
    | 7 => some (c.entriesField, 8)
    | 8 => some (c.strideField, 8)
    | 15 => some (c.output 0, 8)
    | 16 => some (c.output 1, 8)
    | _ => none⟩

end Libp2p.McTail.RISCV64
