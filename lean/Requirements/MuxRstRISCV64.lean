import Models.MuxRstRISCV64RAM
import Models.RISCV64Placement
import Reference.MuxRst

namespace Libp2p.MuxRst.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 => true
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
  (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

def word (p : Placement) (s : Machine) (address : Address) : BitVec 64 :=
  mappedBytes (p.view s) address 8


structure Call where
  base : Address
  state : Address
  input : Address
  stop : Address
  count : Word
  reset : ResetWord

def Call.slotAddress (c : Call) : Address := c.state + BitVec.ofNat 64 (slotOffset c.count)

inductive Readable (c : Call) : Address → Nat → Prop where
  | count : Readable c c.state 8
  | input : Readable c c.input 4

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stateValid : (⟨c.state, queueBytes⟩ : Region).Valid
  inputValid : (⟨c.input, inputBytes⟩ : Region).Valid
  stateReadable : ∀ i < queueBytes, p.readable (c.state + BitVec.ofNat 64 i)
  inputReadable : ∀ i < inputBytes, p.readable (c.input + BitVec.ofNat 64 i)
  initialState : s.regs.get? .x10 = some c.state
  initialInput : s.regs.get? .x11 = some c.input
  countWord : word p s c.state = c.count
  resetWord : mappedBytes (p.view s) c.input 4 = c.reset
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.stop
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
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
  writeCount : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.state (p.physical c.state)
  writeSlot : ∀ t, Stable p s t → hasRoom c.count = true →
    OrdinaryU32Write t c.slotAddress (p.physical c.slotAddress)
  countContiguous : ∀ i < 8, p.physical (c.state + BitVec.ofNat 64 i) =
    p.physical c.state + BitVec.ofNat 64 i
  slotContiguous : ∀ i < 4, p.physical (c.slotAddress + BitVec.ofNat 64 i) =
    p.physical c.slotAddress + BitVec.ofNat 64 i
  ordinaryCount : ∀ i < 8, p.ordinary (p.physical c.state + BitVec.ofNat 64 i)
  ordinarySlot : hasRoom c.count = true →
    ∀ i < 4, p.ordinary (p.physical c.slotAddress + BitVec.ofNat 64 i)
  separateCountCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.state + BitVec.ofNat 64 j
  separateSlotCode : ∀ i < executableExtent, ∀ j < 4,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.slotAddress + BitVec.ofNat 64 j
  stateInputApart : ∀ i < queueBytes, ∀ j < inputBytes,
    p.physical (c.state + BitVec.ofNat 64 i) ≠ p.physical (c.input + BitVec.ofNat 64 j)
  separateCountReturn : ∀ i < 2, ∀ j < 8,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.state + BitVec.ofNat 64 j
  separateSlotReturn : ∀ i < 2, ∀ j < 4,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.slotAddress + BitVec.ofNat 64 j

def path (c : Call) : List (Fin 12) :=
  if hasRoom c.count then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] else [0, 1, 2, 10, 11]

def expectedEvent (c : Call) (site : Fin 12) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (false, c.state, 8)
    | 3 => some (false, c.input, 4)
    | 7 => some (true, c.slotAddress, 4)
    | 9 => some (true, c.state, 8)
    | _ => none⟩

end Libp2p.MuxRst.RISCV64
