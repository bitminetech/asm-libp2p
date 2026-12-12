import Models.QStreamBindRISCV64RAM
import Models.RISCV64Placement
import Reference.QStreamBind

namespace Libp2p.QStreamBind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x12 | .x13 | .x14 => true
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
  input : Address
  stop : Address
  binding : Binding

def Call.countAddress (c : Call) : Address := c.state + 1320#64
def Call.startAddress (c : Call) : Address := c.state + 1312#64
def Call.mapFieldAddress (c : Call) : Address := c.state + 1488#64
def Call.handleAddress (c : Call) : Address :=
  c.state + BitVec.ofNat 64 (handleOffset c.binding.geometry c.binding.index)
def Call.mapAddress (c : Call) : Address :=
  c.state + BitVec.ofNat 64 (mapOffset c.binding.map c.binding.handle)

def Readable (c : Call) (address : Address) (size : Nat) : Prop :=
  size = 8 ∧ (address = c.input ∨ address = c.input + 8#64 ∨
    address = c.countAddress ∨ address = c.startAddress ∨ address = c.mapFieldAddress)

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stateValid : (⟨c.state, c.binding.extent⟩ : Region).Valid
  inputValid : (⟨c.input, bindingBytes⟩ : Region).Valid
  stateReadable : ∀ i < c.binding.extent, p.readable (c.state + BitVec.ofNat 64 i)
  inputReadable : ∀ i < bindingBytes, p.readable (c.input + BitVec.ofNat 64 i)
  initialState : s.regs.get? .x10 = some c.state
  initialInput : s.regs.get? .x11 = some c.input
  handleWord : word p s c.input = c.binding.handle
  slotWord : word p s (c.input + 8#64) = BitVec.ofNat 64 c.binding.slot
  countWord : word p s c.countAddress = BitVec.ofNat 64 c.binding.geometry.count
  startWord : word p s c.startAddress = BitVec.ofNat 64 c.binding.geometry.start
  mapWord : word p s c.mapFieldAddress = BitVec.ofNat 64 c.binding.map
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
  writeHandle : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.handleAddress (p.physical c.handleAddress)
  writeMap : ∀ t, Stable p s t → c.binding.key < c.binding.geometry.count →
    OrdinaryU32Write t c.mapAddress (p.physical c.mapAddress)
  handleContiguous : ∀ i < 8, p.physical (c.handleAddress + BitVec.ofNat 64 i) =
    p.physical c.handleAddress + BitVec.ofNat 64 i
  mapContiguous : ∀ i < 4, p.physical (c.mapAddress + BitVec.ofNat 64 i) =
    p.physical c.mapAddress + BitVec.ofNat 64 i
  ordinaryHandle : ∀ i < 8, p.ordinary (p.physical c.handleAddress + BitVec.ofNat 64 i)
  ordinaryMap : c.binding.key < c.binding.geometry.count →
    ∀ i < 4, p.ordinary (p.physical c.mapAddress + BitVec.ofNat 64 i)
  separateHandleCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.handleAddress + BitVec.ofNat 64 j
  separateMapCode : ∀ i < executableExtent, ∀ j < 4,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.mapAddress + BitVec.ofNat 64 j
  separateHandleRead : ∀ a, Readable c a 8 → ∀ i < 8, ∀ j < 8,
    p.physical (a + BitVec.ofNat 64 i) ≠ p.physical c.handleAddress + BitVec.ofNat 64 j
  separateHandleReturn : ∀ i < 2, ∀ j < 8,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.handleAddress + BitVec.ofNat 64 j
  separateMapReturn : ∀ i < 2, ∀ j < 4,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.mapAddress + BitVec.ofNat 64 j

def path (c : Call) : List (Fin 21) :=
  [0, 1, 2, 3, 4, 5, 6, 7] ++
    (if c.binding.writesMap then [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] else []) ++ [19, 20]

def expectedEvent (c : Call) (site : Fin 21) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (false, c.input, 8)
    | 1 => some (false, c.input + 8#64, 8)
    | 3 => some (true, c.handleAddress, 8)
    | 6 => some (false, c.countAddress, 8)
    | 8 => some (false, c.startAddress, 8)
    | 14 => some (false, c.mapFieldAddress, 8)
    | 18 => some (true, c.mapAddress, 4)
    | _ => none⟩

end Libp2p.QStreamBind.RISCV64
