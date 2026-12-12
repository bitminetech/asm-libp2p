import Models.QConnOfRISCV64
import Models.RISCV64Placement
import Reference.QConnOf

namespace Libp2p.QConnOf.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x11 | .x13 | .x14 | .x15 | .x16 | .x17 => true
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
  output : Address
  stop : Address
  lookup : Lookup

def Call.countAddress (c : Call) : Address := c.state + 1304#64
def Call.startAddress (c : Call) : Address := c.state + 1296#64
def Call.mapFieldAddress (c : Call) : Address := c.state + 1496#64
def Call.mapAddress (c : Call) : Address := c.state + BitVec.ofNat 64 c.lookup.mapOffset
def Call.rowAddress (c : Call) : Address := c.state + BitVec.ofNat 64 c.lookup.offset
def Call.phaseAddress (c : Call) : Address := c.rowAddress + 4#64
def Call.flagsAddress (c : Call) : Address := c.rowAddress + 8#64
def Call.handleAddress (c : Call) : Address := c.rowAddress + 1664#64

inductive Readable (c : Call) : Address → Nat → Prop where
  | input : Readable c c.input 8
  | count : Readable c c.countAddress 8
  | start : Readable c c.startAddress 8
  | map : Readable c c.mapFieldAddress 8
  | index : c.lookup.inMap → Readable c c.mapAddress 4
  | phase : c.lookup.inMap → c.lookup.inRows → Readable c c.phaseAddress 4
  | flags : c.lookup.inMap → c.lookup.inRows → c.lookup.active → Readable c c.flagsAddress 8
  | handle : c.lookup.inMap → c.lookup.inRows → c.lookup.active → c.lookup.quic → Readable c c.handleAddress 8

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stateValid : (⟨c.state, c.lookup.extent⟩ : Region).Valid
  inputValid : (⟨c.input, argumentBytes⟩ : Region).Valid
  outputValid : (⟨c.output, resultBytes⟩ : Region).Valid
  stateReadable : ∀ i < c.lookup.extent, p.readable (c.state + BitVec.ofNat 64 i)
  inputReadable : ∀ i < argumentBytes, p.readable (c.input + BitVec.ofNat 64 i)
  initialState : s.regs.get? .x10 = some c.state
  initialInput : s.regs.get? .x11 = some c.input
  initialOutput : s.regs.get? .x12 = some c.output
  handleWord : word p s c.input = c.lookup.handle
  countWord : word p s c.countAddress = BitVec.ofNat 64 c.lookup.geometry.count
  startWord : word p s c.startAddress = BitVec.ofNat 64 c.lookup.geometry.start
  mapWord : word p s c.mapFieldAddress = BitVec.ofNat 64 c.lookup.map
  indexWord : c.lookup.inMap → mappedBytes (p.view s) c.mapAddress 4 = c.lookup.entry c.lookup.key
  phaseWord : c.lookup.inMap → c.lookup.inRows →
    mappedBytes (p.view s) c.phaseAddress 4 = c.lookup.phase c.lookup.index
  flagsWord : c.lookup.inMap → c.lookup.inRows → c.lookup.active → word p s c.flagsAddress = c.lookup.flags c.lookup.index
  boundWord : c.lookup.inMap → c.lookup.inRows → c.lookup.active → c.lookup.quic →
    word p s c.handleAddress = c.lookup.boundHandle c.lookup.index
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.stop
  stateAligned : c.state.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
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
  writeOutput : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.output (p.physical c.output)
  outputContiguous : ∀ i < 8, p.physical (c.output + BitVec.ofNat 64 i) =
    p.physical c.output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical c.output + BitVec.ofNat 64 i)
  separateOutputCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateOutputState : ∀ i < c.lookup.extent, ∀ j < 8,
    p.physical (c.state + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateOutputInput : ∀ i < argumentBytes, ∀ j < 8,
    p.physical (c.input + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateOutputReturn : ∀ i < 2, ∀ j < 8,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j

def path (c : Call) : List (Fin 27) :=
  let inspected : List (Fin 27) := match c.lookup.stage with
    | 0 => [0, 1, 2, 3, 4]
    | 1 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    | 2 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
    | 3 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
    | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
  inspected ++ (if c.lookup.stage = 5 then [] else [23]) ++ [24, 25, 26]

def expectedEvent (c : Call) (site : Fin 27) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (false, c.input, 8)
    | 3 => some (false, c.countAddress, 8)
    | 5 => some (false, c.mapFieldAddress, 8)
    | 9 => some (false, c.mapAddress, 4)
    | 11 => some (false, c.startAddress, 8)
    | 16 => some (false, c.phaseAddress, 4)
    | 18 => some (false, c.flagsAddress, 8)
    | 21 => some (false, c.handleAddress, 8)
    | 24 => some (true, c.output, 8)
    | _ => none⟩

end Libp2p.QConnOf.RISCV64
