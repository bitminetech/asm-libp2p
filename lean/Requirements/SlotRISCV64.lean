import Models.SlotRISCV64
import Models.RISCV64Placement
import Reference.Slot

namespace Libp2p.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x14 | .x15 | .x16 | .x17 => true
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
  ∃ enabled, (currentlyEnabled .Ext_Zmmul).run s = .ok enabled s

def word (p : Placement) (s : Machine) (address : Address) : BitVec 64 :=
  mappedBytes (p.view s) address 8


structure Call where
  base : Address
  state : Address
  descriptor : Address
  input : Address
  output : Address
  stop : Address
  extent : Nat
  table : Table

def Call.handle (c : Call) (p : Placement) (s : Machine) : Address := word p s c.input

def Call.headerAt (c : Call) (p : Placement) (s : Machine) (offset : Address) : Address :=
  word p s (c.state + offset)

def Call.header (c : Call) (p : Placement) (s : Machine) : Address :=
  c.headerAt p s (offsetWord c.table (c.handle p s))

def Call.result (c : Call) (p : Placement) (s : Machine) : Address :=
  BitVec.ofNat 64 (lookup c.table (fun offset => c.headerAt p s (BitVec.ofNat 64 offset)) (c.handle p s))

def Readable (c : Call) (address : Address) : Prop :=
  address = c.input ∨ address = c.descriptor ∨ address = c.descriptor + 8 ∨
    address = c.descriptor + 16 ∨ (∃ offset : Nat, offset + 8 ≤ c.extent ∧ offset % 8 = 0 ∧
      address = c.state + BitVec.ofNat 64 offset)

structure Boundary (c : Call) (p : Placement) (s : Machine) : Prop where
  valid : ValidTable c.extent c.table
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stateValid : (⟨c.state, c.extent⟩ : Region).Valid
  inputValid : (⟨c.input, 8⟩ : Region).Valid
  outputValid : (⟨c.output, 8⟩ : Region).Valid
  descriptorValid : (⟨c.descriptor, 24⟩ : Region).Valid
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.stop
  stateAligned : c.state.toNat % 8 = 0
  descriptorAligned : c.descriptor.toNat % 8 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  descriptor0 : word p s c.descriptor = BitVec.ofNat 64 c.table.start
  descriptor1 : word p s (c.descriptor + 8) = countWord c.table
  descriptor2 : word p s (c.descriptor + 16) = BitVec.ofNat 64 c.table.kind.stride
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a, Readable c a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a, Readable c a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t →
    VarintLength.RISCV64.OrdinaryWordWrite t c.output (p.physical c.output)
  contiguous : ∀ i < 8, p.physical (c.output + BitVec.ofNat 64 i) =
    p.physical c.output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical c.output + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateReaders : ∀ a, Readable c a → ∀ i < 8, ∀ j < 8,
    p.physical (a + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j
  separateReturn : ∀ i < 2, ∀ j < 8,
    p.physical (c.stop + BitVec.ofNat 64 i) ≠ p.physical c.output + BitVec.ofNat 64 j

def path (c : Call) (p : Placement) (s : Machine) : List (Fin 22) :=
  [0, 1, 2, 3, 4, 5] ++
    (if low32 (c.handle p s) < countWord c.table then
      [6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ++
        (if low32 (c.header p s) = high32 (c.handle p s) then
          [16, 17] ++ (if high32 (c.header p s) = 0 then [] else [18]) else [])
      else []) ++ [19, 20, 21]

def expectedEvent (c : Call) (p : Placement) (s : Machine) (site : Fin 22) : Observation :=
  let slot := siteAt site
  let pc := sitePC c.base site
  ⟨pc, granulesAt pc slot.encoding,
    match site.val with
    | 0 => some (c.input, 8)
    | 3 => some (c.descriptor + 8, 8)
    | 6 => some (c.descriptor + 16, 8)
    | 8 => some (c.descriptor, 8)
    | 11 => some (c.state + offsetWord c.table (c.handle p s), 8)
    | 19 => some (c.output, 8)
    | _ => none⟩

end Libp2p.Slot.RISCV64
