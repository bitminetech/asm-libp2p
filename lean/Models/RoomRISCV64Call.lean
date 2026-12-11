import Models.RoomRISCV64
import Models.RISCV64Placement
import Reference.Room

namespace Libp2p.Room.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x5 | .x6 | .x7 | .x28 | .x29 => true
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

def sizing (p : Placement) (s : Machine) (input reserve : Address) : Sizing :=
  ⟨mappedBytes (p.view s) input 8, mappedBytes (p.view s) (input + 16) 8,
    mappedBytes (p.view s) reserve 8⟩

inductive Borrowed (input reserve : Address) : Address → Prop
  | size : Borrowed input reserve input
  | count : Borrowed input reserve (input + 16)
  | reserveWord : Borrowed input reserve reserve

/-- Virtual borrows, distinct physical bytes, and ordinary Linux RAM grants. -/
structure Boundary (p : Placement) (initial : Machine)
    (base input reserve output stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  inputValid : (⟨input, 24⟩ : Region).Valid
  reserveValid : (⟨reserve, 8⟩ : Region).Valid
  outputValid : (⟨output, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  inputAligned : input.toNat % 8 = 0
  reserveAligned : reserve.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a, Borrowed input reserve a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, Borrowed input reserve a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t output
      (p.physical output)
  contiguous : ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) =
    p.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical output + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateInputs : ∀ i < 24, ∀ j < 8,
    p.physical (input + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateReserve : ∀ i < 8, ∀ j < 8,
    p.physical (reserve + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateReturn : ∀ i < 2, ∀ j < 8,
    p.physical (stop + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j

def executionPath : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def publicEvent (base input reserve output : Address) (site : Fin 16) : Observation :=
  let slot := siteAt site
  let pc := sitePC base site
  ⟨pc, granulesAt pc slot.encoding,
    if site = 0 then some (input, 8)
    else if site = 1 then some (input + 16, 8)
    else if site = 2 then some (reserve, 8)
    else if site = 13 then some (output, 8) else none⟩

def publicTrace (base input reserve output : Address) : List Observation :=
  executionPath.map (publicEvent base input reserve output)

end Libp2p.Room.RISCV64
