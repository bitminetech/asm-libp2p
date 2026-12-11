import Models.ActionShrinkRISCV64
import Models.RISCV64Placement
import Reference.ActionShrink

namespace Libp2p.ActionShrink.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x5 | .x6 | .x7 => true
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

def fields (p : Placement) (s : Machine) (input action count : Address) : Fields :=
  ⟨mappedBytes (p.view s) input 8, mappedBytes (p.view s) action 8, mappedBytes (p.view s) count 8⟩

inductive Borrowed (input action count : Address) : Address → Prop
  | request : Borrowed input action count input
  | size : Borrowed input action count action
  | count : Borrowed input action count count

def stateAddr (action count : Address) (half : Fin 2) : Address := if half = 0 then action else count

/-- Virtual borrows, distinct physical bytes, and ordinary Linux RAM grants. -/
structure Boundary (p : Placement) (initial : Machine)
    (base input action count stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  inputValid : (⟨input, 8⟩ : Region).Valid
  actionValid : (⟨action, 8⟩ : Region).Valid
  countValid : (⟨count, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  inputAligned : input.toNat % 8 = 0
  actionAligned : action.toNat % 8 = 0
  countAligned : count.toNat % 8 = 0
  placement : ListPlacement (fields p initial input action count) action count
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a, Borrowed input action count a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, Borrowed input action count a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → ∀ half : Fin 2,
    VarintLength.RISCV64.OrdinaryWordWrite t (stateAddr action count half)
      (p.physical (stateAddr action count half))
  bytePlacement : ∀ (half : Fin 2) i, i < 8 →
    p.physical (stateAddr action count half + BitVec.ofNat 64 i) =
      p.physical (stateAddr action count half) + BitVec.ofNat 64 i
  ordinaryOutput : ∀ (half : Fin 2) i, i < 8 → p.ordinary (p.physical (stateAddr action count half) + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ (half : Fin 2) j, j < 8 →
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical (stateAddr action count half) + BitVec.ofNat 64 j
  separateInputs : ∀ i < 8, ∀ (half : Fin 2) j, j < 8 →
    p.physical (input + BitVec.ofNat 64 i) ≠ p.physical (stateAddr action count half) + BitVec.ofNat 64 j
  separateReturn : ∀ i < 2, ∀ (half : Fin 2) j, j < 8 →
    p.physical (stop + BitVec.ofNat 64 i) ≠ p.physical (stateAddr action count half) + BitVec.ofNat 64 j
  separateOutput : ∀ i < 8, ∀ j < 8,
    p.physical (action) + BitVec.ofNat 64 i ≠
      p.physical (count) + BitVec.ofNat 64 j

def executionPath : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

def publicEvent (base input action count : Address) (site : Fin 9) : Observation :=
  let slot := siteAt site
  let pc := sitePC base site
  ⟨pc, granulesAt pc slot.encoding,
    if site = 0 then some (input, 8)
    else if site == 1 || site == 5 then some (action, 8)
    else if site == 2 || site == 6 then some (count, 8) else none⟩

def publicTrace (base input action count : Address) : List Observation :=
  executionPath.map (publicEvent base input action count)

end Libp2p.ActionShrink.RISCV64
