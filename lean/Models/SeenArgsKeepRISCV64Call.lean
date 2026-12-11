import Models.SeenArgsKeepRISCV64
import Models.RISCV64Placement
import Reference.SeenArgsKeep

namespace Libp2p.SeenArgsKeep.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x5 | .x6 => true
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

def header (p : Placement) (s : Machine) (input : Address) : Header :=
  ⟨mappedBytes (p.view s) input 8, mappedBytes (p.view s) (input + 8) 8⟩

inductive Borrowed (input : Address) : Address → Prop
  | capacity : Borrowed input input
  | offset : Borrowed input (input + 8)

def halfOffset (half : Fin 2) : Address := BitVec.ofNat 64 (8 * half.val)

/-- Virtual borrows, distinct physical bytes, and ordinary Linux RAM grants. -/
structure Boundary (p : Placement) (initial : Machine)
    (base input output stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  inputValid : (⟨input, 16⟩ : Region).Valid
  outputValid : (⟨output, 16⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a, Borrowed input a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, Borrowed input a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → ∀ half : Fin 2,
    VarintLength.RISCV64.OrdinaryWordWrite t (output + halfOffset half)
      (p.physical (output + halfOffset half))
  bytePlacement : ∀ (half : Fin 2) i, i < 8 →
    p.physical (output + halfOffset half + BitVec.ofNat 64 i) =
      p.physical (output + halfOffset half) + BitVec.ofNat 64 i
  ordinaryOutput : ∀ (half : Fin 2) i, i < 8 → p.ordinary (p.physical (output + halfOffset half) + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ (half : Fin 2) j, j < 8 →
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical (output + halfOffset half) + BitVec.ofNat 64 j
  separateInputs : ∀ i < 16, ∀ (half : Fin 2) j, j < 8 →
    p.physical (input + BitVec.ofNat 64 i) ≠ p.physical (output + halfOffset half) + BitVec.ofNat 64 j
  separateReturn : ∀ i < 2, ∀ (half : Fin 2) j, j < 8 →
    p.physical (stop + BitVec.ofNat 64 i) ≠ p.physical (output + halfOffset half) + BitVec.ofNat 64 j
  separateOutput : ∀ i < 8, ∀ j < 8,
    p.physical (output + halfOffset 0) + BitVec.ofNat 64 i ≠
      p.physical (output + halfOffset 1) + BitVec.ofNat 64 j

def executionPath : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

def publicEvent (base input output : Address) (site : Fin 7) : Observation :=
  let slot := siteAt site
  let pc := sitePC base site
  ⟨pc, granulesAt pc slot.encoding,
    if site = 0 then some (input + 8, 8)
    else if site = 1 then some (input, 8)
    else if site = 3 then some (output, 8)
    else if site = 4 then some (output + 8, 8) else none⟩

def publicTrace (base input output : Address) : List Observation :=
  executionPath.map (publicEvent base input output)

end Libp2p.SeenArgsKeep.RISCV64
