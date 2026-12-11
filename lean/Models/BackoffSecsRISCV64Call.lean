import Models.BackoffSecsRISCV64
import Models.RISCV64Placement

namespace Libp2p.BackoffSecs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 => true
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
  (currentlyEnabled .Ext_Zmmul).run s = .ok true s

/-- Virtual borrows, physical separation, and stable grants provided by Linux
    user-mode ordinary RAM. The grants involve only machine access primitives. -/
structure Boundary (p : Placement) (initial : Machine)
    (base input output stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  inputValid : (⟨input, 8⟩ : Region).Valid
  outputValid : (⟨output, 8⟩ : Region).Valid
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ReadAt (p.view t) t input (p.physical input) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t →
    (transform_effective_address (.Virtaddr input) (.Load .Data)).run t = .ok (.Virtaddr input) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → VarintLength.RISCV64.OrdinaryWordWrite t output (p.physical output)
  contiguous : ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) = p.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical output + BitVec.ofNat 64 i)
  separateCode : ∀ i < image.length, ∀ j < 8,
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateInput : ∀ i < 8, ∀ j < 8,
    p.physical (input + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j

end Libp2p.BackoffSecs.RISCV64

namespace Libp2p.BackoffSecs.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def milliseconds (p : Placement) (s : Machine) (input : Address) : Address :=
  mappedBytes (p.view s) input 8

def publicEvent (base input output : Address) (index : Fin 18) : Observation :=
  let site := siteAt index
  let pc := sitePC base index
  ⟨pc, granulesAt pc site.encoding,
    if index = 0 then some (input, 8)
    else if index = 15 then some (output, 8) else none⟩

def path : List (Fin 18) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

def publicTrace (base input output : Address) : List Observation :=
  path.map (publicEvent base input output)

end Libp2p.BackoffSecs.RISCV64
