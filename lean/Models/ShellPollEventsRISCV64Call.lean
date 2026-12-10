import Models.ShellPollEventsRISCV64
import Models.RISCV64Placement
import Reference.ShellPollEvents

namespace Libp2p.ShellPollEvents.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 => true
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

def indexWord (p : Placement) (s : Machine) (input : Address) : Address :=
  mappedBytes (p.view s) input 8

def fieldAddress (p : Placement) (s : Machine) (input array : Address) : Address :=
  address .posix array (indexWord p s input)

def fieldWord (p : Placement) (s : Machine) (input array : Address) : BitVec 16 :=
  mappedBytes (p.view s) (fieldAddress p s input array) 2

inductive Borrowed (input field : Address) : Address → Nat → Prop
  | index : Borrowed input field input 8
  | revents : Borrowed input field field 2

/-- Virtual borrows, distinct physical bytes, and ordinary Linux RAM grants. -/
structure Boundary (p : Placement) (initial : Machine)
    (base input array output stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  arrayBorrow : ArrayBorrow .posix array (indexWord p initial input) output
    (fun a => p.ordinary (p.physical a))
  inputValid : (⟨input, 8⟩ : Region).Valid
  outputValid : (⟨output, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a n, Borrowed input (fieldAddress p initial input array) a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a n, Borrowed input (fieldAddress p initial input array) a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → VarintLength.RISCV64.OrdinaryWordWrite t output (p.physical output)
  contiguous : ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) = p.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical output + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateInputs : ∀ a n, Borrowed input (fieldAddress p initial input array) a n →
    ∀ i < n, ∀ j < 8, p.physical (a + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j

def executionPath : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

def publicEvent (base input field output : Address) (site : Fin 7) : Observation :=
  let slot := siteAt site
  let pc := sitePC base site
  ⟨pc, granulesAt pc slot.encoding,
    if site = 0 then some (input, 8)
    else if site = 3 then some (field, 2)
    else if site = 4 then some (output, 8) else none⟩

def publicTrace (base input field output : Address) : List Observation :=
  executionPath.map (publicEvent base input field output)

end Libp2p.ShellPollEvents.RISCV64
