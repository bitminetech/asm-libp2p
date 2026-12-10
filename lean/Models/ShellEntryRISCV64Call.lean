import Models.ShellEntryRISCV64
import Models.RISCV64Placement
import Reference.ShellEntry

namespace Libp2p.ShellEntry.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x13 | .x14 | .x15 => true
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

def callParams (p : Placement) (s : Machine) (context : Address) : ShellSize.Params :=
  ⟨mappedBytes (p.view s) (context + 8#64) 8, mappedBytes (p.view s) (context + 16#64) 8⟩

def readHandle (p : Placement) (s : Machine) (input : Address) : Address :=
  mappedBytes (p.view s) input 8

inductive InputWord (context input : Address) : Address → Prop
  | handle : InputWord context input input
  | capacity : InputWord context input (context + 8#64)
  | stride : InputWord context input (context + 24#64)
  | entries : InputWord context input (context + 88#64)

/-- Virtual borrows, distinct physical bytes, and ordinary Linux RAM grants. -/
structure Boundary (p : Placement) (initial : Machine)
    (base context input output stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  contextValid : (⟨context, ShellSize.contextBytes (callParams p initial context).capacity.toNat
    (callParams p initial context).buffer.toNat⟩ : Region).Valid
  handleValid : (⟨input, 8⟩ : Region).Valid
  outputValid : (⟨output, 8⟩ : Region).Valid
  validLayout : ShellSize.valid (callParams p initial context)
  strideStored : mappedBytes (p.view initial) (context + 24#64) 8 =
    BitVec.ofNat 64 (stride (callParams p initial context).buffer.toNat)
  entriesStored : mappedBytes (p.view initial) (context + 88#64) 8 =
    BitVec.ofNat 64 (entries (callParams p initial context).capacity.toNat)
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  contextAligned : context.toNat % 8 = 0
  inputAligned : ∀ a, InputWord context input a → a.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a, InputWord context input a →
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a, InputWord context input a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p initial t → VarintLength.RISCV64.OrdinaryWordWrite t output (p.physical output)
  contiguous : ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) = p.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, p.ordinary (p.physical output + BitVec.ofNat 64 i)
  separateCode : ∀ i < executableExtent, ∀ j < 8,
    p.physical (base + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateContext : ∀ i < ShellSize.contextBytes (callParams p initial context).capacity.toNat
    (callParams p initial context).buffer.toNat, ∀ j < 8,
    p.physical (context + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateHandle : ∀ i < 8, ∀ j < 8, p.physical (input + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j

def executionPath (params : ShellSize.Params) (handle : Address) : List (Fin 13) :=
  if index handle < params.capacity.toNat then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  else [0, 1, 2, 3, 4, 5, 10, 11, 12]

def publicEvent (base context input output : Address) (site : Fin 13) : Observation :=
  let slot := siteAt site
  let pc := sitePC base site
  ⟨pc, granulesAt pc slot.encoding,
    if site = 0 then some input
    else if site = 4 then some (context + 8#64)
    else if site = 6 then some (context + 88#64)
    else if site = 7 then some (context + 24#64)
    else if site = 10 then some output else none⟩

def publicTrace (base context input output : Address) (params : ShellSize.Params) (handle : Address) :
    List Observation :=
  (executionPath params handle).map (publicEvent base context input output)

end Libp2p.ShellEntry.RISCV64
