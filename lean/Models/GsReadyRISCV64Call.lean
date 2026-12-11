import Models.GsReadyRISCV64
import Models.RISCV64Placement
import Reference.GsReady

namespace Libp2p.GsReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x12 | .x13 => true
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

def peerState (p : Placement) (s : Machine) (input : Address) : BitVec 32 :=
  mappedBytes (p.view s) (input + 4) 4

def peerFlags (p : Placement) (s : Machine) (input : Address) : Address :=
  mappedBytes (p.view s) (input + 72) 8

def peerStream (p : Placement) (s : Machine) (input : Address) : Address :=
  mappedBytes (p.view s) (input + 80) 8

def result (p : Placement) (s : Machine) (input : Address) : Address :=
  reference (peerState p s input) (peerFlags p s input) (peerStream p s input)

def accessClass (p : Placement) (s : Machine) (input : Address) : Nat :=
  readClass (peerState p s input) (peerFlags p s input)

/-- Each borrowed field carries its exact data-load width. -/
inductive Borrowed (input : Address) : Address → Nat → Prop
  | state : Borrowed input (input + 4) 4
  | flags : Borrowed input (input + 72) 8
  | stream : Borrowed input (input + 80) 8

/-- Virtual borrows, distinct physical bytes, and ordinary Linux RAM grants. -/
structure Boundary (p : Placement) (initial : Machine)
    (base input output stop : Address) : Prop where
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  inputValid : (⟨input, 88⟩ : Region).Valid
  outputValid : (⟨output, 8⟩ : Region).Valid
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  profile : ∀ t, Stable p initial t → Profile t
  fetch : ∀ t, Stable p initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p initial t → ∀ a n, Borrowed input a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p initial t → ∀ a n, Borrowed input a n →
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
  separateInputs : ∀ i < 88, ∀ j < 8,
    p.physical (input + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j
  separateReturn : ∀ i < 2, ∀ j < 8,
    p.physical (stop + BitVec.ofNat 64 i) ≠ p.physical output + BitVec.ofNat 64 j

def executionPath : Nat → List (Fin 14)
  | 0 => [0, 1, 2, 10, 11, 12, 13]
  | 1 => [0, 1, 2, 3, 4, 5, 10, 11, 12, 13]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13]

def publicEvent (base input output : Address) (site : Fin 14) : Observation :=
  let slot := siteAt site
  let pc := sitePC base site
  ⟨pc, granulesAt pc slot.encoding,
    if site = 0 then some (input + 4, 4)
    else if site = 3 then some (input + 72, 8)
    else if site = 6 then some (input + 80, 8)
    else if site = 11 then some (output, 8) else none⟩

def publicTrace (base input output : Address) (kind : Nat) : List Observation :=
  (executionPath kind).map (publicEvent base input output)

end Libp2p.GsReady.RISCV64
