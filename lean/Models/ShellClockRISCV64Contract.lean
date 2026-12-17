import Models.MuxRstRISCV64RAM
import Models.ShellClockRISCV64
import Models.RISCV64Placement
import Reference.ShellClock

namespace Libp2p.ShellClock.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x17 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (state : Address) : Address → Nat → Prop
  | low : Borrowed state (state+8) 8
  | high : Borrowed state (state+16) 8

inductive Slot (state : Address) : Address → Prop
  | ms : Slot state state
  | us : Slot state (state+40)
  | unix : Slot state (state+48)

structure Boundary (placement : Placement) (initial : Machine)
    (base state stop : Address) : Prop where
  stateExtent : (⟨state, 56⟩ : Region).Valid
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x10 = some state
  returnPointer : initial.regs.get? .x1 = some stop
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  multiply : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_M).run t = .ok true t
  zmmul : ∀ t, Stable placement initial t →
    ∃ on, (currentlyEnabled .Ext_Zmmul).run t = .ok on t
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed state a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed state a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ output, Slot state output → ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t output (placement.physical output)
  contiguous : ∀ output, Slot state output → ∀ i < 8,
    placement.physical (output + BitVec.ofNat 64 i) = placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ output, Slot state output → ∀ i < 8,
    placement.ordinary (placement.physical output + BitVec.ofNat 64 i)
  outputCodeApart : ∀ output, Slot state output → ∀ i < executableExtent, ∀ j < 8,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : ∀ output, Slot state output → ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  tickWrite : ∀ t, Stable placement initial t → ∀ i < 56,
    VarintLength.RISCV64.OrdinaryWordWrite t (state+word (i/8*8)) (placement.physical (state+word (i/8*8)))
  ordinaryTick : ∀ i < 56, placement.ordinary (placement.physical (state+word i))
  codeApart : ∀ i < executableExtent, ∀ j < 56,
    placement.physical (base+word i) ≠ placement.physical (state+word j)
  returnApart : ∀ i < 2, ∀ j < 56,
    placement.physical (stop+word i) ≠ placement.physical (state+word j)
  distinct : ∀ i < 56, ∀ j < 56,
    placement.physical (state + BitVec.ofNat 64 i) = placement.physical (state + BitVec.ofNat 64 j) → i = j

def event (base : Address) (i : Fin 34) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def go0Trace (base : Address) : List Observation :=
  [event base 0,
   event base 1,
   event base 2,
   event base 3]

def go1Trace (base state : Address) : List Observation :=
  [event base 5,
   event base 6 (some ((state+8#64),8)),
   event base 7 (some ((state+16#64),8)),
   event base 8,
   event base 9,
   event base 10,
   event base 11,
   event base 12,
   event base 13 (some ((state+40#64),8)),
   event base 14,
   event base 15 (some (state,8)),
   event base 16,
   event base 17,
   event base 18]

def go2Trace (base state : Address) : List Observation :=
  [event base 20,
   event base 21 (some ((state+8#64),8)),
   event base 22 (some ((state+48#64),8)),
   event base 23,
   event base 24,
   event base 25,
   event base 26]

def err0Trace (base : Address) : List Observation :=
  [event base 5,
   event base 32,
   event base 33]

def err1Trace (base : Address) : List Observation :=
  [event base 20,
   event base 32,
   event base 33]

def err2Trace (base : Address) : List Observation :=
  [event base 28,
   event base 29,
   event base 32,
   event base 33]

def okTrace (base : Address) : List Observation :=
  [event base 28,
   event base 29,
   event base 30,
   event base 31]

end Libp2p.ShellClock.RISCV64
