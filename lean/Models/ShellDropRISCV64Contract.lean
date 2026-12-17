import Models.MuxRstRISCV64RAM
import Models.ShellDropRISCV64
import Models.RISCV64Placement
import Reference.ShellDrop

namespace Libp2p.ShellDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent


/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x17 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (state query err : Address) : Address → Nat → Prop
  | extent : Borrowed state query err state 8
  | offset : Borrowed state query err (state+8) 8
  | count : Borrowed state query err (state+16) 8
  | socket : Borrowed state query err query 8
  | handle : Borrowed state query err (query+8) 8
  | value : Borrowed state query err err 8

inductive Slot (state query : Address) (q : Request) : Address → Prop
  | count : Slot state query q (state+16)
  | size : Slot state query q (dest state q)
  | kind : Slot state query q (dest state q+8)
  | handle : Slot state query q (dest state q+16)
  | value : Slot state query q (dest state q+24)
  | socket : Slot state query q query
  | stateWord : Slot state query q (query+16)
  | length : Slot state query q (query+24)

structure Boundary (placement : Placement) (initial : Machine)
    (base state query err stop : Address) (q : Request) (l : Lease) : Prop where
  valid : Valid q
  closed : q.kind = 6
  sole : Eligible l
  errorAligned : err.toNat % 8 = 0
  errorBounds : (⟨err, 8⟩ : Region).Valid
  errorPointer : initial.regs.get? .x12 = some err
  stateExtent : (⟨state, q.extent⟩ : Region).Valid
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 32⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x11 = some state
  queryPointer : initial.regs.get? .x10 = some query
  returnPointer : initial.regs.get? .x1 = some stop
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  queryAligned : query.toNat % 8 = 0
  extentWord : mappedBytes (placement.view initial) state 8 = BitVec.ofNat 64 q.extent
  offsetWord : mappedBytes (placement.view initial) (state + 8#64) 8 = BitVec.ofNat 64 q.offset
  countWord : mappedBytes (placement.view initial) (state + 16#64) 8 = BitVec.ofNat 64 q.count
  socketWord : mappedBytes (placement.view initial) query 8 = l.socket
  handleWord : mappedBytes (placement.view initial) (query + 8#64) 8 = q.handle
  valueWord : mappedBytes (placement.view initial) err 8 = q.value
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query err a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query err a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : Fits q → ∀ output, Slot state query q output → ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t output (placement.physical output)
  contiguous : Fits q → ∀ output, Slot state query q output → ∀ i < 8,
    placement.physical (output + BitVec.ofNat 64 i) = placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : Fits q → ∀ output, Slot state query q output → ∀ i < 8,
    placement.ordinary (placement.physical output + BitVec.ofNat 64 i)
  outputCodeApart : Fits q → ∀ output, Slot state query q output → ∀ i < executableExtent, ∀ j < 8,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputErrorApart : Fits q → ∀ output, Slot state query q output → ∀ i < 8, ∀ j < 8,
    placement.physical (err + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : Fits q → ∀ output, Slot state query q output → ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  entryApart : ∀ i < q.extent, ∀ j < 32,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical (query + BitVec.ofNat 64 j)
  entryDistinct : ∀ i < 32, ∀ j < 32,
    placement.physical (query + BitVec.ofNat 64 i) = placement.physical (query + BitVec.ofNat 64 j) → i = j
  distinct : ∀ i < q.extent, ∀ j < q.extent,
    placement.physical (state + BitVec.ofNat 64 i) = placement.physical (state + BitVec.ofNat 64 j) → i = j

def event (base : Address) (i : Fin 29) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def before (base state query err : Address) (q : Request) : List Observation :=
  [event base 0 (some (state,8)),
   event base 1 (some (state + 8#64,8)),
   event base 2 (some (state + 16#64,8)),
   event base 3,
   event base 4,
   event base 5,
   event base 6,
   event base 7 (some (query + 8#64,8)),
   event base 8 (some (err,8)),
   event base 9 (some (query,8)),
   event base 10,
   event base 11,
   event base 12 (some (state + 16#64,8)),
   event base 13 (some (dest state q,8)),
   event base 14,
   event base 15 (some (dest state q + 8#64,8)),
   event base 16 (some (dest state q + 16#64,8)),
   event base 17 (some (dest state q + 24#64,8)),
   event base 18,
   event base 19 (some (query,8)),
   event base 20 (some (query + 16#64,8)),
   event base 21 (some (query + 24#64,8)),
   event base 22,
   event base 23]

def denied (base state : Address) : List Observation :=
  [event base 0 (some (state,8)),
   event base 1 (some (state + 8#64,8)),
   event base 2 (some (state + 16#64,8)),
   event base 3,
   event base 4,
   event base 5,
   event base 6,
   event base 27,
   event base 28]

def after (base : Address) : List Observation :=
  [event base 25,
   event base 26]

end Libp2p.ShellDrop.RISCV64
