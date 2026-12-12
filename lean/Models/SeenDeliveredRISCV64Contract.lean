import Models.SeenDeliveredRISCV64
import Models.RISCV64Placement
import Reference.SeenDelivered

namespace Libp2p.SeenDelivered.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x13 | .x14 | .x15 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (table query : Address) (count : Nat) : Address → Nat → Prop
  | countWord : Borrowed table query count (query + 8#64) 8
  | key : Borrowed table query count query 8
  | slot (i : Fin count) : Borrowed table query count (table + BitVec.ofNat 64 (2 * i.val)) 2

structure Boundary (placement : Placement) (initial : Machine)
    (base state query output stop : Address) (count : Nat) : Prop where
  geometry : Geometry query.toNat state.toNat output.toNat count
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 16⟩ : Region).Valid
  outputExtent : (⟨output, 8⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x11 = some state
  queryPointer : initial.regs.get? .x10 = some query
  outputPointer : initial.regs.get? .x12 = some output
  returnPointer : initial.regs.get? .x1 = some stop
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  queryAligned : query.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  countHeader : mappedBytes (placement.view initial) (query + 8#64) 8 = BitVec.ofNat 64 count
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query count a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query count a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable placement initial t → VarintLength.RISCV64.OrdinaryWordWrite t output
    (placement.physical output)
  contiguous : ∀ i < 8, placement.physical (output + BitVec.ofNat 64 i) =
    placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 8, placement.ordinary (placement.physical (output + BitVec.ofNat 64 i))
  outputCodeApart : ∀ i < executableExtent, ∀ j < 8,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputStateApart : ∀ i < 2 * capacity, ∀ j < 8,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputQueryApart : ∀ i < 16, ∀ j < 8,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j

def tableAt (p : Placement) (s : Machine) (table : Address) (index : Nat) :
    List (BitVec 16) → Prop
  | [] => True
  | slot :: rest =>
    mappedBytes (p.view s) (table + BitVec.ofNat 64 (2 * index)) 2 = slot ∧
      tableAt p s table (index + 1) rest

def event (base : Address) (i : Fin 14) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def setupTrace (base query : Address) : List Observation :=
  [event base 0 (some (query + 8, 8)), event base 1 (some (query, 8))]

def scanTrace (base output key : Address) (cursor : Address) : List (BitVec 16) → List Observation
  | [] => [event base 2, event base 11 (some (output, 8)), event base 12, event base 13]
  | slot :: rest =>
    [event base 2, event base 3 (some (cursor, 2)), event base 4] ++
      if slot.zeroExtend 64 = key then
        [event base 8, event base 9 (some (output, 8)), event base 10, event base 12, event base 13]
      else [event base 5, event base 6, event base 7] ++ scanTrace base output key (cursor + 2) rest

def publicTrace (base table query output key : Address) (slots : List (BitVec 16)) : List Observation :=
  setupTrace base query ++ scanTrace base output key table slots

end Libp2p.SeenDelivered.RISCV64
