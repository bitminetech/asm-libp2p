import Models.IpCountRISCV64
import Models.RISCV64Placement
import Reference.IpCount

namespace Libp2p.IpCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x28 | .x10 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (state query : Address) (table count : Nat) : Address → Nat → Prop
  | offset : Borrowed state query table count (state + 1328#64) 8
  | count : Borrowed state query table count (state + 1336#64) 8
  | key : Borrowed state query table count query 8
  | high : Borrowed state query table count (query + 8#64) 8
  | family : Borrowed state query table count (query + 16#64) 8
  | phase (i : Fin count) : Borrowed state query table count
      (state + BitVec.ofNat 64 (table + i.val * stride + 4)) 4
  | peer (i : Fin count) : Borrowed state query table count
      (state + BitVec.ofNat 64 (table + i.val * stride + 96)) 8
  | peerHigh (i : Fin count) : Borrowed state query table count
      (state + BitVec.ofNat 64 (table + i.val * stride + 104)) 8
  | peerFamily (i : Fin count) : Borrowed state query table count
      (state + BitVec.ofNat 64 (table + i.val * stride + 112)) 8

structure Boundary (placement : Placement) (initial : Machine)
    (base state query output stop : Address) (extent table count : Nat) : Prop where
  geometry : Geometry state.toNat extent table count
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 24⟩ : Region).Valid
  outputExtent : (⟨output, 8⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x10 = some state
  queryPointer : initial.regs.get? .x11 = some query
  outputPointer : initial.regs.get? .x12 = some output
  returnPointer : initial.regs.get? .x1 = some stop
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  queryAligned : query.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  tableHeader : mappedBytes (placement.view initial) (state + 1328#64) 8 = BitVec.ofNat 64 table
  countHeader : mappedBytes (placement.view initial) (state + 1336#64) 8 = BitVec.ofNat 64 count
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query table count a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query table count a n →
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
  outputStateApart : ∀ i < extent, ∀ j < 8,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputQueryApart : ∀ i < 24, ∀ j < 8,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j

def readKey (p : Placement) (s : Machine) (query : Address) : Key :=
  ⟨mappedBytes (p.view s) query 8, mappedBytes (p.view s) (query + 8#64) 8,
    mappedBytes (p.view s) (query + 16#64) 8⟩

def entryAt (p : Placement) (s : Machine) (state : Address) (cursor : Nat) : Entry :=
  ⟨mappedBytes (p.view s) (state + BitVec.ofNat 64 (cursor + 4)) 4,
   ⟨mappedBytes (p.view s) (state + BitVec.ofNat 64 (cursor + 96)) 8,
    mappedBytes (p.view s) (state + BitVec.ofNat 64 (cursor + 104)) 8,
    mappedBytes (p.view s) (state + BitVec.ofNat 64 (cursor + 112)) 8⟩⟩

def TableFrom (p : Placement) (s : Machine) (state : Address) (table index : Nat) : List Entry → Prop
  | [] => True
  | row :: rest => entryAt p s state (table + index * stride) = row ∧ TableFrom p s state table (index+1) rest

def event (base : Address) (i : Fin 24) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def setupTrace (base state query : Address) : List Observation :=
  [event base 0 (some (state + 1328#64, 8)), event base 1 (some (state + 1336#64, 8)),
   event base 2 (some (query, 8)), event base 3 (some (query + 8#64, 8)),
   event base 4 (some (query + 16#64, 8)), event base 5, event base 6]

def retryTrace (base : Address) : List Observation := [event base 18, event base 19, event base 20]

def checkedTrace (base address : Address) (connected low high family : Bool) : List Observation :=
  [event base 8, event base 9 (some (address + 4#64, 4)), event base 10] ++
    if connected then [event base 11 (some (address + 96#64, 8)), event base 12] ++
      (if low then [event base 13 (some (address + 104#64, 8)), event base 14] ++
        (if high then [event base 15 (some (address + 112#64, 8)), event base 16] ++
          (if family then [event base 17] else []) else []) else [])
    else []

def exitTrace (base output : Address) : List Observation :=
  [event base 21 (some (output, 8)), event base 22, event base 23]

def scanTrace (base state : Address) (key : Key) (cursor : Nat) : List Entry → List Observation
  | [] => [event base 7]
  | row :: rows =>
    let address := state + BitVec.ofNat 64 cursor
    [event base 7] ++ (checkedTrace base address (decide (row.phase = 1#32))
      (decide (row.peer.lo = key.lo)) (decide (row.peer.hi = key.hi))
      (decide (row.peer.family = key.family)) ++ (retryTrace base ++ scanTrace base state key (cursor + stride) rows))

def publicTrace (base state query output : Address) (key : Key) (table : Nat)
    (rows : List Entry) : List Observation :=
  (setupTrace base state query ++ scanTrace base state key table rows) ++ exitTrace base output

end Libp2p.IpCount.RISCV64
