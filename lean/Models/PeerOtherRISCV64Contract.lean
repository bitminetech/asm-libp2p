import Models.PeerOtherRISCV64
import Models.RISCV64Placement
import Reference.PeerOther

namespace Libp2p.PeerOther.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x10 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (state query : Address) (table count : Nat) : Address → Nat → Prop
  | offset : Borrowed state query table count (state + 1296#64) 8
  | count : Borrowed state query table count (state + 1304#64) 8
  | key : Borrowed state query table count query 8
  | excluded : Borrowed state query table count (query + 8#64) 8
  | phase (i : Fin count) : Borrowed state query table count
      (state + BitVec.ofNat 64 (table + i.val * stride + 4)) 4
  | peer (i : Fin count) : Borrowed state query table count
      (state + BitVec.ofNat 64 (table + i.val * stride + 16)) 8

structure Boundary (placement : Placement) (initial : Machine)
    (base state query output stop : Address) (extent table count : Nat) : Prop where
  geometry : Geometry state.toNat extent table count
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 16⟩ : Region).Valid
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
  tableHeader : mappedBytes (placement.view initial) (state + 1296#64) 8 = BitVec.ofNat 64 table
  countHeader : mappedBytes (placement.view initial) (state + 1304#64) 8 = BitVec.ofNat 64 count
  excludeValid : ∃ index : Fin count,
    mappedBytes (placement.view initial) (query + 8#64) 8 =
      BitVec.ofNat 64 (table + index.val * stride)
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
  outputQueryApart : ∀ i < 16, ∀ j < 8,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j

def entryAt (p : Placement) (s : Machine) (state : Address) (cursor : Nat) : Entry :=
  ⟨mappedBytes (p.view s) (state + BitVec.ofNat 64 (cursor + 4)) 4,
   mappedBytes (p.view s) (state + BitVec.ofNat 64 (cursor + 16)) 8⟩

def TableFrom (p : Placement) (s : Machine) (state : Address) (table index : Nat) : List Entry → Prop
  | [] => True
  | row :: rest => entryAt p s state (table + index * stride) = row ∧ TableFrom p s state table (index+1) rest

def event (base : Address) (i : Fin 20) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def setupTrace (base state query : Address) : List Observation :=
  [event base 0 (some (state + 1296#64, 8)), event base 1 (some (state + 1304#64, 8)),
   event base 2 (some (query, 8)), event base 3 (some (query + 8#64, 8)), event base 4]

def retryTrace (base : Address) : List Observation := [event base 13, event base 14, event base 15]

def checkedTrace (base address : Address) (opened samePeer : Bool) : List Observation :=
  [event base 7, event base 8 (some (address + 4#64, 4)), event base 9] ++
    if opened then [event base 10 (some (address + 16#64, 8)), event base 11] ++
      (if samePeer then [event base 12] else [])
    else []

def exitTrace (base output : Address) : List Observation :=
  [event base 17 (some (output, 8)), event base 18, event base 19]

def scanTrace (base state key : Address) (exclude cursor : Nat) : List Entry → List Observation
  | [] => [event base 5, event base 16]
  | row :: rows =>
    let head := [event base 5, event base 6]
    let rest := retryTrace base ++ scanTrace base state key exclude (cursor + stride) rows
    let address := state + BitVec.ofNat 64 cursor
    if cursor = exclude then head ++ rest
    else if row.phase ≠ 6#32 then head ++ (checkedTrace base address false false ++ rest)
    else if row.peer ≠ key then head ++ (checkedTrace base address true false ++ rest)
    else head ++ checkedTrace base address true true

def publicTrace (base state query output key : Address) (exclude table : Nat)
    (rows : List Entry) : List Observation :=
  (setupTrace base state query ++ scanTrace base state key exclude table rows) ++ exitTrace base output

end Libp2p.PeerOther.RISCV64
