import Models.MuxRstRISCV64RAM
import Models.IdxAddRISCV64
import Models.RISCV64Placement
import Reference.IdxAdd

namespace Libp2p.IdxAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

def slot (state : Address) (i : Nat) : Address := state + BitVec.ofNat 64 (i*4)

inductive Borrowed (state query : Address) (count : Nat) : Address → Nat → Prop
  | slots : Borrowed state query count query 8
  | hash : Borrowed state query count (query + 8#64) 8
  | entry : Borrowed state query count (query + 16#64) 8
  | cell (i : Fin count) : Borrowed state query count (slot state i.val) 4

structure Boundary (placement : Placement) (initial : Machine)
    (base state query output stop : Address) (count : Nat) : Prop where
  stateExtent : (⟨state, count * 4⟩ : Region).Valid
  stateAligned : state.toNat % 4 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 24⟩ : Region).Valid
  outputExtent : (⟨output, 4⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x10 = some state
  queryPointer : initial.regs.get? .x11 = some query
  returnPointer : initial.regs.get? .x1 = some stop
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  queryAligned : query.toNat % 8 = 0
  outputAligned : output.toNat % 4 = 0
  countHeader : mappedBytes (placement.view initial) query 8 = BitVec.ofNat 64 count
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
  write : ∀ t, Stable placement initial t → MuxRst.RISCV64.OrdinaryU32Write t output
    (placement.physical output)
  contiguous : ∀ i < 4, placement.physical (output + BitVec.ofNat 64 i) =
    placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : ∀ i < 4, placement.ordinary (placement.physical (output + BitVec.ofNat 64 i))
  outputCodeApart : ∀ i < executableExtent, ∀ j < 4,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputStateApart : ∀ k < count, slot state k ≠ output → ∀ i < 4, ∀ j < 4,
    placement.physical (slot state k + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputQueryApart : ∀ i < 24, ∀ j < 4,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : ∀ i < 2, ∀ j < 4,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j

structure Inputs (p : Placement) (s : Machine) (state query : Address) (q : Request) (cells : Cells) : Prop where
  valid : Valid q cells
  hash : mappedBytes (p.view s) (query + 8#64) 8 = q.hash
  entry : mappedBytes (p.view s) (query + 16#64) 8 = BitVec.ofNat 64 q.entry
  table : ∀ i < q.slots, mappedBytes (p.view s) (slot state i) 4 = cells i

def event (base : Address) (i : Fin 27) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def setupTrace (base query : Address) : List Observation :=
  [event base 0 (some (query + 8#64, 8)), event base 1 (some (query + 16#64, 8)),
   event base 2 (some (query, 8)), event base 3, event base 4]

def roundTrace (base : Address) : List Observation :=
  [event base 5, event base 6, event base 7, event base 8, event base 9,
   event base 10, event base 11, event base 12, event base 13, event base 14]

def roundsTrace (base : Address) : Nat → List Observation
  | 0 => []
  | n+1 => roundTrace base ++ roundsTrace base n

def checkTrace (base state : Address) (i : Nat) : List Observation :=
  [event base 16, event base 17, event base 18 (some (slot state i,4)), event base 19]

def nextTrace (base : Address) (count i : Nat) : List Observation :=
  [event base 20, event base 21] ++ if i+1 < count then [] else [event base 22, event base 23]

def probeTrace (base state : Address) (count : Nat) : List Nat → List Observation
  | [] => []
  | i :: rest => checkTrace base state i ++
    if rest = [] then [] else nextTrace base count i ++ probeTrace base state count rest

def exitTrace (base output : Address) : List Observation :=
  [event base 24 (some (output, 4)), event base 25, event base 26]

def publicTrace (base state query : Address) (q : Request) (cells : Cells) : List Observation :=
  setupTrace base query ++ (roundsTrace base 64 ++ ([event base 15] ++
    (probeTrace base state q.slots (visits q cells) ++ exitTrace base (slot state (target q cells)))))

end Libp2p.IdxAdd.RISCV64
