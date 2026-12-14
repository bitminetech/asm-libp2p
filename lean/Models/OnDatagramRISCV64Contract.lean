import Models.MuxRstRISCV64RAM
import Models.OnDatagramRISCV64
import Models.RISCV64Placement
import Reference.OnDatagram

namespace Libp2p.OnDatagram.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (q : Request) (state query : Address) : Address → Nat → Prop
  | extent : Borrowed q state query state 8
  | offset : Borrowed q state query (state+8) 8
  | count : Borrowed q state query (state+16) 8
  | size : Borrowed q state query query 8
  | body (i : Nat) (inside : i < q.words) : Borrowed q state query (query + displacement i) 8

structure Boundary (placement : Placement) (initial : Machine)
    (base state query stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, q.extent⟩ : Region).Valid
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, q.length⟩ : Region).Valid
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
  extentWord : mappedBytes (placement.view initial) state 8 = BitVec.ofNat 64 q.extent
  offsetWord : mappedBytes (placement.view initial) (state + 8#64) 8 = BitVec.ofNat 64 q.offset
  countWord : mappedBytes (placement.view initial) (state + 16#64) 8 = BitVec.ofNat 64 q.count
  sizeWord : mappedBytes (placement.view initial) query 8 = BitVec.ofNat 64 q.length
  payloadWord : ∀ i, i < q.words → mappedBytes (placement.view initial) (query + displacement i) 8 = q.payload i
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed q state query a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed q state query a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : Fits q → ∀ output, Target state q output → ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t output (placement.physical output)
  contiguous : Fits q → ∀ output, Target state q output → ∀ i < 8,
    placement.physical (output + BitVec.ofNat 64 i) = placement.physical output + BitVec.ofNat 64 i
  ordinaryOutput : Fits q → ∀ output, Target state q output → ∀ i < 8,
    placement.ordinary (placement.physical output + BitVec.ofNat 64 i)
  outputCodeApart : Fits q → ∀ output, Target state q output → ∀ i < executableExtent, ∀ j < 8,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputQueryApart : Fits q → ∀ output, Target state q output → ∀ i < q.length, ∀ j < 8,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : Fits q → ∀ output, Target state q output → ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  distinct : ∀ i < q.extent, ∀ j < q.extent,
    placement.physical (state + BitVec.ofNat 64 i) = placement.physical (state + BitVec.ofNat 64 j) → i = j

def event (base : Address) (i : Fin 25) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def checkTrace (b s r : Address) : List Observation :=
  [event b 0 (some (s,8)), event b 1 (some (s+8,8)), event b 2 (some (s+16,8)),
   event b 3 (some (r,8)), event b 4, event b 5, event b 6, event b 7]

def headerTrace (b s p : Address) : List Observation :=
  [event b 8, event b 9, event b 10 (some (s+16,8)), event b 11 (some (p,8)),
   event b 12 (some (p+8,8)), event b 13]

def loopTrace (b r p : Address) (i : Nat) : Nat → List Observation
  | 0 => [event b 14, event b 21, event b 22]
  | n+1 => [event b 14, event b 15, event b 16 (some (r + displacement i,8)),
      event b 17, event b 18 (some (p + displacement i,8)),
      event b 19, event b 20] ++ loopTrace b r p (i+1) n

def publicTrace (b state query : Address) (q : Request) : List Observation :=
  let p := dest state q
  checkTrace b state query ++
    if Fits q then headerTrace b state p ++ loopTrace b query p 0 q.words
    else [event b 23, event b 24]

end Libp2p.OnDatagram.RISCV64
