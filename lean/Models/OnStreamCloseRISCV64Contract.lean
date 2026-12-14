import Proofs.VarintPutRISCV64RAM
import Models.MuxRstRISCV64RAM
import Models.OnStreamCloseRISCV64
import Models.RISCV64Placement
import Reference.OnStreamClose

namespace Libp2p.OnStreamClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x28 | .x29 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (q : Request) (state query : Address) : Address → Nat → Prop
  | handle : Borrowed q state query (query+16) 8
  | count : Borrowed q state query (state+1320) 8
  | table : Borrowed q state query (state+1312) 8
  | header (inside : inTable q) : Borrowed q state query (record state q) 8
  | kind (inside : inTable q) : Borrowed q state query (record state q+32) 8
  | flags (inside : inTable q) : Borrowed q state query (record state q+24) 8

def OutByte (out a : Address) : Prop :=
  ∃ i < 8, a = out + BitVec.ofNat 64 i

structure Boundary (placement : Placement) (initial : Machine)
    (base state query out stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, q.extent⟩ : Region).Valid
  outExtent : (⟨out, 8⟩ : Region).Valid
  outAligned : out.toNat % 8 = 0
  target : out = if inTable q then record state q + 24#64 else state
  inState : Span ⟨state,q.extent⟩ out 8
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 24⟩ : Region).Valid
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
  data : DataAt (fun a => mappedBytes (placement.view initial) a 8) state query q
  multiply : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ flag, (currentlyEnabled .Ext_Zmmul).run t = .ok flag t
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
  write : ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t out (placement.physical out)
  contiguous : ∀ i < 8,
    placement.physical (out + BitVec.ofNat 64 i) = placement.physical out + BitVec.ofNat 64 i
  ordinaryOutput : ∀ a, OutByte out a → placement.ordinary (placement.physical a)
  outputCodeApart : ∀ a, OutByte out a → ∀ i < executableExtent,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical a
  outputQueryApart : ∀ a, OutByte out a → ∀ i < 24,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical a
  disjoint : ∀ i < q.extent, ∀ j < 24,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical (query + BitVec.ofNat 64 j)
  stateCodeApart : ∀ i < q.extent, ∀ j < executableExtent,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical (base + BitVec.ofNat 64 j)
  stateInjective : ∀ i < q.extent, ∀ j < q.extent,
    placement.physical (state + BitVec.ofNat 64 i) = placement.physical (state + BitVec.ofNat 64 j) → i = j
  outputReturnApart : ∀ a, OutByte out a → ∀ i < 2,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical a
  distinct : ∀ i < 8, ∀ j < 8,
    placement.physical (out + BitVec.ofNat 64 i) = placement.physical (out + BitVec.ofNat 64 j) → i = j

def event (base : Address) (i : Fin 27) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def publicTrace (b state input : Address) (q : Request) : List Observation :=
  let ptr := record state q
  route q
    [event b 0 (some (input+16,8)),event b 1,event b 2,event b 3 (some (state+1320,8)),event b 4]
    [event b 5,event b 6,event b 7 (some (state+1312,8)),event b 8,event b 9,event b 10 (some (ptr,8)),event b 11,event b 12,event b 13,event b 14]
    [event b 15,event b 16]
    [event b 17 (some (ptr+32,8)),event b 18,event b 19]
    [event b 20 (some (ptr+24,8)),event b 21,event b 22]
    [event b 23,event b 24 (some (ptr+24,8))]
    [event b 25,event b 26]

end Libp2p.OnStreamClose.RISCV64
