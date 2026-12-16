import Proofs.VarintPutRISCV64RAM
import Models.MuxRstRISCV64RAM
import Models.DontwantRISCV64
import Models.RISCV64Placement
import Reference.Dontwant

namespace Libp2p.Dontwant.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (q : Request) (state query out : Address) : Address → Nat → Prop
  | header (j : Address) (bound : j ∈ [1176,1480,1568,1184]) : Borrowed q state query out (state+j) 8
  | peer : Borrowed q state query out out 8
  | count : Borrowed q state query out (out+8) 8
  | len (i : Nat) (bound : i < q.entries.length) : Borrowed q state query out (record state q i+8) 8
  | row (i : Nat) (bound : i < q.entries.length) : Borrowed q state query out (record state q i) 8
  | input (j : Nat) (bound : j < q.count) :
      Borrowed q state query out (proposal query q + BitVec.ofNat 64 j) 1
  | byte (i j : Nat) (inside : i < q.entries.length) (bound : j < 32) :
      Borrowed q state query out (record state q i + 16 + BitVec.ofNat 64 j) 1

def OutByte (out a : Address) : Prop :=
  ∃ i < 8, a = out + BitVec.ofNat 64 i

structure Boundary (placement : Placement) (initial : Machine)
    (base state query out stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, q.extent⟩ : Region).Valid
  requestExtent : (⟨out, 16⟩ : Region).Valid
  outExtent : (⟨out, 8⟩ : Region).Valid
  outAligned : out.toNat % 8 = 0
  outPointer : initial.regs.get? .x12 = some out
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 32⟩ : Region).Valid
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
  data : DataAt (fun a => mappedBytes (placement.view initial) a 8)
    (placement.view initial).byteAt state query out q
  multiplyProfile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ enabled,
      (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed q state query out a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed q state query out a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable placement initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t out (placement.physical out)
  contiguous : ∀ i < 8,
    placement.physical (out + BitVec.ofNat 64 i) = placement.physical out + BitVec.ofNat 64 i
  ordinaryOutput : ∀ a, OutByte out a → placement.ordinary (placement.physical a)
  requestApart : ∀ j < 16, let a := placement.physical (out + BitVec.ofNat 64 j)
    (∀ i < 32, placement.physical (query + BitVec.ofNat 64 i) ≠ a) ∧
    (∀ i < q.extent, placement.physical (state + BitVec.ofNat 64 i) ≠ a) ∧
    (∀ i < executableExtent, placement.physical (base + BitVec.ofNat 64 i) ≠ a) ∧
    (∀ i < 2, placement.physical (stop + BitVec.ofNat 64 i) ≠ a) ∧
    (∀ i < 16, placement.physical (out + BitVec.ofNat 64 i) = a → i = j)
  outputCodeApart : ∀ a, OutByte out a → ∀ i < executableExtent,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical a
  outputQueryApart : ∀ a, OutByte out a → ∀ i < 32,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical a
  outputJobApart : ∀ a, OutByte out a → ∀ i < q.extent,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical a
  outputReturnApart : ∀ a, OutByte out a → ∀ i < 2,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical a
  distinct : ∀ i < 8, ∀ j < 8,
    placement.physical (out + BitVec.ofNat 64 i) = placement.physical (out + BitVec.ofNat 64 j) → i = j

def event (base : Address) (i : Fin 36) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def headerTrace (b state out : Address) : List Observation :=
  [event b 0 (some (state+1176,8)),event b 1 (some (out,8)),event b 2,event b 3 (some (state+1480,8)),
   event b 4,event b 5,event b 6,event b 7,event b 8 (some (out+8,8)),event b 9,
   event b 10 (some (state+1568,8)),event b 11 (some (state+1184,8))]

def byteTrace (b l r : Address) (xs ys : Bytes) : List Observation :=
  comparePath [event b 19]
    (fun l r => [event b 20,event b 21,event b 22 (some (l,1)),event b 23 (some (r,1)),event b 24])
    [event b 25,event b 26] l r xs ys

def loopTrace (b state p : Address) (q : Request) (start : Nat) (rows : List Entry) : List Observation :=
  scan q p [event b 12,event b 30,event b 31]
    (fun i => [event b 12,event b 13 (some (record state q i+8,8)),event b 14])
    (fun i => [event b 15 (some (record state q i,8)),event b 16,event b 17])
    [event b 18] [event b 19]
    (fun l r => [event b 20,event b 21,event b 22 (some (l,1)),event b 23 (some (r,1)),event b 24])
    [event b 25,event b 26] [event b 27,event b 28,event b 29] [event b 32]
    (record state q) start rows

def exitTrace (b out : Address) : List Observation :=
  [event b 33 (some (out,8)),event b 34,event b 35]

def publicTrace (b state query out : Address) (q : Request) : List Observation :=
  headerTrace b state out ++
    loopTrace b state query q 0 q.entries ++
    exitTrace b out

end Libp2p.Dontwant.RISCV64
