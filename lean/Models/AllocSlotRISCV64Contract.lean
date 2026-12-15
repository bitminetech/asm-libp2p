import Proofs.VarintPutRISCV64RAM
import Models.VarintLengthRISCV64
import Models.AllocSlotRISCV64
import Models.RISCV64Placement
import Reference.AllocSlot

namespace Libp2p.AllocSlot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .x5 | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (q : Request) (state query : Address) : Address → Nat → Prop
  | field (d : Nat) (aligned : d % 8 = 0) (fits : d < 24) :
    Borrowed q state query (state + BitVec.ofNat 64 d) 8
  | row (off : Address) (h : InTable q off) : Borrowed q state query (query + off) 8

structure Boundary (placement : Placement) (initial : Machine)
    (base state query out stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, 24⟩ : Region).Valid
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, q.offset + extent q⟩ : Region).Valid
  image : ImageMapped (placement.view initial) base
  pc : initial.regs.get? .PC = some base
  statePointer : initial.regs.get? .x10 = some state
  queryPointer : initial.regs.get? .x11 = some query
  resultPointer : initial.regs.get? .x12 = some out
  resultExtent : (⟨out, 8⟩ : Region).Valid
  resultAligned : out.toNat % 8 = 0
  resultApart : ∀ a, (⟨out,8⟩ : Region).Contains a → ¬(⟨query,q.offset + extent q⟩ : Region).Contains a
  returnPointer : initial.regs.get? .x1 = some stop
  stack : ∃ sp : Address, initial.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  even : base.toNat % 2 = 0
  returnEven : Sail.BitVec.access stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ stop
  queryAligned : query.toNat % 8 = 0
  fields : Fields (fun a => mappedBytes (placement.view initial) a 8) state q
  table : Table (fun a => mappedBytes (placement.view initial) a 8) query q (BitVec.ofNat 64 q.offset) q.heads
  aligned : ∀ a, Borrowed q state query a 8 → a.toNat % 8 = 0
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
  write : ∀ a, Writable q query out a → ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t a (placement.physical a)
  wordAligned : ∀ a, Writable q query out a → a.toNat % 8 = 0
  contiguous : ∀ a, Writable q query out a → ∀ j < 8,
    placement.physical (a + BitVec.ofNat 64 j) = placement.physical a + BitVec.ofNat 64 j
  ordinaryOutput : ∀ a, Owned q query out a → placement.ordinary (placement.physical a)
  outputCodeApart : ∀ a, Owned q query out a → ∀ i < executableExtent,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical a
  outputJobApart : ∀ a, Owned q query out a → ∀ i < 24,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical a
  outputReturnApart : ∀ a, Owned q query out a → ∀ i < 2,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical a
  distinct : ∀ a b, Owned q query out a → Owned q query out b →
    placement.physical a = placement.physical b → a = b

def event (base : Address) (i : Fin 25) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def clearTrace (b p out : Address) (n : Nat) : List Observation :=
  fill [event b 16, event b 17, event b 18, event b 22 (some (out,8)), event b 23, event b 24]
    (fun a => [event b 16, event b 17, event b 18, event b 19 (some (a,8)), event b 20]) p n

def foundTrace (b p out : Address) (n : Nat) : List Observation :=
  [event b 11, event b 12, event b 13, event b 14, event b 15 (some (p,8))] ++ clearTrace b p out n

def loopTrace (b row out : Address) (q : Request) (flags : List Bool) : List Observation :=
  scan [event b 3, event b 21, event b 22 (some (out,8)), event b 23, event b 24]
    (fun p => [event b 3, event b 4, event b 5 (some (p,8)), event b 6, event b 7]) [event b 8, event b 9, event b 10]
    (fun p => foundTrace b p out q.payload) (BitVec.ofNat 64 (stride q)) row flags

def publicTrace (b request table out : Address) (q : Request) : List Observation :=
  [event b 0 (some (request,8)), event b 1 (some ((request+8),8)), event b 2 (some ((request+16),8))] ++ loopTrace b (table + BitVec.ofNat 64 q.offset) out q (slots q)

end Libp2p.AllocSlot.RISCV64
