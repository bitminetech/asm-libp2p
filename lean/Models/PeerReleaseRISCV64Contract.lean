import Proofs.VarintPutRISCV64RAM
import Models.MuxRstRISCV64RAM
import Models.PeerReleaseRISCV64
import Models.RISCV64Placement
import Reference.PeerRelease

namespace Libp2p.PeerRelease.RISCV64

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
  | count : Borrowed q state query state 8

def Owned (q : Request) (query out a : Address) : Prop :=
  (∃ i < 184, a = out + BitVec.ofNat 64 i) ∨ (∃ i < q.span, a = query + BitVec.ofNat 64 i)

def Touched (q : Request) (query out a : Address) : Prop :=
  (∃ i < 4, a = out + 4 + BitVec.ofNat 64 i) ∨ (∃ i < q.span, a = query + BitVec.ofNat 64 i)

structure Boundary (placement : Placement) (initial : Machine)
    (base state query out stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, 8⟩ : Region).Valid
  outExtent : (⟨out, 184⟩ : Region).Valid
  outAligned : out.toNat % 8 = 0
  outPointer : initial.regs.get? .x12 = some out
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, q.span⟩ : Region).Valid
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
  countWord : mappedBytes (placement.view initial) state 8 = BitVec.ofNat 64 q.count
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
  writeState : ∀ t, Stable placement initial t →
    MuxRst.RISCV64.OrdinaryU32Write t (out + 4) (placement.physical (out + 4))
  stateContiguous : ∀ i < 4,
    placement.physical (out + 4 + BitVec.ofNat 64 i) = placement.physical (out + 4) + BitVec.ofNat 64 i
  stateFieldAligned : (out + 4).toNat % 4 = 0
  write : ∀ i < q.count, ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t (cell query i) (placement.physical (cell query i))
  wordAligned : ∀ i < q.count, (cell query i).toNat % 8 = 0
  contiguous : ∀ i < q.count, ∀ j < 8,
    placement.physical (cell query i + BitVec.ofNat 64 j) =
      placement.physical (cell query i) + BitVec.ofNat 64 j
  ordinaryOutput : ∀ a, Owned q query out a → placement.ordinary (placement.physical a)
  outputCodeApart : ∀ a, Owned q query out a → ∀ i < executableExtent,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical a
  outputJobApart : ∀ a, Owned q query out a → ∀ i < 8,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical a
  outputReturnApart : ∀ a, Owned q query out a → ∀ i < 2,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical a
  separate : ∀ i < 184, ∀ j < q.span,
    placement.physical (out + BitVec.ofNat 64 i) ≠ placement.physical (query + BitVec.ofNat 64 j)
  distinct : ∀ a b, Owned q query out a → Owned q query out b →
    placement.physical a = placement.physical b → a = b

def event (base : Address) (i : Fin 10) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def headerTrace (b s p : Address) : List Observation :=
  [event b 0 (some (s,8)), event b 1 (some (p+4,4)), event b 2]

def loopTrace (b row : Address) (i : Nat) : Nat → List Observation
  | 0 => [event b 3, event b 8, event b 9]
  | n+1 => [event b 3, event b 4 (some (cell row i,8)), event b 5,
      event b 6, event b 7] ++ loopTrace b row (i+1) n

def publicTrace (b state query out : Address) (q : Request) : List Observation :=
  headerTrace b state out ++ loopTrace b query 0 q.count

end Libp2p.PeerRelease.RISCV64
