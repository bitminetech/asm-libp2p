import Proofs.VarintPutRISCV64RAM
import Models.MuxRstRISCV64RAM
import Models.TopicFindRISCV64
import Models.RISCV64Placement
import Reference.TopicFind

namespace Libp2p.TopicFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x28 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

inductive Borrowed (q : Request) (state query : Address) : Address → Nat → Prop
  | header : Borrowed q state query (state+1344) 8
  | count : Borrowed q state query (state+1352) 8
  | head : Borrowed q state query query 8
  | length (i : Nat) (bound : i < q.entries.length) : Borrowed q state query (record state q i + 16) 8
  | row (i : Nat) (bound : i < q.entries.length) : Borrowed q state query (record state q i) 8
  | input (j : Nat) (bound : j < q.count) :
      Borrowed q state query (proposal query q + BitVec.ofNat 64 j) 1
  | byte (i j : Nat) (inside : i < q.entries.length) (bound : j < 264) :
      Borrowed q state query (record state q i + 24 + BitVec.ofNat 64 j) 1

def OutByte (out a : Address) : Prop :=
  ∃ i < 8, a = out + BitVec.ofNat 64 i

structure Boundary (placement : Placement) (initial : Machine)
    (base state query out stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, q.extent⟩ : Region).Valid
  outExtent : (⟨out, 8⟩ : Region).Valid
  outAligned : out.toNat % 8 = 0
  outPointer : initial.regs.get? .x12 = some out
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, 272⟩ : Region).Valid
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
    (placement.view initial).byteAt state query q
  multiplyProfile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_M).run t = .ok true t ∧ ∃ enabled,
      (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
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
  outputQueryApart : ∀ a, OutByte out a → ∀ i < 272,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical a
  outputJobApart : ∀ a, OutByte out a → ∀ i < q.extent,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical a
  outputReturnApart : ∀ a, OutByte out a → ∀ i < 2,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical a
  distinct : ∀ i < 8, ∀ j < 8,
    placement.physical (out + BitVec.ofNat 64 i) = placement.physical (out + BitVec.ofNat 64 j) → i = j

def event (base : Address) (i : Fin 29) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def headerTrace (b s p : Address) : List Observation :=
  [event b 0 (some (s+1344,8)),event b 1,event b 2 (some (s+1352,8)),
     event b 3 (some (p,8)),event b 4,event b 5,event b 6]

def byteTrace (b l r : Address) (xs ys : Bytes) : List Observation :=
  comparePath [event b 14]
    (fun l r => [event b 15,event b 16,event b 17 (some (l,1)),event b 18 (some (r,1)),event b 19])
    [event b 20,event b 21] l r xs ys

def loopTrace (b data p : Address) (needle : Bytes) (rows : List Entry) : List Observation :=
  scan needle data [event b 7,event b 25]
    (fun p => [event b 7,event b 8 (some (p+16,8)),event b 9 (some (p,8)),event b 10,event b 11,event b 12])
    [event b 13] [event b 14]
    (fun l r => [event b 15,event b 16,event b 17 (some (l,1)),event b 18 (some (r,1)),event b 19])
    [event b 20,event b 21] [event b 22,event b 23,event b 24] p (rows.map Entry.name)

def exitTrace (b out : Address) : List Observation :=
  [event b 26 (some (out,8)),event b 27,event b 28]

def publicTrace (b state query out : Address) (q : Request) : List Observation :=
  headerTrace b state query ++
    loopTrace b (proposal query q) (record state q 0) (name q) q.entries ++
    exitTrace b out

end Libp2p.TopicFind.RISCV64
