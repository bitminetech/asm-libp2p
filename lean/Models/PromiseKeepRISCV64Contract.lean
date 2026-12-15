import Proofs.VarintPutRISCV64RAM
import Models.VarintLengthRISCV64
import Models.PromiseKeepRISCV64
import Models.RISCV64Placement
import Reference.PromiseKeep

namespace Libp2p.PromiseKeep.RISCV64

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
  | field : Borrowed q state query state 8
  | row (p : Address) (h : InTable query p) : Borrowed q state query p 8
  | length (p : Address) (h : InTable query p) : Borrowed q state query (p+16) 8
  | input (i : Nat) (hi : i < q.count) : Borrowed q state query (state + BitVec.ofNat 64 i + 8) 1
  | id (p : Address) (h : InTable query p) (i : Nat) (hi : i < q.count) :
    Borrowed q state query (p + BitVec.ofNat 64 i + 24) 1

def Owned (_q : Request) (query a : Address) : Prop :=
  ∃ i < tableBytes, a = query + BitVec.ofNat 64 i

structure Boundary (placement : Placement) (initial : Machine)
    (base state query stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, 40⟩ : Region).Valid
  stateAligned : state.toNat % 8 = 0
  code : (⟨base, executableExtent⟩ : Region).Valid
  queryExtent : (⟨query, tableBytes⟩ : Region).Valid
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
  fields : Fields (fun a => mappedBytes (placement.view initial) a 8) (fun a => mappedBytes (placement.view initial) a 1) state q
  table : Table (fun a => mappedBytes (placement.view initial) a 8) (fun a => mappedBytes (placement.view initial) a 1) q query q.entries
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
  write : ∀ a, InTable query a → ∀ d : Nat, d % 8 = 0 → d ≤ 48 → ∀ t, Stable placement initial t →
    VarintLength.RISCV64.OrdinaryWordWrite t (a + BitVec.ofNat 64 d)
      (placement.physical (a + BitVec.ofNat 64 d))
  wordAligned : ∀ a, InTable query a → ∀ d : Nat, d % 8 = 0 → d ≤ 48 →
    (a + BitVec.ofNat 64 d).toNat % 8 = 0
  contiguous : ∀ a, InTable query a → ∀ d : Nat, d % 8 = 0 → d ≤ 48 → ∀ j < 8,
    placement.physical (a + BitVec.ofNat 64 d + BitVec.ofNat 64 j) =
      placement.physical (a + BitVec.ofNat 64 d) + BitVec.ofNat 64 j
  ordinaryOutput : ∀ a, Owned q query a → placement.ordinary (placement.physical a)
  outputCodeApart : ∀ a, Owned q query a → ∀ i < executableExtent,
    placement.physical (base + BitVec.ofNat 64 i) ≠ placement.physical a
  outputJobApart : ∀ a, Owned q query a → ∀ i < 40,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical a
  outputReturnApart : ∀ a, Owned q query a → ∀ i < 2,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical a
  distinct : ∀ a b, Owned q query a → Owned q query b →
    placement.physical a = placement.physical b → a = b

def event (base : Address) (i : Fin 26) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def byteTrace (b request p : Address) (i n : Nat) : List Observation :=
  compareBytes [event b 10]
    (fun i => [event b 10, event b 11, event b 12, event b 13 (some ((request + BitVec.ofNat 64 i + 8),1)), event b 14 (some ((p + BitVec.ofNat 64 i + 24),1)), event b 15, event b 16, event b 17, event b 18]) i n

def finishTrace (b p : Address) (hit : Bool) : List Observation :=
  [event b 19] ++ (if hit then [event b 20 (some (p,8))] else []) ++ [event b 21, event b 22, event b 23]

def visitTrace (b request p : Address) (count : Nat) : Tag → List Observation
  | .vacant => [event b 3, event b 4 (some (p,8)), event b 5] ++ [event b 21, event b 22, event b 23]
  | .other => [event b 3, event b 4 (some (p,8)), event b 5] ++ [event b 6 (some ((p + 16),8)), event b 7] ++ [event b 21, event b 22, event b 23]
  | .checked hit => [event b 3, event b 4 (some (p,8)), event b 5] ++ [event b 6 (some ((p + 16),8)), event b 7] ++ [event b 8, event b 9] ++
      byteTrace b request p 0 count ++ finishTrace b p hit

def loopTrace (b request row : Address) (count : Nat) (tags : List Tag) : List Observation :=
  scan [event b 3, event b 24, event b 25] (fun p => visitTrace b request p count) row tags

def publicTrace (b request row : Address) (q : Request) : List Observation :=
  [event b 0, event b 1, event b 2 (some (request,8))] ++ loopTrace b request row q.count (slots q)

end Libp2p.PromiseKeep.RISCV64
