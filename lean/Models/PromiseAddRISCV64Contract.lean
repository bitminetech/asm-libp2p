import Proofs.VarintPutRISCV64RAM
import Models.VarintLengthRISCV64
import Models.PromiseAddRISCV64
import Models.RISCV64Placement
import Reference.PromiseAdd

namespace Libp2p.PromiseAdd.RISCV64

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
  | field (d : Nat) (aligned : d % 8 = 0) (fits : d < 64) :
    Borrowed q state query (state + BitVec.ofNat 64 d) 8
  | row (p : Address) (h : InTable query p) : Borrowed q state query p 8

def Owned (_q : Request) (query a : Address) : Prop :=
  ∃ i < tableBytes, a = query + BitVec.ofNat 64 i

structure Boundary (placement : Placement) (initial : Machine)
    (base state query stop : Address) (q : Request) : Prop where
  valid : Valid q
  stateExtent : (⟨state, 64⟩ : Region).Valid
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
  fields : Fields (fun a => mappedBytes (placement.view initial) a 8) state q
  table : Table (fun a => mappedBytes (placement.view initial) a 8) query q.peers
  aligned : ∀ a n, Borrowed q state query a n → a.toNat % 8 = 0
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
  outputJobApart : ∀ a, Owned q query a → ∀ i < 64,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical a
  outputReturnApart : ∀ a, Owned q query a → ∀ i < 2,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical a
  distinct : ∀ a b, Owned q query a → Owned q query b →
    placement.physical a = placement.physical b → a = b

def event (base : Address) (i : Fin 26) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def foundTrace (b request p : Address) : List Observation :=
  [event b 8 (some (request,8)), event b 9 (some (p,8)), event b 10 (some ((request + 8),8)),
    event b 11 (some ((request + 56),8)), event b 12, event b 13 (some ((p + 8),8)),
    event b 14 (some ((request + 16),8)), event b 15 (some ((p + 16),8)), event b 16 (some ((request + 24),8)),
    event b 17 (some ((p + 24),8)), event b 18 (some ((request + 32),8)), event b 19 (some ((p + 32),8)),
    event b 20 (some ((request + 40),8)), event b 21 (some ((p + 40),8)), event b 22 (some ((request + 48),8)),
    event b 23 (some ((p + 48),8)), event b 24, event b 25]

def loopTrace (b request row : Address) (vacant : List Bool) : List Observation :=
  scan [event b 2, event b 24, event b 25]
    (fun p => [event b 2, event b 3 (some (p,8)), event b 4])
    [event b 5, event b 6, event b 7]
    (fun p => foundTrace b request p) row vacant

def publicTrace (b request row : Address) (q : Request) : List Observation :=
  [event b 0, event b 1] ++ loopTrace b request row (slots q)

end Libp2p.PromiseAdd.RISCV64
