import Models.PartialFlagsRISCV64
import Models.RISCV64Placement
import Reference.PartialFlags

namespace Libp2p.PartialFlags.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Machine-local registers changed by the leaf or instruction retirement. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 => true
  | _ => false

structure Stable (placement : Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  memory : RAMFrame placement.ordinary s t

structure CallData where
  snapshot : Input
  bytes : Nat

inductive Borrowed (state query : Address) (data : CallData) : Address → Nat → Prop
  | config : Borrowed state query data (offset state stateConfigOffset) 8
  | peer (enabled : data.snapshot.enabled ≠ 0#64) :
      Borrowed state query data query 8
  | peerTable (enabled : data.snapshot.enabled ≠ 0#64) :
      Borrowed state query data (offset state statePeerTableOffset) 8
  | capability (enabled : data.snapshot.enabled ≠ 0#64) :
      Borrowed state query data data.snapshot.capabilityAddress 8
  | topic (enabled : data.snapshot.enabled ≠ 0#64) (supported : negotiated data.snapshot.capability = true) :
      Borrowed state query data (offset query topicQueryOffset) 8
  | topicCount (enabled : data.snapshot.enabled ≠ 0#64) (supported : negotiated data.snapshot.capability = true) :
      Borrowed state query data (offset state stateTopicCountOffset) 8
  | subscriptionTable (enabled : data.snapshot.enabled ≠ 0#64)
      (supported : negotiated data.snapshot.capability = true) :
      Borrowed state query data (offset state stateSubscriptionTableOffset) 8
  | subscription (enabled : data.snapshot.enabled ≠ 0#64)
      (supported : negotiated data.snapshot.capability = true) :
      Borrowed state query data data.snapshot.subscriptionAddress 8

structure Boundary (placement : Placement) (initial : Machine)
    (base state query output stop : Address) (data : CallData) : Prop where
  geometry : data.snapshot.Geometry data.bytes
  stateMatches : data.snapshot.state = state
  queryMatches : data.snapshot.query = query
  outputMatches : data.snapshot.output = output
  snapshot : ∀ a, data.snapshot.read a = mappedBytes (placement.view initial) a 8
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
  profile : ∀ t, Stable placement initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ subset : Bool, (currentlyEnabled .Ext_Zmmul).run t = .ok subset t
  fetch : ∀ t, Stable placement initial t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨base, executableExtent⟩ a n →
      ReadAt (placement.view t) t a (placement.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query data a n →
    ReadAt (placement.view t) t a (placement.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable placement initial t → ∀ a n, Borrowed state query data a n →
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
  outputStateApart : ∀ i < data.bytes, ∀ j < 8,
    placement.physical (state + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputQueryApart : ∀ i < 16, ∀ j < 8,
    placement.physical (query + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j
  outputReturnApart : ∀ i < 2, ∀ j < 8,
    placement.physical (stop + BitVec.ofNat 64 i) ≠ placement.physical output + BitVec.ofNat 64 j

def event (base : Address) (i : Fin 27) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

def path (i : Input) : List (Fin 27) :=
  if i.enabled = 0#64 then [0, 1, 23, 24, 25, 26]
  else if negotiated i.capability then
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26]
  else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26]

def projected (base : Address) (i : Input) (site : Fin 27) : Observation :=
  event base site (match site.val with
    | 0 => some (offset i.state stateConfigOffset, 8)
    | 2 => some (i.query, 8)
    | 3 => some (offset i.state statePeerTableOffset, 8)
    | 8 => some (i.capabilityAddress, 8)
    | 11 => some (offset i.state stateTopicCountOffset, 8)
    | 13 => some (offset i.query topicQueryOffset, 8)
    | 16 => some (offset i.state stateSubscriptionTableOffset, 8)
    | 19 => some (i.subscriptionAddress, 8)
    | 24 => some (i.output, 8)
    | _ => none)

def publicTrace (base : Address) (data : CallData) : List Observation :=
  (path data.snapshot).map (projected base data.snapshot)

end Libp2p.PartialFlags.RISCV64
