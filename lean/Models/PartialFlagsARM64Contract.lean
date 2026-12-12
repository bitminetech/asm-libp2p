import Models.PartialFlagsARM64
import Models.SeenDeliveredARM64Contract

namespace Libp2p.PartialFlags.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev permitted := Libp2p.SeenDelivered.ARM64.permitted

def input (s : State) : Input :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.mem.read64⟩

def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = offset start i.val

structure CallBoundary (base : Word) (s : State) (bytes : Nat) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 96 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  layout : (input s).Geometry bytes
  readConfig : s.mem.canRead (offset (input s).state stateConfigOffset) 8 = true
  readPeer : (input s).enabled ≠ 0 → s.mem.canRead (input s).query 8 = true
  readPeerTable : (input s).enabled ≠ 0 →
    s.mem.canRead (offset (input s).state statePeerTableOffset) 8 = true
  readCapability : (input s).enabled ≠ 0 →
    s.mem.canRead (input s).capabilityAddress 8 = true
  readTopic : (input s).enabled ≠ 0 → negotiated (input s).capability = true →
    s.mem.canRead (offset (input s).query topicQueryOffset) 8 = true
  readTopicCount : (input s).enabled ≠ 0 → negotiated (input s).capability = true →
    s.mem.canRead (offset (input s).state stateTopicCountOffset) 8 = true
  readSubscriptionTable : (input s).enabled ≠ 0 → negotiated (input s).capability = true →
    s.mem.canRead (offset (input s).state stateSubscriptionTableOffset) 8 = true
  readSubscription : (input s).enabled ≠ 0 → negotiated (input s).capability = true →
    s.mem.canRead (input s).subscriptionAddress 8 = true
  writeResult : s.mem.canWrite (input s).output 8 = true
  separateCode : ∀ (i : Fin 24) (j : Fin 4) (k : Fin 8),
    offset base (4 * i.val) + BitVec.ofNat 64 j.val ≠ offset (input s).output k.val
  resultOutsideState : ∀ k : Fin 8, ¬ Contains (input s).state bytes (offset (input s).output k.val)
  resultOutsideQuery : ∀ k : Fin 8, ¬ Contains (input s).query 16 (offset (input s).output k.val)
  resultOutsideReturn : ∀ k : Fin 8, ¬ Contains (s.readReg64 .lr) 4 (offset (input s).output k.val)
  returnOutsideLeaf : ∀ i : Fin 24, s.readReg64 .lr ≠ offset base (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  stackAlignment : s.sp.toNat % 16 = 0

inductive Access where
  | read (address : Word) (width : Nat)
  | write (address : Word) (width : Nat)
  deriving DecidableEq

def accesses (s : State) : Instr → List Access
  | .ldr _ width _ _ mode => [.read (evalAddrMode s mode).1 width.bytes]
  | .ldp .W64 false _ _ mode =>
    let address := (evalAddrMode s mode).1
    [.read address 8, .read (address + 8) 8]
  | .str width _ mode => [.write (evalAddrMode s mode).1 width.bytes]
  | _ => []

abbrev Observation := Word × List Access

inductive ObservedStep (base : Word) : State → Observation → State → Prop
  | retire {s : State} (site : Fin 24)
      (running : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val])
      (grant : permitted s instructions[site.val]) :
      ObservedStep base s (s.pc, accesses s instructions[site.val])
        ((program base).evalInst instructions[site.val] s)

inductive ObservedRun (base : Word) : State → List Observation → State → Prop
  | done (s : State) : ObservedRun base s [] s
  | next {s u t : State} {event : Observation} {rest : List Observation}
      (current : ObservedStep base s event u)
      (following : ObservedRun base u rest t) :
      ObservedRun base s (event :: rest) t

def Separate (event : Observation) (address : Word) : Prop :=
  (∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ address) ∧
  (∀ p n, Access.read p n ∈ event.2 ∨ Access.write p n ∈ event.2 →
    ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ address)

abbrev Write := Word × BitVec 8

def Disjoint (writes : List Write) (events : List Observation) : Prop :=
  ∀ w ∈ writes, ∀ event ∈ events, Separate event w.1

inductive Interleaves (base : Word) : State → List Observation → State → Prop
  | done (s : State) : Interleaves base s [] s
  | cpu {s u t : State} {event : Observation} {rest : List Observation}
      (one : ObservedStep base s event u) (tail : Interleaves base u rest t) :
      Interleaves base s (event :: rest) t
  | peer {s t : State} {events : List Observation} (a : Word) (b : BitVec 8)
      (apart : ∀ event ∈ events, Separate event a)
      (allowed : s.mem.canWrite a 1 = true)
      (later : Interleaves base (patchState s a b) events t) :
      Interleaves base s events t

def path (i : Input) : List Nat :=
  if i.enabled = 0#64 then [0, 1, 20, 21, 22, 23]
  else if negotiated i.capability then
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]
  else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 23]

def projected (base : Word) (i : Input) (site : Nat) : Observation :=
  (offset base (4 * site),
    match site with
    | 0 => [.read (offset i.state stateConfigOffset) 8]
    | 2 => [.read i.query 8]
    | 3 => [.read (offset i.state statePeerTableOffset) 8]
    | 7 => [.read i.capabilityAddress 8]
    | 10 => [.read (offset i.state stateTopicCountOffset) 8]
    | 11 => [.read (offset i.query topicQueryOffset) 8]
    | 13 => [.read (offset i.state stateSubscriptionTableOffset) 8]
    | 17 => [.read i.subscriptionAddress 8]
    | 21 => [.write i.output 8]
    | _ => [])

def trace (base : Word) (i : Input) : List Observation := (path i).map (projected base i)

end Libp2p.PartialFlags.ARM64
