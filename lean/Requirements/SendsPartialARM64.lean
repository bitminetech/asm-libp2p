import Models.SendsPartialARM64
import Requirements.PartialFlagsARM64Equal
import Requirements.TopicAtARM64Equal
import Proofs.MplexHeader

namespace Libp2p.SendsPartial.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open VarintLength.ARM64 (ambient applyStateWrites)

abbrev Access := Addr × List (Addr × Nat × Bool)
abbrev PeerWrite := Addr × BitVec 8

def frame (s : State) : Addr := s.sp - 64
def slot (s : State) (i : Nat) : Addr := frame s + BitVec.ofNat 64 (8 * i)
def stateAddr (s : State) : Addr := s.readReg64 .x0
def queryAddr (s : State) : Addr := s.readReg64 x1
def outputAddr (s : State) : Addr := s.readReg64 x2
def topicIndexAddr (s : State) : Addr := queryAddr s + 8
def input (s : State) : Input :=
  ⟨⟨stateAddr s, queryAddr s, outputAddr s, s.mem.read64⟩,
    (s.mem.read64 (stateAddr s)).toNat⟩
def topicAddress (s : State) : Addr :=
  PartialFlags.offset (stateAddr s)
    (TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat + topicFlagsOffset)

structure Entry (base : Addr) (s : State) : Prop where
  layout : (input s).Geometry
  image : HasImage base s.mem
  flagsImage : PartialFlags.ARM64.HasImage (flagsEntry base) s.mem
  topicImage : TopicAt.ARM64.HasImage (topicEntry base) s.mem
  flagsExtent : (flagsEntry base).toNat + 96 ≤ 2^64
  running : s.status = .Running
  pc : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  stackExtent : 64 ≤ s.sp.toNat
  stackReadable : ∀ i : Fin 7, s.mem.canRead (slot s i.val) 8 = true
  stackWritable : ∀ i : Fin 7, s.mem.canWrite (slot s i.val) 8 = true
  stateReadable : ∀ offset width, offset + width ≤ (input s).bytes →
    s.mem.canRead (PartialFlags.offset (stateAddr s) offset) width = true
  queryReadable : ∀ offset width, offset + width ≤ 16 →
    s.mem.canRead (PartialFlags.offset (queryAddr s) offset) width = true
  outputWritable : s.mem.canWrite (outputAddr s) 8 = true
  stateFrame : Disjoint (stateAddr s) (input s).bytes (frame s) 64
  queryFrame : Disjoint (queryAddr s) 16 (frame s) 64
  outputFrame : Disjoint (outputAddr s) 8 (frame s) 64
  outputState : Disjoint (outputAddr s) 8 (stateAddr s) (input s).bytes
  outputQuery : Disjoint (outputAddr s) 8 (queryAddr s) 16
  frameImage : Disjoint (frame s) 64 base 84
  frameFlags : Disjoint (frame s) 64 (flagsEntry base) 96
  frameTopic : Disjoint (frame s) 64 (topicEntry base) 28
  frameReturn : Disjoint (frame s) 64 (s.readReg64 .lr) 4
  outputImage : Disjoint (outputAddr s) 8 base 84
  outputFlags : Disjoint (outputAddr s) 8 (flagsEntry base) 96
  outputTopic : Disjoint (outputAddr s) 8 (topicEntry base) 28
  outputReturn : Disjoint (outputAddr s) 8 (s.readReg64 .lr) 4
  returnOutside : ¬ Span base 84 (s.readReg64 .lr) ∧
    ¬ Span (flagsEntry base) 96 (s.readReg64 .lr) ∧
    ¬ Span (topicEntry base) 28 (s.readReg64 .lr)

def observed (s : State) (op : Instr) : Access :=
  (s.pc, match op with
    | .stp .W64 _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, true), (a + 8, 8, true)]
    | .ldp .W64 _ _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, false), (a + 8, 8, false)]
    | .str width _ mode => [((evalAddrMode s mode).1, width.bytes, true)]
    | .ldr _ width _ _ mode => [((evalAddrMode s mode).1, width.bytes, false)]
    | _ => [])

def granted (s : State) (op : Instr) : Prop :=
  (∀ a n w, (a, n, w) ∈ (observed s op).2 →
    (if w then s.mem.canWrite a n else s.mem.canRead a n) = true) ∧
  (match op with
    | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode | .str _ _ mode | .ldr _ _ _ _ mode =>
      mode.baseReg = .sp → s.spAligned = true
    | _ => True)

def flagsAccess (o : PartialFlags.ARM64.Observation) : Access :=
  (o.1, o.2.map fun
    | .read a n => (a, n, false)
    | .write a n => (a, n, true))

def topicAccess (base : Addr) (o : TopicAt.ARM64.Access) : Access :=
  (o.1, o.2.toList.map fun (a, n) => (a, n, o.1 == base + 16))

inductive Step (base : Addr) : State → State → Access → Prop
  | wrapper {s : State} (i : Fin 21)
      (running : s.status = .Running)
      (atSite : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | flags : Span (flagsEntry base) 96 o.1 →
      PartialFlags.ARM64.ObservedStep (flagsEntry base) s o t →
      Step base s t (flagsAccess o)
  | topic : Span (topicEntry base) 28 o.1 →
      TopicAt.ARM64.ObservedStep (TopicAt.ARM64.program (topicEntry base)) s t o →
      Step base s t (topicAccess (topicEntry base) o)

inductive Retires (base : Addr) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t e → Retires base rest t u → Retires base (e :: rest) s u

inductive Interleaves (base : Addr) : List Access → List (List PeerWrite) → State → State → Prop
  | done (s : State) (tail : List PeerWrite) : Interleaves base [] [tail] s (applyStateWrites s tail)
  | cpu : Step base (applyStateWrites s batch) t e →
      Interleaves base rest slots t u → Interleaves base (e :: rest) (batch :: slots) s u

def wrapperAccess (base : Addr) (s : State) (i : Nat) : Access :=
  (site base i, match i with
    | 0 => [(slot s 0, 8, true), (slot s 1, 8, true)]
    | 2 => [(slot s 2, 8, true), (slot s 3, 8, true)]
    | 3 => [(slot s 4, 8, true)]
    | 6 => [(slot s 2, 8, false), (slot s 3, 8, false)]
    | 10 => [(slot s 2, 8, false)]
    | 11 => [(slot s 5, 8, false), (slot s 6, 8, false)]
    | 13 => [(topicAddress s, 8, false)]
    | 16 => [(slot s 4, 8, false)]
    | 17 => [(outputAddr s, 8, true)]
    | 19 => [(slot s 0, 8, false), (slot s 1, 8, false)]
    | _ => [])

def flagsInput (s : State) : PartialFlags.Input :=
  {(input s).toInput with output := slot s 5}

def fullTrace (base : Addr) (s : State) : List Access :=
  (List.range 6).map (wrapperAccess base s) ++
    (PartialFlags.ARM64.trace (flagsEntry base) (flagsInput s)).map flagsAccess ++
    [6, 7, 8, 9].map (wrapperAccess base s) ++
    TopicAt.ARM64.path.map (topicAccess (topicEntry base) ∘
      TopicAt.ARM64.eventAt (topicEntry base) (topicIndexAddr s)
        (PartialFlags.offset (stateAddr s) TopicAt.topicOffsetField) (slot s 6)) ++
    (List.range 11).map (fun i => wrapperAccess base s (i + 10))

def savedMemory (s : State) : Memory :=
  let framePointer := s.mem.write64 (slot s 0) (s.readReg64 .x29)
  let returnAddress := framePointer.write64 (slot s 1) (s.readReg64 .lr)
  let state := returnAddress.write64 (slot s 2) (stateAddr s)
  let query := state.write64 (slot s 3) (queryAddr s)
  query.write64 (slot s 4) (outputAddr s)

def finalMemory (s : State) : Memory :=
  let flags := (savedMemory s).write64 (slot s 5) (flagsInput s).result
  let topic := flags.write64 (slot s 6)
    (BitVec.ofNat 64 (TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat))
  topic.write64 (outputAddr s) (input s).outcome

def Protected (base : Addr) (s : State) (address : Addr) : Prop :=
  Span base 84 address ∨ Span (flagsEntry base) 96 address ∨ Span (topicEntry base) 28 address ∨
  Span (s.readReg64 .lr) 4 address ∨ Span (frame s) 64 address ∨
  Span (stateAddr s) (input s).bytes address ∨ Span (queryAddr s) 16 address ∨
  Span (outputAddr s) 8 address

def Run (base : Addr) (s t : State) : Prop := Retires base (fullTrace base s) s t

end Libp2p.SendsPartial.ARM64
