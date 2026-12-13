import Models.WantsPartialX86_64
import Requirements.PartialFlagsX86_64Equal
import Requirements.TopicAtX86_64Equal
import Proofs.MplexHeader

namespace Libp2p.WantsPartial.X86_64

open X86
open MplexHeader (Span Disjoint)
open VarintLength.X86_64 (applyStateWrites)

abbrev Addr := Val
abbrev Access := Bool × Addr × Nat
abbrev Event := Addr × List Access
abbrev PeerWrite := Addr × BitVec 8
abbrev Rights := PartialFlags.X86_64.Rights

def site (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 offsets[i]!
def frame (s : Cpu) : Addr := s.regs.rsp - 48
def slot (s : Cpu) (i : Nat) : Addr := frame s + BitVec.ofNat 64 (8 * i)
def stateAddr (s : Cpu) : Addr := s.regs.rdi
def queryAddr (s : Cpu) : Addr := s.regs.rsi
def outputAddr (s : Cpu) : Addr := s.regs.rdx
def topicIndexAddr (s : Cpu) : Addr := queryAddr s + 8

def input (s : Cpu) : Input :=
  ⟨⟨stateAddr s, queryAddr s, outputAddr s, s.mem.readSize .q⟩,
    (s.mem.readSize .q (stateAddr s)).toNat⟩

def topicAddress (s : Cpu) : Addr :=
  PartialFlags.offset (stateAddr s)
    (TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat + topicFlagsOffset)

def callerReturn (s : Cpu) : Addr := s.mem.readSize .q s.regs.rsp

structure Entry (rights : Rights) (base : Addr) (s : Cpu) : Prop where
  layout : (input s).Geometry
  wrapperImage : HasImage base s.mem
  flagsImage : PartialFlags.X86_64.ImageLoaded (flagsEntry base) s.mem
  topicImage : TopicAt.X86_64.ImageLoaded (topicEntry base) s.mem
  flagsExtent : (flagsEntry base).toNat + PartialFlags.X86_64.image.length ≤ 2^64
  running : s.ms = none
  pc : s.rip = base
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : 48 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  stackCanonical : ∀ i : Fin 56, canonical (frame s + BitVec.ofNat 64 i.val) = true
  stateCanonical : ∀ i < (input s).bytes, canonical (stateAddr s + BitVec.ofNat 64 i) = true
  queryCanonical : ∀ i : Fin 16, canonical (queryAddr s + BitVec.ofNat 64 i.val) = true
  outputCanonical : ∀ i : Fin 8, canonical (outputAddr s + BitVec.ofNat 64 i.val) = true
  flagsCanonical : canonical (flagsEntry base) = true ∧
    PartialFlags.X86_64.Branches (flagsEntry base)
  topicCanonical : canonical (topicEntry base) = true
  resumeCanonical : canonical (flagsResume base) = true ∧ canonical (topicResume base) = true
  returnCanonical : canonical (callerReturn s) = true
  stackReadable : ∀ i : Fin 7, rights.read (slot s i.val) 8
  stackWritable : ∀ i : Fin 6, rights.write (slot s i.val) 8
  stateReadable : ∀ off width, off + width ≤ (input s).bytes →
    rights.read (PartialFlags.offset (stateAddr s) off) width
  queryReadable : ∀ off width, off + width ≤ 16 →
    rights.read (PartialFlags.offset (queryAddr s) off) width
  outputWritable : rights.write (outputAddr s) 8
  executable : ∀ a, (Span base image.length a ∨
      Span (flagsEntry base) PartialFlags.X86_64.image.length a ∨
      Span (topicEntry base) TopicAt.X86_64.image.length a) → rights.execute a 1
  stateFrame : Disjoint (stateAddr s) (input s).bytes (frame s) 56
  queryFrame : Disjoint (queryAddr s) 16 (frame s) 56
  outputFrame : Disjoint (outputAddr s) 8 (frame s) 56
  outputState : Disjoint (outputAddr s) 8 (stateAddr s) (input s).bytes
  outputQuery : Disjoint (outputAddr s) 8 (queryAddr s) 16
  frameImage : Disjoint (frame s) 56 base image.length
  frameFlags : Disjoint (frame s) 56 (flagsEntry base) PartialFlags.X86_64.image.length
  frameTopic : Disjoint (frame s) 56 (topicEntry base) TopicAt.X86_64.image.length
  outputImage : Disjoint (outputAddr s) 8 base image.length
  outputFlags : Disjoint (outputAddr s) 8 (flagsEntry base) PartialFlags.X86_64.image.length
  outputTopic : Disjoint (outputAddr s) 8 (topicEntry base) TopicAt.X86_64.image.length
  returnOutside : ¬ Span base image.length (callerReturn s) ∧
    ¬ Span (flagsEntry base) PartialFlags.X86_64.image.length (callerReturn s) ∧
    ¬ Span (topicEntry base) TopicAt.X86_64.image.length (callerReturn s)

def observation (s : Cpu) (op : Instr) : Event :=
  match op.op with
  | .call (.rel _) => (s.rip, [(true, s.regs.rsp - 8, 8)])
  | _ => TopicAt.X86_64.observation s op

def flagsAccess (ev : VarintPut.X86_64.Observation) : Event :=
  (ev.pc, (ev.read.toList.map fun (p,n) => (false,p,n)) ++
    (ev.write.toList.map fun (p,n) => (true,p,n)))

def grant (rights : Rights) (e : Event) : Prop :=
  ∀ w a n, (w,a,n) ∈ e.2 → if w then rights.write a n else rights.read a n

inductive Step (rights : Rights) (base : Addr) : Cpu → Cpu → Event → Prop
  | wrapper {s : Cpu} (i : Fin 24) (running : s.ms = none)
      (pc : s.rip = site base i.val) (fetched : fetch base s = some instructions[i.val]!)
      (access : grant rights (observation s instructions[i.val]!))
      (code : ∀ j : Fin instructions[i.val]!.len,
        rights.execute (s.rip + BitVec.ofNat 64 j.val) 1) :
      Step rights base s (step instructions[i.val]! s) (observation s instructions[i.val]!)
  | flags {s : Cpu} (i : Fin 20) (running : s.ms = none)
      (inside : Span (flagsEntry base) PartialFlags.X86_64.image.length s.rip)
      (fetched : PartialFlags.X86_64.fetch (flagsEntry base) s =
        some PartialFlags.X86_64.instructions[i.val]!)
      (access : PartialFlags.X86_64.permits rights s i.val)
      (code : ∀ j : Fin PartialFlags.X86_64.instructions[i.val]!.len,
        rights.execute (s.rip + BitVec.ofNat 64 j.val) 1) :
      Step rights base s (step PartialFlags.X86_64.instructions[i.val]! s)
        (flagsAccess (PartialFlags.X86_64.observationAt s i.val))
  | topic {s t : Cpu} {event : Event}
      (inside : Span (topicEntry base) TopicAt.X86_64.image.length event.1)
      (access : grant rights event)
      (code : ∀ j : Fin TopicAt.X86_64.image.length,
        rights.execute (topicEntry base + BitVec.ofNat 64 j.val) 1)
      (run : TopicAt.X86_64.ObservedStep (topicEntry base) s t event) :
      Step rights base s t event

inductive Retires (rights : Rights) (base : Addr) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires rights base [] s s
  | next : Step rights base s t e → Retires rights base rest t u → Retires rights base (e :: rest) s u

inductive Interleaves (rights : Rights) (base : Addr) : List Event → List (List PeerWrite) → Cpu → Cpu → Prop
  | done (s : Cpu) (tail : List PeerWrite) :
      Interleaves rights base [] [tail] s (applyStateWrites s tail)
  | cpu : Step rights base (applyStateWrites s batch) t e →
      Interleaves rights base rest slots t u → Interleaves rights base (e :: rest) (batch :: slots) s u

def wrapperAccess (base : Addr) (s : Cpu) (i : Nat) : Event :=
  (site base i, match i with
    | 1 => [(true, slot s 1, 8)]
    | 2 => [(true, slot s 2, 8)]
    | 3 => [(true, slot s 3, 8)]
    | 5 | 10 => [(true, slot s 0, 8)]
    | 6 | 12 => [(false, slot s 1, 8)]
    | 7 => [(false, slot s 2, 8)]
    | 11 => [(false, slot s 5, 8)]
    | 13 => [(false, topicAddress s, 8)]
    | 15 => [(false, slot s 4, 8)]
    | 19 => [(false, slot s 3, 8)]
    | 20 => [(true, outputAddr s, 8)]
    | 23 => [(false, slot s 6, 8)]
    | _ => [])

def flagsInput (s : Cpu) : PartialFlags.Input :=
  {(input s).toInput with output := slot s 4}

def fullTrace (base : Addr) (s : Cpu) : List Event :=
  (List.range 6).map (wrapperAccess base s) ++
    (PartialFlags.X86_64.trace (flagsEntry base) (slot s 0) (flagsInput s)).map flagsAccess ++
    [6, 7, 8, 9, 10].map (wrapperAccess base s) ++
    TopicAt.X86_64.path.map (TopicAt.X86_64.eventAt (topicEntry base) (topicIndexAddr s)
      (PartialFlags.offset (stateAddr s) TopicAt.topicOffsetField) (slot s 5) (slot s 0)) ++
    (List.range 13).map (fun i => wrapperAccess base s (i + 11))

def savedMemory (base : Addr) (s : Cpu) : Mem :=
  let state := s.mem.writeSize .q (slot s 1) (stateAddr s)
  let query := state.writeSize .q (slot s 2) (queryAddr s)
  let output := query.writeSize .q (slot s 3) (outputAddr s)
  let flagsReturn := output.writeSize .q (slot s 0) (flagsResume base)
  let flags := flagsReturn.writeSize .q (slot s 4) (flagsInput s).result
  let topicReturn := flags.writeSize .q (slot s 0) (topicResume base)
  topicReturn.writeSize .q (slot s 5)
    (BitVec.ofNat 64 (TopicAt.slotOffset (input s).topicTable.toNat (input s).topic.toNat))

def finalMemory (base : Addr) (s : Cpu) : Mem :=
  (savedMemory base s).writeSize .q (outputAddr s) (input s).outcome

def Protected (base : Addr) (s : Cpu) (address : Addr) : Prop :=
  Span base image.length address ∨
  Span (flagsEntry base) PartialFlags.X86_64.image.length address ∨
  Span (topicEntry base) TopicAt.X86_64.image.length address ∨
  Span (frame s) 56 address ∨ Span (stateAddr s) (input s).bytes address ∨
  Span (queryAddr s) 16 address ∨ Span (outputAddr s) 8 address

def Run (rights : Rights) (base : Addr) (s t : Cpu) : Prop :=
  Retires rights base (fullTrace base s) s t

end Libp2p.WantsPartial.X86_64
