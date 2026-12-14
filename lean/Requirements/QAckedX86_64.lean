import Models.QAckedX86_64
import Reference.QAcked
import Requirements.QStreamOfX86_64
import Models.VarintLengthX86_64Trace
import Proofs.MplexHeader

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span Disjoint)
open QStreamBind (stateStartField stateCountField mapField)
open VarintLength.X86_64 (applyStateWrites)

variable [placement : Placement]

def frame (s : Cpu) : Val := s.regs.rsp - 112#64
def slot (s : Cpu) (i : Fin 15) : Val := frame s + BitVec.ofNat 64 (8 * i.val)

abbrev ack (s : Cpu) : Val := s.regs.rdi
abbrev node (s : Cpu) : Val := s.regs.rsi

def field (s : Cpu) (offset : Nat) : Val := node s + BitVec.ofNat 64 offset
def flight (s : Cpu) (q : QStreamOf.Lookup) := field s (q.slot + flightField)
def count (s : Cpu) := s.mem.readSize .q (ack s + 8#64)
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def site (base : Val) (i : Nat) := base + BitVec.ofNat 64 offsets[i]!

structure Entry (base : Val) (s : Cpu) (q : QStreamOf.Lookup) : Prop where
  wrapper : HasImage base s.mem
  callee : QStreamOf.X86_64.ImageLoaded (leaf base) s.mem
  running : s.ms = none
  entryPC : s.rip = base
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : 112 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 ≤ 2^64
  nodeAligned : (node s).toNat % 8 = 0
  ackAligned : (ack s).toNat % 8 = 0
  stateExtent : (node s).toNat + q.extent ≤ 2^64
  ackExtent : (ack s).toNat + ackBytes ≤ 2^64
  stackCanonical : ∀ i : Fin 120, canonical (frame s + BitVec.ofNat 64 i.val) = true
  nodeCanonical : ∀ i < q.extent, canonical (field s i) = true
  ackCanonical : ∀ i : Fin 16, canonical (ack s + BitVec.ofNat 64 i.val) = true
  jumpCanonical : canonical (base + 87#64) = true
  calleeCanonical : canonical (leaf base) = true
  missCanonical : canonical (leaf base + 64#64) = true
  hitCanonical : canonical (leaf base + 66#64) = true
  resumeCanonical : canonical (base + 46#64) = true
  returnCanonical : canonical (returnPC s) = true
  handleWord : s.mem.readSize .q (ack s) = q.handle
  countWord : s.mem.readSize .q (field s stateCountField) = BitVec.ofNat 64 q.geometry.count
  startWord : s.mem.readSize .q (field s stateStartField) = BitVec.ofNat 64 q.geometry.start
  mapWord : s.mem.readSize .q (field s mapField) = BitVec.ofNat 64 q.map
  indexWord : q.key < q.geometry.count → s.mem.readSize .d (field s q.mapWord) = q.index.setWidth 64
  liveWord : q.index.toNat < q.geometry.count →
    s.mem.readSize .d (field s (q.slot + QStreamOf.liveField)) = q.live.setWidth 64
  idWord : q.index.toNat < q.geometry.count → q.live ≠ 0 →
    s.mem.readSize .q (field s (q.slot + QStreamOf.idField)) = q.id
  stateFrame : Disjoint (node s) q.extent (frame s) 120
  ackFrame : Disjoint (ack s) ackBytes (frame s) 120
  ackState : Disjoint (ack s) ackBytes (node s) q.extent
  wrapperFrame : Disjoint base image.length (frame s) 120
  calleeFrame : Disjoint (leaf base) QStreamOf.X86_64.image.length (frame s) 120
  stateWrapper : Disjoint (node s) q.extent base image.length
  stateCallee : Disjoint (node s) q.extent (leaf base) QStreamOf.X86_64.image.length
  codeSeparate : Disjoint base image.length (leaf base) QStreamOf.X86_64.image.length
  returnOutside : ¬ Span base image.length (returnPC s) ∧
    ¬ Span (leaf base) QStreamOf.X86_64.image.length (returnPC s)

abbrev Event := QStreamOf.X86_64.Event

def observed (s : Cpu) (inst : Instr) : Event :=
  (s.rip, match inst.op with
    | .push .q _ | .call (.rel _) => [(true, s.regs.rsp - 8#64, 8)]
    | .pop .q _ | .ret => [(false, s.regs.rsp, 8)]
    | _ => (QStreamOf.X86_64.observation s inst).2)

inductive Step (base : Val) : Cpu → Cpu → Event → Prop
  | caller {s : Cpu} (i : Fin 34)
      (live : s.ms = none) (pc : s.rip = site base i)
      (fetched : fetch base s = some instructions[i.val]!) :
      Step base s (step instructions[i.val]! s) (observed s instructions[i.val]!)
  | callee (inside : Span (leaf base) QStreamOf.X86_64.image.length event.1)
      (step : QStreamOf.X86_64.ObservedStep (leaf base) s t event) :
      Step base s t event

inductive Retires (base : Val) : List Event → Cpu → Cpu → Prop
  | done (s : Cpu) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

def spill (base : Val) (s : Cpu) (m : Mem) (i : Fin 15) : Mem :=
  let value := match i.val with
    | 0 => base + 46#64
    | 5 => s.mem.readSize .q (ack s)
    | 8 => s.regs.r15
    | 9 => s.regs.r14
    | 10 => s.regs.r13
    | 11 => s.regs.r12
    | 12 => s.regs.rbp
    | _ => s.regs.rbx
  m.writeSize .q (slot s i) value

def spent (base : Val) (s : Cpu) (n : Nat) : Mem :=
  (([13,12,11,10,9,8,5,0] : List (Fin 15)).take n).foldl (spill base s) s.mem

def referenceMemory (base : Val) (s : Cpu) (q : QStreamOf.Lookup) : Mem :=
  let after := (spent base s 8).writeSize .q (slot s 6) (BitVec.ofNat 64 q.result)
  match changedWord q (s.mem.readSize .q (flight s q)) (count s) with
  | none => after
  | some (offset, value) => after.writeSize .q (field s offset) value

def setupTrace (base : Val) (s : Cpu) : List Event :=
  (List.range 15).map fun i =>
    (site base i, match i with
      | 0 => [(true, slot s 13, 8)]
      | 1 => [(true, slot s 12, 8)]
      | 2 => [(true, slot s 11, 8)]
      | 3 => [(true, slot s 10, 8)]
      | 4 => [(true, slot s 9, 8)]
      | 5 => [(true, slot s 8, 8)]
      | 9 => [(false, ack s, 8)]
      | 10 => [(true, slot s 5, 8)]
      | 14 => [(true, slot s 0, 8)]
      | _ => [])

def lookupTrace (base : Val) (s : Cpu) (q : QStreamOf.Lookup) : List Event :=
  QStreamOf.X86_64.callTrace (leaf base)
    { s with regs := { s.regs with rdi := node s, rsi := slot s 5, rdx := slot s 6, rsp := frame s } } q

def finishTrace (base : Val) (s : Cpu) (q : QStreamOf.Lookup) : List Event :=
  [(site base 15, [(false, slot s 6, 8)]), (site base 16, []), (site base 17, [])] ++
  (if q.result = 0 then [] else [
    (site base 18, []), (site base 19, [(false, flight s q, 8)]),
    (site base 20, [(false, ack s + 8#64, 8)]), (site base 21, []),
    (site base 22, []), (site base 23, []), (site base 24, [(true, flight s q, 8)])]) ++
  [(site base 25, []), (site base 26, []),
   (site base 27, [(false, slot s 8, 8)]), (site base 28, [(false, slot s 9, 8)]),
   (site base 29, [(false, slot s 10, 8)]), (site base 30, [(false, slot s 11, 8)]),
   (site base 31, [(false, slot s 12, 8)]), (site base 32, [(false, slot s 13, 8)]),
   (site base 33, [(false, slot s 14, 8)])]

def fullTrace (base : Val) (s : Cpu) (q : QStreamOf.Lookup) :=
  setupTrace base s ++ (lookupTrace base s q ++ finishTrace base s q)

def PeerSafe (event : Event) (address : Val) : Prop :=
  ∀ w p n, (w, p, n) ∈ event.2 → ¬ Span p n address

def CodeSafe (base a : Val) : Prop :=
  ¬ Span base image.length a ∧ ¬ Span (leaf base) QStreamOf.X86_64.image.length a

abbrev PeerWrite := Val × BitVec 8

inductive Interleaves (base : Val) : Cpu → List Event → List (List PeerWrite) → Cpu → Prop where
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : Cpu} {e : Event} {trace : List Event}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

end Libp2p.QAcked.X86_64
