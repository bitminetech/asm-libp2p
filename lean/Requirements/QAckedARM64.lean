import Models.QAckedARM64
import Requirements.QStreamOfARM64
import Proofs.MplexHeader
import Reference.QAcked
import Models.VarintLengthARM64

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open QStreamBind (stateStartField stateCountField mapField)
open VarintLength.ARM64 (applyStateWrites)

variable [placement : Placement]

abbrev Access := Val × List (Val × Nat × Bool)

def observed (s : State) (inst : Instr) : Access :=
  (s.pc, match inst with
    | .stp .W64 _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, true), (a + 8, 8, true)]
    | .ldp .W64 _ _ _ mode =>
      let a := (evalAddrMode s mode).1
      [(a, 8, false), (a + 8, 8, false)]
    | .str width _ mode => [((evalAddrMode s mode).1, width.bytes, true)]
    | .ldr _ width _ _ mode => [((evalAddrMode s mode).1, width.bytes, false)]
    | _ => [])

def granted (s : State) (inst : Instr) : Prop :=
  (∀ a n w, (a, n, w) ∈ (observed s inst).2 →
    (if w then s.mem.canWrite a n else s.mem.canRead a n) = true) ∧
  (match inst with
    | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode
    | .str _ _ mode | .ldr _ _ _ _ mode =>
      mode.baseReg = .sp → s.spAligned = true
    | _ => True)

def leafAccess (event : QStreamOf.ARM64.Access) : Access :=
  (event.1, event.2.toList.map fun (w, p, n) => (p, n, w))

inductive Step (base : Val) : State → State → Access → Prop
  | caller {s : State} (i : Fin 32)
      (running : s.status = .Running)
      (pc : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | callee (inside : Span (leaf base) 92 event.1)
      (step : QStreamOf.ARM64.ObservedStep (QStreamOf.ARM64.program (leaf base)) s t event) :
      Step base s t (leafAccess event)

inductive Retires (base : Val) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u


def frame (s : State) := s.sp - 112#64
def slot (s : State) (i : Fin 14) := frame s + BitVec.ofNat 64 (8 * i.val)

abbrev ack (s : State) : Val := s.readReg64 .x0
abbrev node (s : State) : Val := s.readReg64 (.gpr 1)

def field (s : State) (offset : Nat) : Val := node s + BitVec.ofNat 64 offset
def flight (s : State) (q : QStreamOf.Lookup) := field s (q.slot + flightField)
def count (s : State) := s.mem.read64 (ack s + 8#64)

structure Entry (base : Val) (s : State) (q : QStreamOf.Lookup) : Prop where
  wrapper : HasImage base s.mem
  callee : QStreamOf.ARM64.HasImage (leaf base) s.mem
  running : s.status = .Running
  entryPC : s.pc = base
  stackAligned : s.sp.toNat % 16 = 0
  hasFrame : 112 ≤ s.sp.toNat
  nodeAligned : (node s).toNat % 8 = 0
  ackAligned : (ack s).toNat % 8 = 0
  stateExtent : (node s).toNat + q.extent ≤ 2^64
  ackExtent : (ack s).toNat + ackBytes ≤ 2^64
  stackRead : ∀ i : Fin 14, s.mem.canRead (slot s i) 8 = true
  stackWrite : ∀ i : Fin 14, s.mem.canWrite (slot s i) 8 = true
  ackRead : s.mem.canRead (ack s) 8 = true
  countRead : s.mem.canRead (ack s + 8#64) 8 = true
  handleWord : s.mem.read64 (ack s) = q.handle
  countReadable : s.mem.canRead (field s stateCountField) 8 = true
  startReadable : s.mem.canRead (field s stateStartField) 8 = true
  mapReadable : s.mem.canRead (field s mapField) 8 = true
  indexReadable : q.key < q.geometry.count → s.mem.canRead (field s q.mapWord) 4 = true
  liveReadable : q.index.toNat < q.geometry.count →
    s.mem.canRead (field s (q.slot + QStreamOf.liveField)) 4 = true
  idReadable : q.index.toNat < q.geometry.count → q.live ≠ 0 →
    s.mem.canRead (field s (q.slot + QStreamOf.idField)) 8 = true
  countWord : s.mem.read64 (field s stateCountField) = BitVec.ofNat 64 q.geometry.count
  startWord : s.mem.read64 (field s stateStartField) = BitVec.ofNat 64 q.geometry.start
  mapWord : s.mem.read64 (field s mapField) = BitVec.ofNat 64 q.map
  indexWord : q.key < q.geometry.count → s.mem.read32 (field s q.mapWord) = q.index
  liveWord : q.index.toNat < q.geometry.count →
    s.mem.read32 (field s (q.slot + QStreamOf.liveField)) = q.live
  idWord : q.index.toNat < q.geometry.count → q.live ≠ 0 →
    s.mem.read64 (field s (q.slot + QStreamOf.idField)) = q.id
  flightRead : q.result ≠ 0 → s.mem.canRead (flight s q) 8 = true
  flightWrite : q.result ≠ 0 → s.mem.canWrite (flight s q) 8 = true
  stateFrame : Disjoint (node s) q.extent (frame s) 112
  ackFrame : Disjoint (ack s) ackBytes (frame s) 112
  ackState : Disjoint (ack s) ackBytes (node s) q.extent
  wrapperFrame : Disjoint base 128 (frame s) 112
  calleeFrame : Disjoint (leaf base) 92 (frame s) 112
  stateWrapper : Disjoint (node s) q.extent base 128
  stateCallee : Disjoint (node s) q.extent (leaf base) 92
  codeSeparate : Disjoint base 128 (leaf base) 92
  returnOutside : ¬ Span base 128 (s.readReg64 .lr) ∧ ¬ Span (leaf base) 92 (s.readReg64 .lr)

def saved (s : State) (i : Fin 14) : Val :=
  if i.val = 0 then s.readReg64 .x29
  else if i.val = 1 then s.readReg64 .lr
  else if i.val < 12 then s.readReg64 (.gpr (BitVec.ofNat 5 (17 + i.val)))
  else s.mem.read64 (ack s)

def spill (s : State) (m : Memory) (i : Fin 14) : Memory :=
  m.write64 (slot s i) (saved s i)

def spent (s : State) (n : Nat) : Memory :=
  ((List.finRange 14).take n).foldl (spill s) s.mem

def referenceMemory (s : State) (q : QStreamOf.Lookup) : Memory :=
  let after := (spent s 13).write64 (slot s 13) (BitVec.ofNat 64 q.result)
  match changedWord q (s.mem.read64 (flight s q)) (count s) with
  | none => after
  | some (offset, value) => after.write64 (field s offset) value

def pair (s : State) (i j : Fin 14) (write : Bool) : List (Val × Nat × Bool) :=
  [(slot s i, 8, write), (slot s j, 8, write)]

def setupTrace (base : Val) (s : State) : List Access :=
  (List.range 15).map fun i =>
    (site base i, match i with
      | 0 => pair s 0 1 true
      | 2 => pair s 2 3 true
      | 3 => pair s 4 5 true
      | 4 => pair s 6 7 true
      | 5 => pair s 8 9 true
      | 6 => pair s 10 11 true
      | 9 => [(ack s, 8, false)]
      | 10 => [(slot s 12, 8, true)]
      | _ => [])

def lookupTrace (base : Val) (s : State) (q : QStreamOf.Lookup) : List Access :=
  (QStreamOf.ARM64.path q).map fun i =>
    (site (leaf base) i, match i with
      | 0 => [(slot s 12, 8, false)]
      | 2 => [(field s stateCountField, 8, false)]
      | 5 => [(field s mapField, 8, false)]
      | 7 => [(field s q.mapWord, 4, false)]
      | 10 => [(field s stateStartField, 8, false)]
      | 14 => [(field s (q.slot + QStreamOf.liveField), 4, false)]
      | 16 => [(field s (q.slot + QStreamOf.idField), 8, false)]
      | 20 => [(slot s 13, 8, true)]
      | _ => [])

def finishTrace (base : Val) (s : State) (q : QStreamOf.Lookup) : List Access :=
  [(site base 15, [(slot s 13, 8, false)]), (site base 16, [])] ++
  (if q.result = 0 then [] else [
    (site base 17, []), (site base 18, [(flight s q, 8, false)]),
    (site base 19, [(ack s + 8#64, 8, false)]), (site base 20, []),
    (site base 21, []), (site base 22, []), (site base 23, [(flight s q, 8, true)])]) ++
  [(site base 24, []), (site base 25, pair s 10 11 false),
   (site base 26, pair s 8 9 false), (site base 27, pair s 6 7 false),
   (site base 28, pair s 4 5 false), (site base 29, pair s 2 3 false),
   (site base 30, pair s 0 1 false), (site base 31, [])]

def fullTrace (base : Val) (s : State) (q : QStreamOf.Lookup) :=
  setupTrace base s ++ (lookupTrace base s q ++ finishTrace base s q)

abbrev PeerWrite := Val × BitVec 8

def PeerSafe (event : Access) (a : Val) : Prop :=
  ¬ Span event.1 4 a ∧ ∀ p n w, (p, n, w) ∈ event.2 → ¬ Span p n a

inductive Interleaves (base : Val) : State → List Access → List (List PeerWrite) → State → Prop where
  | done (s : State) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : State} {e : Access} {trace : List Access}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

end Libp2p.QAcked.ARM64
