import Models.PeerARM64
import Requirements.SlotARM64Equal
import Reference.Peer
import Proofs.MplexHeader

namespace Libp2p.Peer.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open Slot.ARM64 (x2 x3)
open VarintLength.ARM64 (applyStateWrites)

variable [placement : Placement]

def frame (s : State) : Val := s.sp + 18446744073709551536#64

abbrev node (s : State) : Val := s.readReg64 .x0
abbrev input (s : State) : Val := s.readReg64 .x1
abbrev output (s : State) : Val := s.readReg64 x2

structure Entry (base : Val) (s : State) (extent : Nat) (g : Geometry) : Prop where
  valid : Valid extent g
  wrapper : HasImage base s.mem
  callee : Slot.ARM64.HasImage (leaf base) s.mem
  running : s.status = .Running
  entryPC : s.pc = base
  alignedStack : s.sp.toNat % 16 = 0
  frameExtent : 80 ≤ s.sp.toNat
  alignedState : (node s).toNat % 8 = 0
  alignedInput : (input s).toNat % 8 = 0
  alignedOutput : (output s).toNat % 8 = 0
  stateExtent : (node s).toNat + extent ≤ 2^64
  inputExtent : (input s).toNat + 8 ≤ 2^64
  outputExtent : (output s).toNat + 8 ≤ 2^64
  stackRead : ∀ i : Fin 8, s.mem.canRead (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWrite : ∀ i : Fin 8, s.mem.canWrite (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stateRead : ∀ i, i + 8 ≤ extent → s.mem.canRead (node s + BitVec.ofNat 64 i) 8 = true
  stateRead32 : ∀ i, i + 4 ≤ extent → s.mem.canRead (node s + BitVec.ofNat 64 i) 4 = true
  inputRead : s.mem.canRead (input s) 8 = true
  outputWrite : s.mem.canWrite (output s) 8 = true
  startWord : s.mem.read64 (node s + 1328#64) = BitVec.ofNat 64 g.start
  countWord : s.mem.read64 (node s + 1336#64) = BitVec.ofNat 64 g.count
  stateFrame : Disjoint (node s) extent (frame s) 80
  inputFrame : Disjoint (input s) 8 (frame s) 80
  outputFrame : Disjoint (output s) 8 (frame s) 80
  inputState : Disjoint (input s) 8 (node s) extent
  outputState : Disjoint (output s) 8 (node s) extent
  outputInput : Disjoint (output s) 8 (input s) 8
  wrapperFrame : Disjoint base 96 (frame s) 80
  calleeFrame : Disjoint (leaf base) 76 (frame s) 80
  codeSeparate : Disjoint base 96 (leaf base) 76
  outputWrapper : Disjoint (output s) 8 base 96
  outputCallee : Disjoint (output s) 8 (leaf base) 76
  resumeOutside : ¬ Span (leaf base) 76 (site base 12)
  returnOutside : ¬ Span base 96 (s.readReg64 .lr) ∧ ¬ Span (leaf base) 76 (s.readReg64 .lr)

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

inductive WrapperStep (base : Val) : State → State → Access → Prop
  | exec {s : State} (i : Fin 24)
      (running : s.status = .Running)
      (pc : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      WrapperStep base s ((program base).evalInst instructions[i.val]! s)
        (observed s instructions[i.val]!)

def leafAccess (event : Slot.ARM64.Access) : Access :=
  (event.1, event.2.toList)

inductive Step (base : Val) : State → State → Access → Prop
  | caller : WrapperStep base s t event → Step base s t event
  | callee : Span (leaf base) 76 event.1 →
      Slot.ARM64.ObservedStep (leaf base) s t event → Step base s t (leafAccess event)

inductive Retires (base : Val) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

abbrev StackWord := Fin 8

def slot (s : State) (i : StackWord) : Val :=
  frame s + BitVec.ofNat 64 (8 * i.val)

def saved (s : State) (i : StackWord) : Val :=
  match i.val with
  | 0 => s.readReg64 .x29
  | 1 => s.readReg64 .lr
  | 2 => s.mem.read64 (node s + 1328#64)
  | 3 => s.mem.read64 (node s + 1336#64)
  | 4 => 184
  | 5 => node s
  | 6 => output s
  | _ => 0

def spill (s : State) (m : Memory) (i : StackWord) : Memory :=
  m.write64 (slot s i) (saved s i)

def spent (s : State) (n : Nat) : Memory :=
  (([0, 1, 5, 6, 2, 3, 4] : List StackWord).take n).foldl (spill s) s.mem

def setupTrace (base : Val) (s : State) : List Access :=
  (List.range 12).map fun i =>
    (site base i, match i with
      | 0 => [(slot s 0, 8, true), (slot s 1, 8, true)]
      | 2 => [(slot s 5, 8, true), (slot s 6, 8, true)]
      | 4 => [(node s + 1328#64, 8, false)]
      | 5 => [(node s + 1336#64, 8, false)]
      | 6 => [(slot s 2, 8, true), (slot s 3, 8, true)]
      | 8 => [(slot s 4, 8, true)]
      | _ => [])

def handle (s : State) : Val := s.mem.read64 (input s)

def headerAt (s : State) (offset : Val) : Val := s.mem.read64 (node s + offset)

def result (s : State) (g : Geometry) : Val :=
  BitVec.ofNat 64 (lookup g (fun offset => headerAt s (BitVec.ofNat 64 offset)) (handle s))

def rawResult (s : State) (g : Geometry) : Val :=
  BitVec.ofNat 64 (Slot.lookup (slotTable g)
    (fun offset => headerAt s (BitVec.ofNat 64 offset)) (handle s))

def resultAddr (s : State) (g : Geometry) : Val := node s + rawResult s g + 4

def returnTrace (base : Val) (s : State) (g : Geometry) : List Access :=
  [(site base 12, [(slot s 7, 8, false)]), (site base 13, [])] ++
  (if rawResult s g = 0 then [] else
    [(site base 14, [(slot s 5, 8, false)]),
     (site base 15, []), (site base 16, [(resultAddr s g, 4, false)]),
     (site base 17, []), (site base 18, [])]) ++
  [(site base 19, [(slot s 6, 8, false)]),
   (site base 20, [(output s, 8, true)]), (site base 21, []),
   (site base 22, [(slot s 0, 8, false), (slot s 1, 8, false)]), (site base 23, [])]

def leafMemory (s : State) (g : Geometry) : Memory :=
  (spent s 7).write64 (slot s 7) (rawResult s g)

def finalMemory (s : State) (g : Geometry) : Memory :=
  (leafMemory s g).write64 (output s) (result s g)

abbrev PeerWrite := Val × BitVec 8

def PeerSafe (event : Access) (a : Val) : Prop :=
  ¬ Span event.1 4 a ∧ ∀ p n w, (p, n, w) ∈ event.2 → ¬ Span p n a

inductive Interleaves (base : BitVec 64) : State → List Access → List (List PeerWrite) → State → Prop where
  | done (s : State) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : State} {e : Access} {trace : List Access}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final

def AuthorizedAccess (s : State) (extent : Nat) (p : Val) (n : Nat) (w : Bool) : Prop :=
  n = 8 ∧ (∃ i : StackWord, p = slot s i) ∨
  n = 8 ∧ (if w then p = output s else
    p = input s ∨ ∃ offset, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
      p = node s + BitVec.ofNat 64 offset) ∨
  n = 4 ∧ ¬ w ∧ ∃ offset, offset + 4 ≤ extent ∧ offset % 8 = 4 ∧
    p = node s + BitVec.ofNat 64 offset

def leafPath (s : State) (g : Geometry) : List Nat :=
  let h := handle s
  let table := slotTable g
  let record := headerAt s (Slot.offsetWord table h)
  Slot.ARM64.beforeRange ++
    (if Slot.low32 h < Slot.countWord table then
      Slot.ARM64.inRange ++
        (if Slot.low32 record = Slot.high32 h then
          Slot.ARM64.generationMatches ++ (if Slot.high32 record = 0 then [] else [15])
        else [])
    else []) ++ Slot.ARM64.epilogue

def leafTrace (base : Val) (s : State) (g : Geometry) : List Access :=
  let event := Slot.ARM64.eventAt (leaf base) (node s) (slot s 2) (input s) (slot s 7)
    (Slot.offsetWord (slotTable g) (handle s))
  ((leafPath s g).map event).map leafAccess

def fullTrace (base : Val) (s : State) (g : Geometry) : List Access :=
  setupTrace base s ++ (leafTrace base s g ++ returnTrace base s g)

end Libp2p.Peer.ARM64
