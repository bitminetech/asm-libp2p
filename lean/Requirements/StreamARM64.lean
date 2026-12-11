import Models.StreamARM64
import Requirements.SlotARM64Equal
import Reference.Stream
import Proofs.MplexHeader

namespace Libp2p.Stream.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open Slot.ARM64 (x2 x3)
open VarintLength.ARM64 (applyStateWrites)

variable [placement : Placement]

def frame (s : State) : Val := s.sp + 18446744073709551568#64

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
  frameExtent : 48 ≤ s.sp.toNat
  alignedState : (node s).toNat % 8 = 0
  alignedInput : (input s).toNat % 8 = 0
  alignedOutput : (output s).toNat % 8 = 0
  stateExtent : (node s).toNat + extent ≤ 2^64
  inputExtent : (input s).toNat + 8 ≤ 2^64
  outputExtent : (output s).toNat + 8 ≤ 2^64
  stackRead : ∀ i : Fin 5, s.mem.canRead (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWrite : ∀ i : Fin 5, s.mem.canWrite (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stateRead : ∀ i, i + 8 ≤ extent → s.mem.canRead (node s + BitVec.ofNat 64 i) 8 = true
  inputRead : s.mem.canRead (input s) 8 = true
  outputWrite : s.mem.canWrite (output s) 8 = true
  startWord : s.mem.read64 (node s + 1312#64) = BitVec.ofNat 64 g.start
  countWord : s.mem.read64 (node s + 1320#64) = BitVec.ofNat 64 g.count
  stateFrame : Disjoint (node s) extent (frame s) 48
  inputFrame : Disjoint (input s) 8 (frame s) 48
  outputFrame : Disjoint (output s) 8 (frame s) 48
  inputState : Disjoint (input s) 8 (node s) extent
  outputState : Disjoint (output s) 8 (node s) extent
  outputInput : Disjoint (output s) 8 (input s) 8
  wrapperFrame : Disjoint base 52 (frame s) 48
  calleeFrame : Disjoint (leaf base) 76 (frame s) 48
  codeSeparate : Disjoint base 52 (leaf base) 76
  outputWrapper : Disjoint (output s) 8 base 52
  outputCallee : Disjoint (output s) 8 (leaf base) 76
  resumeOutside : ¬ Span (leaf base) 76 (site base 11)
  returnOutside : ¬ Span base 52 (s.readReg64 .lr) ∧ ¬ Span (leaf base) 76 (s.readReg64 .lr)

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
  | exec {s : State} (i : Fin 13)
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

abbrev StackWord := Fin 5

def slot (s : State) (i : StackWord) : Val :=
  frame s + BitVec.ofNat 64 (8 * i.val)

def saved (s : State) (i : StackWord) : Val :=
  match i.val with
  | 0 => s.readReg64 .x29
  | 1 => s.readReg64 .lr
  | 2 => s.mem.read64 (node s + 1312#64)
  | 3 => s.mem.read64 (node s + 1320#64)
  | _ => 368

def spill (s : State) (m : Memory) (i : StackWord) : Memory :=
  m.write64 (slot s i) (saved s i)

def spent (s : State) (n : Nat) : Memory :=
  (([0, 1, 2, 3, 4] : List StackWord).take n).foldl (spill s) s.mem

def setupTrace (base : Val) (s : State) : List Access :=
  (List.range 11).map fun i =>
    (site base i, match i with
      | 0 => [(slot s 0, 8, true), (slot s 1, 8, true)]
      | 4 => [(node s + 1312#64, 8, false)]
      | 5 => [(node s + 1320#64, 8, false)]
      | 6 => [(slot s 2, 8, true), (slot s 3, 8, true)]
      | 8 => [(slot s 4, 8, true)]
      | _ => [])

def handle (s : State) : Val := s.mem.read64 (input s)

def headerAt (s : State) (offset : Val) : Val := s.mem.read64 (node s + offset)

def result (s : State) (g : Geometry) : Val :=
  BitVec.ofNat 64 (lookup g (fun offset => headerAt s (BitVec.ofNat 64 offset)) (handle s))

def returnTrace (base : Val) (s : State) : List Access :=
  [(site base 11, [(slot s 0, 8, false), (slot s 1, 8, false)]), (site base 12, [])]

def finalMemory (s : State) (g : Geometry) : Memory :=
  (spent s 5).write64 (output s) (result s g)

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
      p = node s + BitVec.ofNat 64 offset)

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
  let event := Slot.ARM64.eventAt (leaf base) (node s) (slot s 2) (input s) (output s)
    (Slot.offsetWord (slotTable g) (handle s))
  ((leafPath s g).map event).map leafAccess

def fullTrace (base : Val) (s : State) (g : Geometry) : List Access :=
  setupTrace base s ++ (leafTrace base s g ++ returnTrace base s)

end Libp2p.Stream.ARM64
