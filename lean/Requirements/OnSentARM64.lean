import Models.OnSentARM64
import Requirements.ConnARM64
import Reference.OnSent

namespace Libp2p.OnSent.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open Slot.ARM64 (x2)
open VarintLength.ARM64 (applyStateWrites)

abbrev node (s : State) : Word := s.readReg64 .x0
abbrev input (s : State) : Word := s.readReg64 .x1

def frame (s : State) : Word := s.sp - 48

def stackWord (s : State) (i : Nat) : Word :=
  frame s + BitVec.ofNat 64 (8 * i)

def stateWord (s : State) (offset : Nat) : Word :=
  node s + BitVec.ofNat 64 offset

def wordsAt (s : State) (offset : Nat) : Word :=
  s.mem.read64 (stateWord s offset)

def request (s : State) (g : Conn.Geometry) : Input :=
  ⟨g, ⟨s.mem.read64 (input s + 16), s.mem.read64 (input s + 24)⟩⟩

structure Entry (base : Word) (s : State) (extent : Nat) (g : Conn.Geometry) : Prop where
  valid : Conn.Valid extent g
  wrapper : HasImage base s.mem
  lookupCode : Conn.ARM64.HasImage (conn base) s.mem
  slotCode : Slot.ARM64.HasImage (Conn.ARM64.leaf (conn base)) s.mem
  running : s.status = .Running
  entryPC : s.pc = base
  alignedStack : s.sp.toNat % 16 = 0
  frameExtent : 96 ≤ s.sp.toNat
  alignedState : (node s).toNat % 8 = 0
  alignedInput : (input s).toNat % 8 = 0
  stateExtent : (node s).toNat + extent ≤ 2^64
  inputExtent : (input s).toNat + eventBytes ≤ 2^64
  stackRead : ∀ i : Fin 11, s.mem.canRead (s.sp - 96 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stackWrite : ∀ i : Fin 11, s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  stateRead : ∀ i, i + 8 ≤ extent → s.mem.canRead (stateWord s i) 8 = true
  inputRead : s.mem.canRead (input s + 16) 8 = true ∧ s.mem.canRead (input s + 24) 8 = true
  updateWrite : ∀ c, reference (request s g) (wordsAt s) = some c →
    s.mem.canWrite (stateWord s c.address) 8 = true
  startWord : wordsAt s 1296 = BitVec.ofNat 64 g.start
  countWord : wordsAt s 1304 = BitVec.ofNat 64 g.count
  stateFrame : Disjoint (node s) extent (s.sp - 96) 96
  inputFrame : Disjoint (input s) eventBytes (s.sp - 96) 96
  inputState : Disjoint (input s) eventBytes (node s) extent
  wrapperFrame : Disjoint base 84 (s.sp - 96) 96
  lookupFrame : Disjoint (conn base) 52 (s.sp - 96) 96
  slotFrame : Disjoint (Conn.ARM64.leaf (conn base)) 76 (s.sp - 96) 96
  stateWrapper : Disjoint (node s) extent base 84
  stateLookup : Disjoint (node s) extent (conn base) 52
  stateSlot : Disjoint (node s) extent (Conn.ARM64.leaf (conn base)) 76
  codeSeparate : Disjoint (conn base) 52 (Conn.ARM64.leaf (conn base)) 76
  wrapperLookup : Disjoint base 84 (conn base) 52
  wrapperSlot : Disjoint base 84 (Conn.ARM64.leaf (conn base)) 76
  returnOutside : ¬ Span base 84 (s.readReg64 .lr) ∧
    ¬ Span (conn base) 52 (s.readReg64 .lr) ∧
    ¬ Span (Conn.ARM64.leaf (conn base)) 76 (s.readReg64 .lr)

abbrev Access := Word × List (Word × Nat × Bool)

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

inductive Step (base : Word) : State → State → Access → Prop
  | caller {s : State} (i : Fin 21)
      (running : s.status = .Running)
      (pc : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!)
  | callee : Conn.ARM64.Step (conn base) s t event → Step base s t event

inductive Retires (base : Word) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base tail t u → Retires base (event :: tail) s u

abbrev PeerWrite := Word × BitVec 8

inductive Interleaves (base : Word) : State → List Access → List (List PeerWrite) → State → Prop where
  | done (s : State) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s after final : State} {e : Access} {trace : List Access}
      {batch : List PeerWrite} {slots : List (List PeerWrite)} :
      Step base (applyStateWrites s batch) after e → Interleaves base after trace slots final →
      Interleaves base s (e :: trace) (batch :: slots) final


def spills (s : State) : Memory :=
  let m := s.mem.write64 (stackWord s 0) (s.readReg64 .x29)
  let m := m.write64 (stackWord s 1) (s.readReg64 .lr)
  let m := m.write64 (stackWord s 2) (node s)
  m.write64 (stackWord s 3) (input s)

def calleeEntryState (base : Word) (s : State) : State :=
  let ready := (s.writeReg64 .x29 (frame s)).writeReg64 .sp (frame s)
  let ready := (ready.writeReg64 .x1 (input s + 16)).writeReg64 x2 (stackWord s 4)
  let ready := ready.writeReg64 .lr (site base 6)
  { ready with pc := conn base, mem := spills s }

def setupTrace (base : Word) (s : State) : List Access :=
  (List.range 6).map fun i =>
    (site base i, match i with
      | 0 => [(stackWord s 0, 8, true), (stackWord s 1, 8, true)]
      | 2 => [(stackWord s 2, 8, true), (stackWord s 3, 8, true)]
      | _ => [])

def returnTrace (base : Word) (s : State) (g : Conn.Geometry) : List Access :=
  [(site base 6, [(stackWord s 4, 8, false)]), (site base 7, [])] ++
    (match reference (request s g) (wordsAt s) with
      | none => [(site base 18, [])]
      | some update =>
        [(site base 8, [(stackWord s 2, 8, false), (stackWord s 3, 8, false)]),
         (site base 9, []), (site base 10, [(stateWord s update.address, 8, false)]),
         (site base 11, [(input s + 24, 8, false)]),
         (site base 12, []), (site base 13, []), (site base 14, []),
         (site base 15, [(stateWord s update.address, 8, true)]),
         (site base 16, []), (site base 17, [])]) ++
    [(site base 19, [(stackWord s 0, 8, false), (stackWord s 1, 8, false)]), (site base 20, [])]

def fullTrace (base : Word) (s : State) (g : Conn.Geometry) : List Access :=
  setupTrace base s ++ Conn.ARM64.fullTrace (conn base) (calleeEntryState base s) g ++ returnTrace base s g

def finalMemory (base : Word) (s : State) (g : Conn.Geometry) : Memory :=
  let m := Conn.ARM64.finalMemory (calleeEntryState base s) g
  match reference (request s g) (wordsAt s) with
  | none => m
  | some update => m.write64 (stateWord s update.address) update.value

end Libp2p.OnSent.ARM64
