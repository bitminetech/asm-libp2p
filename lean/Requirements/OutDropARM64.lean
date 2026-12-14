import Models.OutDropARM64
import Requirements.CopyARM64Equal
import Proofs.MplexHeader

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (applyStateWrites)

abbrev input (s : State) : Addr := s.readReg64 .x0
abbrev state (s : State) : Addr := s.readReg64 x1
def length (s : State) : Nat := (s.mem.read64 (state s)).toNat
def count (s : State) : Nat := (s.mem.read64 (input s)).toNat
def bytes (s : State) : Bytes := fun i =>
  UInt8.ofBitVec (s.mem.read8 (state s + 8#64 + BitVec.ofNat 64 i))
def frame (s : State) : Addr := s.sp - 96
def slot (s : State) (i : Nat) : Addr := frame s + BitVec.ofNat 64 (8*i)
def update (s : State) : Addr := BitVec.ofNat 64 (length s - count s)

def savedWord (s : State) (i : Fin 11) : Addr :=
  match i.val with
  | 0 => s.readReg64 .x29
  | 1 => s.readReg64 .lr
  | 2 => 1
  | 4 => 768
  | 5 => s.mem.read64 (input s)
  | 7 | 10 => update s
  | 9 => state s
  | _ => 0

def savedFrame (s : State) (words : List (Fin 11)) : Memory :=
  words.foldl (fun m i => m.write64 (slot s i.val) (savedWord s i)) s.mem

def savedJob : List (Fin 11) := [0, 1, 9, 10, 2, 3, 4, 5, 6, 7]

def calleeState (base : Addr) (s : State) : State :=
  let t := (s.writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
  let t := ((t.writeReg64 .x0 (slot s 2)).writeReg64 x1 (slot s 8)).writeReg64 x2 (state s + 8)
  let t := (((t.writeReg64 x9 (s.mem.read64 (input s))).writeReg64 x10 (update s)).writeReg64 x11 768)
  let t := t.writeReg64 .lr (resume base)
  let comparison := (program base).evalInst instructions[6]!
    ((s.writeReg64 x9 (s.mem.read64 (input s))).writeReg64 x10 (s.mem.read64 (state s)))
  { t with pc := callee base, mem := savedFrame s savedJob, pstate := comparison.pstate }

structure Entry (base : Addr) (s : State) : Prop where
  image : HasImage base s.mem
  copyImage : Copy.ARM64.ImageLoaded (callee base) s.mem
  pc : s.pc = base
  running : s.status = .Running
  stackAlign : s.sp.toNat % 16 = 0
  stackFits : 96 ≤ s.sp.toNat
  countAlign : (input s).toNat % 8 = 0
  stateAlign : (state s).toNat % 8 = 0
  countFits : (input s).toNat + 8 ≤ 2^64
  stateFits : (state s).toNat + 8 + capacity < 2^64
  descriptorFits : (slot s 2).toNat + 48 < 2^64
  countRead : s.mem.canRead (input s) 8 = true
  lengthRead : s.mem.canRead (state s) 8 = true
  lengthWrite : s.mem.canWrite (state s) 8 = true
  payloadRights : ∀ i : Fin capacity,
    s.mem.canRead (state s + 8#64 + BitVec.ofNat 64 i.val) 1 = true ∧
    s.mem.canWrite (state s + 8#64 + BitVec.ofNat 64 i.val) 1 = true
  stackRead : ∀ i : Fin 12, s.mem.canRead (slot s i.val) 8 = true
  stackWrite : ∀ i : Fin 12, s.mem.canWrite (slot s i.val) 8 = true
  inputState : Disjoint (input s) 8 (state s) (8+capacity)
  stateFrame : Disjoint (state s) (8+capacity) (frame s) 96
  inputFrame : Disjoint (input s) 8 (frame s) 96
  wrapperFrame : Disjoint base 104 (frame s) 96
  copyFrame : Disjoint (callee base) 184 (frame s) 96
  stateWrapper : Disjoint (state s) (8+capacity) base 104
  stateCopy : Disjoint (state s) (8+capacity) (callee base) 184
  codeSeparate : Disjoint base 104 (callee base) 184
  callerReturn : ¬ Span base 104 (s.readReg64 .lr) ∧ ¬ Span (callee base) 184 (s.readReg64 .lr)

abbrev Event := Copy.ARM64.Event

def observe (s : State) (inst : Instr) : Event :=
  (s.pc, match inst with
    | .stp .W64 _ _ mode =>
      let a := (evalAddrMode s mode).1
      [⟨a, 8, true⟩, ⟨a + 8, 8, true⟩]
    | .ldp .W64 _ _ _ mode =>
      let a := (evalAddrMode s mode).1
      [⟨a, 8, false⟩, ⟨a + 8, 8, false⟩]
    | .str width _ mode => [⟨(evalAddrMode s mode).1, width.bytes, true⟩]
    | .ldr _ width _ _ mode => [⟨(evalAddrMode s mode).1, width.bytes, false⟩]
    | _ => [])

def stackGrant (s : State) (inst : Instr) : Prop :=
  match inst with
  | .stp .W64 _ _ mode | .ldp .W64 _ _ _ mode
  | .str _ _ mode | .ldr _ _ _ _ mode =>
    mode.baseReg = .sp → s.spAligned = true
  | _ => True

def granted (s : State) (inst : Instr) : Prop :=
  (∀ access ∈ (observe s inst).2,
    (if access.write then s.mem.canWrite access.address access.count
      else s.mem.canRead access.address access.count) = true) ∧ stackGrant s inst

inductive Step (base : Addr) : State → State → Event → Prop
  | wrapper {s : State} (i : Fin 26) (pc : s.pc = site base i.val)
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grants : granted s instructions[i.val]!) :
      Step base s ((program base).evalInst instructions[i.val]! s) (observe s instructions[i.val]!)
  | copy {s t : State} {i : Copy.ARM64.Site} :
      Copy.ARM64.StepAt (Copy.ARM64.program (callee base)) (callee base) i s t →
      Step base s t (s.pc, Copy.ARM64.accessAt s i)

inductive Retires (base : Addr) : List Event → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t e → Retires base es t u → Retires base (e :: es) s u

abbrev Peer := Addr × BitVec 8

inductive Interleaves (base : Addr) : List Event → List (List Peer) → State → State → Prop
  | done (s : State) (tail : List Peer) : Interleaves base [] [tail] s (applyStateWrites s tail)
  | next : Step base (applyStateWrites s here) t e →
      Interleaves base rest slots t final → Interleaves base (e :: rest) (here :: slots) s final

def wrapperEvent (base : Addr) (s : State) (i : Nat) : Event :=
  (site base i, match i with
    | 0 => [⟨slot s 0, 8, true⟩, ⟨slot s 1, 8, true⟩]
    | 2 => [⟨input s, 8, false⟩]
    | 3 => [⟨state s, 8, false⟩]
    | 9 => [⟨slot s 9, 8, true⟩, ⟨slot s 10, 8, true⟩]
    | 11 => [⟨slot s 2, 8, true⟩, ⟨slot s 3, 8, true⟩]
    | 13 => [⟨slot s 4, 8, true⟩, ⟨slot s 5, 8, true⟩]
    | 14 => [⟨slot s 6, 8, true⟩, ⟨slot s 7, 8, true⟩]
    | 20 => [⟨slot s 9, 8, false⟩, ⟨slot s 10, 8, false⟩]
    | 21 => [⟨state s, 8, true⟩]
    | 24 => [⟨slot s 0, 8, false⟩, ⟨slot s 1, 8, false⟩]
    | _ => [])

def trace (base : Addr) (s : State) : List Event :=
  let edge := wrapperEvent base s
  if length s > capacity then [0, 1, 2, 3, 4, 5, 23, 24, 25].map edge
  else if count s > length s then [0, 1, 2, 3, 4, 5, 6, 7, 23, 24, 25].map edge
  else (List.range 19).map edge ++ Copy.ARM64.callTrace (callee base) (calleeState base s) ++
    [19, 20, 21, 22, 24, 25].map edge

end Libp2p.OutDrop.ARM64
