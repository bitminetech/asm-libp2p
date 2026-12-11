import Models.ConnHandleARM64
import Requirements.HandleARM64Equal
import Reference.ConnHandle
import Proofs.MplexHeader

namespace Libp2p.ConnHandle.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open Handle.ARM64 (x2)

variable [placement : Placement]

def frame (s : State) : Val := s.sp + 18446744073709551568#64

abbrev node (s : State) : Val := s.readReg64 .x0
abbrev input (s : State) : Val := s.readReg64 .x1
abbrev output (s : State) : Val := s.readReg64 x2

structure Entry (base : Val) (s : State) (extent : Nat) (pick : Selection extent) : Prop where
  wrapper : HasImage base s.mem
  callee : Handle.ARM64.HasImage (leaf base) s.mem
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
  offsetWord : s.mem.read64 (input s) = inputOffset pick
  tableWord : s.mem.read64 (node s + 1296#64) = BitVec.ofNat 64 pick.table.start
  stateFrame : Disjoint (node s) extent (frame s) 48
  inputFrame : Disjoint (input s) 8 (frame s) 48
  outputFrame : Disjoint (output s) 8 (frame s) 48
  inputState : Disjoint (input s) 8 (node s) extent
  outputState : Disjoint (output s) 8 (node s) extent
  outputInput : Disjoint (output s) 8 (input s) 8
  wrapperFrame : Disjoint base 56 (frame s) 48
  calleeFrame : Disjoint (leaf base) 44 (frame s) 48
  codeSeparate : Disjoint base 56 (leaf base) 44
  outputWrapper : Disjoint (output s) 8 base 56
  outputCallee : Disjoint (output s) 8 (leaf base) 44
  resumeOutside : ¬ Span (leaf base) 44 (site base 12)
  returnOutside : ¬ Span base 56 (s.readReg64 .lr) ∧ ¬ Span (leaf base) 44 (s.readReg64 .lr)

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
  | exec {s : State} (i : Fin 14)
      (running : s.status = .Running)
      (pc : s.pc = site base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : granted s instructions[i.val]!) :
      WrapperStep base s ((program base).evalInst instructions[i.val]! s)
        (observed s instructions[i.val]!)

def leafAccess (event : Handle.ARM64.Access) : Access :=
  (event.1, event.2.toList)

inductive Step (base : Val) : State → State → Access → Prop
  | caller : WrapperStep base s t event → Step base s t event
  | callee : Span (leaf base) 44 event.1 →
      Handle.ARM64.ObservedStep (leaf base) s t event → Step base s t (leafAccess event)

inductive Retires (base : Val) : List Access → State → State → Prop
  | done (s : State) : Retires base [] s s
  | next : Step base s t event → Retires base trace t u → Retires base (event :: trace) s u

end Libp2p.ConnHandle.ARM64
