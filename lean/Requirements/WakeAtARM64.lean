import Models.WakeAtARM64
import Models.VarintLengthARM64

namespace Libp2p.WakeAt.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

def current (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0)
def proposed (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x1)

def referenceMemory (s : State) : Memory :=
  if proposed s < current s then s.mem.write64 (s.readReg64 .x0) (deadline (current s) (proposed s))
  else s.mem

structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  currentReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  currentWritable : s.mem.canWrite (s.readReg64 .x0) 8 = true
  proposedReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  currentAligned : (s.readReg64 .x0).toNat % 8 = 0
  proposedAligned : (s.readReg64 .x1).toNat % 8 = 0
  disjoint : ∀ address, InWord address (s.readReg64 .x0) → ¬ InWord address (s.readReg64 .x1)
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 28,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 7, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

def path (s : State) : List Nat :=
  if proposed s < current s then [0, 1, 2, 3, 4, 5, 6] else [0, 1, 2, 3, 5, 6]

abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ width _ _ mode | .str width _ mode => some ((evalAddrMode s mode).1, width.bytes)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def eventAt (base chosen deadlineAddr : BitVec 64) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (chosen, 8)
    | 1 | 4 => some (deadlineAddr, 8)
    | _ => none)

def callTrace (base : BitVec 64) (s : State) : List Access :=
  (path s).map (eventAt base (s.readReg64 .x1) (s.readReg64 .x0))

inductive ObservedStep (p : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : p.fetchMem s.mem s.pc = some i) (leaf : i ∈ instructions)
      (grant : accessGranted s i) : ObservedStep p s (p.evalInst i s) (observe s i)

inductive Retires (p : Program) : List Access → State → State → Prop
  | done (s : State) : Retires p [] s s
  | next {event trace initial after final} : ObservedStep p initial after event →
      Retires p trace after final → Retires p (event :: trace) initial final

inductive Interleaves (p : Program) : List Access → State → State → Prop
  | done (s : State) : Interleaves p [] s s
  | cpu {event trace initial after final} : ObservedStep p initial after event →
      Interleaves p trace after final → Interleaves p (event :: trace) initial final
  | peer {trace initial final} (address : BitVec 64) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.WakeAt.ARM64
