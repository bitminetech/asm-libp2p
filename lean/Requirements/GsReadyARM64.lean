import Models.GsReadyARM64
import Models.VarintLengthARM64

namespace Libp2p.GsReady.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

def peerState (s : State) : BitVec 32 := s.mem.read32 (s.readReg64 .x0 + 4)
def peerFlags (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0 + 72)
def peerStream (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0 + 80)
def result (s : State) : BitVec 64 := reference (peerState s) (peerFlags s) (peerStream s)
def accessClass (s : State) : Nat := readClass (peerState s) (peerFlags s)

def referenceMemory (s : State) : Memory := s.mem.write64 (s.readReg64 .x1) (result s)

def Protected (base : BitVec 64) (s : State) (address : BitVec 64) : Prop :=
  InBytes address base 56 ∨ InBytes address (s.readReg64 .x0) 88 ∨
    InBytes address (s.readReg64 .x1) 8 ∨ InBytes address (s.readReg64 .lr) 4

structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 56 ≤ 2 ^ 64
  stateReadable : s.mem.canRead (s.readReg64 .x0 + 4) 4 = true
  flagsReadable : s.mem.canRead (s.readReg64 .x0 + 72) 8 = true
  streamReadable : s.mem.canRead (s.readReg64 .x0 + 80) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  peerAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  peerExtent : (s.readReg64 .x0).toNat + 88 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  peerSeparate : ∀ i : Fin 88, ∀ k : Fin 8,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 56,
    s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnSeparate : ∀ i : Fin 8, ∀ j : Fin 4,
    s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ s.readReg64 .lr + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 14, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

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

def eventAt (base input output : BitVec 64) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (input + 4, 4)
    | 3 => some (input + 72, 8)
    | 6 => some (input + 80, 8)
    | 11 => some (output, 8)
    | _ => none)

def pathOf (accessClass : Nat) : List Nat :=
  match accessClass with
  | 0 => [0, 1, 2, 10, 11, 12, 13]
  | 1 => [0, 1, 2, 3, 4, 5, 10, 11, 12, 13]
  | _ => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13]

def path (s : State) : List Nat := pathOf (accessClass s)

def callTrace (base : BitVec 64) (s : State) : List Access :=
  (path s).map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1))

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

end Libp2p.GsReady.ARM64
