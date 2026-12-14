import Models.BehaviourPenaltyARM64
import Reference.BehaviourPenalty
import Models.VarintLengthARM64
import Proofs.Baseline

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

def inputWord (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 x1)
def counterWord (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0)
def result (s : State) := update .arm64 (counterWord s) (inputWord s)
def referenceMemory (s : State) : Memory := s.mem.write64 (s.readReg64 .x0) (result s).1

def InBytes (address base : BitVec 64) (width : Nat) : Prop :=
  ∃ i : Fin width, address = base + BitVec.ofNat 64 i.val

def Protected (base : BitVec 64) (s : State) (address : BitVec 64) : Prop :=
  InBytes address base 28 ∨ InBytes address (s.readReg64 .x0) 8 ∨
    InBytes address (s.readReg64 x1) 8 ∨ InBytes address (s.readReg64 .lr) 4

structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 28 ≤ 2 ^ 64
  inputReadable : s.mem.canRead (s.readReg64 x1) 8 = true
  counterReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 .x0) 8 = true
  inputAligned : (s.readReg64 x1).toNat % 8 = 0
  outputAligned : (s.readReg64 .x0).toNat % 8 = 0
  inputExtent : (s.readReg64 x1).toNat + 8 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2 ^ 64
  inputSeparate : ∀ i : Fin 8, ∀ k : Fin 8,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 28,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnSeparate : ∀ i : Fin 8, ∀ j : Fin 4,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .lr + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 7, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (instr : Instr) : Access :=
  (s.pc, match instr with
    | .ldr _ width _ _ mode | .str width _ mode =>
        some ((evalAddrMode s mode).1, width.bytes)
    | .ldrSimd size _ mode | .strSimd size _ mode =>
        some ((evalAddrMode s mode).1, size.bytes)
    | _ => none)

def accessGranted (s : State) (instr : Instr) : Prop :=
  match instr with
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | .ldrSimd size _ mode => s.mem.canRead (evalAddrMode s mode).1 size.bytes = true
  | .strSimd size _ mode => s.mem.canWrite (evalAddrMode s mode).1 size.bytes = true
  | _ => True

def traceAt (base input output : BitVec 64) (i : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * i), if i = 0 then some (input, 8)
    else if i = 2 ∨ i = 4 then some (output, 8) else none)

def callTrace (base : BitVec 64) (s : State) : List Access :=
  (List.range 7).map (traceAt base (s.readReg64 x1) (s.readReg64 .x0))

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

end Libp2p.BehaviourPenalty.ARM64
