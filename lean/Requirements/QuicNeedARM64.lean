import Models.QuicNeedARM64
import Requirements.QuicNeed
import Models.VarintLengthARM64
import Proofs.Baseline

namespace Libp2p.QuicNeed.ARM64

open Arm64

abbrev Addr := BitVec 64
open Libp2p.VarintLength.ARM64 (patchState)

def kind (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0 + 8)
def size (s : State) : BitVec 64 := s.mem.read64 (s.readReg64 .x0)
def count (s : State) : BitVec 64 :=
  if kind s = 1 then s.mem.read64 (s.readReg64 .x0 + 56)
  else if kind s = 7 then s.mem.read64 (s.readReg64 .x0 + 24) else 0
def result (s : State) : BitVec 64 :=
  BitVec.ofNat 64 (bytesNeeded (kind s).toNat (size s).toNat (count s).toNat)
def referenceMemory (s : State) : Memory := s.mem.write64 (s.readReg64 .x1) (result s)

def InBytes (address base : BitVec 64) (width : Nat) : Prop :=
  ∃ i : Fin width, address = base + BitVec.ofNat 64 i.val

def Authorized (s : State) (address : BitVec 64) : Prop :=
  InBytes address (s.readReg64 .x0) (size s).toNat ∨ InBytes address (s.readReg64 .x1) 8

def Protected (base : BitVec 64) (s : State) (address : BitVec 64) : Prop :=
  InBytes address base 108 ∨ Authorized s address ∨ InBytes address (s.readReg64 .lr) 4

structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 108 ≤ 2 ^ 64
  valid : ∃ available, Valid available (kind s).toNat (size s).toNat (count s).toNat ∧
    (s.readReg64 .x0).toNat + available ≤ 2 ^ 64
  inputReadable : s.mem.canRead (s.readReg64 .x0) (size s).toNat = true
  outputWritable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  outputExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  inputSeparate : ∀ i : Fin (size s).toNat, ∀ k : Fin 8,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 108,
    s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnSeparate : ∀ i : Fin 8, ∀ j : Fin 4,
    s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ s.readReg64 .lr + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 27, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (instr : Instr) : Access :=
  (s.pc, match instr with
    | .ldr _ width _ _ mode | .str width _ mode =>
        some ((evalAddrMode s mode).1, width.bytes)
    | _ => none)

def accessGranted (s : State) (instr : Instr) : Prop :=
  match instr with
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

def path (tag : BitVec 64) : List Nat :=
  [0, 1, 2] ++
    (if tag = 1 then [3, 4] else
      [5, 6] ++ (if tag = 7 then [7, 8, 9, 10] else
        [11, 12] ++ (if tag = 2 then [13, 14] else
          [15, 16] ++ (if tag = 3 then [23] else
            [17, 18] ++ (if tag = 4 then [23] else
              [19, 20] ++ (if tag = 5 then [23] else [21, 22])))))) ++
    [24, 25, 26]

def traceAt (base input output : BitVec 64) (i : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * i), match i with
    | 0 => some (input + 8, 8)
    | 3 => some (input, 8)
    | 7 => some (input + 24, 8)
    | 24 => some (output, 8)
    | _ => none)

def callTrace (base : BitVec 64) (s : State) : List Access :=
  (path (kind s)).map (traceAt base (s.readReg64 .x0) (s.readReg64 .x1))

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

end Libp2p.QuicNeed.ARM64
