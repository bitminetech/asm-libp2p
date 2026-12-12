import Models.DecayARM64
import Models.VarintLengthARM64
import Reference.Decay

namespace Libp2p.Decay.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64
abbrev x2 : Reg := .gpr 2

def counter (s : State) : Word := s.mem.read64 (s.readReg64 .x0)
def factor (s : State) : Word := s.mem.read64 (s.readReg64 .x1)
def threshold (s : State) : Word := s.mem.read64 (s.readReg64 x2)
def output (s : State) : Word := update (armProduct (counter s) (factor s)) (threshold s)
def referenceMemory (s : State) : Memory := s.mem.write64 (s.readReg64 .x0) (output s)

structure Entry (base : Addr) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  aligned : (s.readReg64 .x0).toNat % 8 = 0 ∧
    (s.readReg64 .x1).toNat % 8 = 0 ∧ (s.readReg64 x2).toNat % 8 = 0
  extent : (s.readReg64 .x0).toNat + 8 ≤ 2^64 ∧ (s.readReg64 .x1).toNat + 8 ≤ 2^64 ∧
    (s.readReg64 x2).toNat + 8 ≤ 2^64
  counterSeparate : ∀ i j : Fin 8,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 j.val ∧
      s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 x2 + BitVec.ofNat 64 j.val
  counterReadable : s.mem.canRead (s.readReg64 .x0) 8 = true
  factorReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  thresholdReadable : s.mem.canRead (s.readReg64 x2) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 .x0) 8 = true
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 44,
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 11, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

def path (s : State) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6] ++ (if below (armProduct (counter s) (factor s)) (threshold s) then [7] else [])
    ++ [8, 9, 10]

abbrev Access := BitVec 64 × Option (BitVec 64 × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldrSimd size _ mode | .strSimd size _ mode => some ((evalAddrMode s mode).1, size.bytes)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldrSimd size _ mode => s.mem.canRead (evalAddrMode s mode).1 size.bytes = true
  | .strSimd size _ mode => s.mem.canWrite (evalAddrMode s mode).1 size.bytes = true
  | _ => True

def eventAt (base counterAddr factorAddr thresholdAddr : Addr) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 | 8 => some (counterAddr, 8)
    | 1 => some (factorAddr, 8)
    | 3 => some (thresholdAddr, 8)
    | _ => none)

def callTrace (base : Addr) (s : State) : List Access :=
  (path s).map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 x2))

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

end Libp2p.Decay.ARM64
