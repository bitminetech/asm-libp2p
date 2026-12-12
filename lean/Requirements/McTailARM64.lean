import Models.McTailARM64
import Models.VarintLengthARM64

namespace Libp2p.McTail.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def field (s : State) (offset : Nat) : Addr := s.readReg64 .x0 + BitVec.ofNat 64 offset
def stateSize (s : State) : Nat := (s.mem.read64 (s.readReg64 .x0)).toNat
def entriesWord (s : State) : Addr := s.mem.read64 (field s entriesField)
def countWord (s : State) : Addr := s.mem.read64 (field s capacityField)
def headWord (s : State) : Addr := s.mem.read64 (field s headField)
def usedWord (s : State) : Addr := s.mem.read64 (field s usedField)
def indexWord (s : State) : Addr := s.mem.read64 (field s McArgs.indexField)
def strideWord (s : State) : Addr := s.mem.read64 (field s strideField)
def expected (s : State) : Nat × Nat :=
  result (entriesWord s).toNat (countWord s).toNat (strideWord s).toNat
    (headWord s).toNat (usedWord s).toNat
def resultOffset (s : State) : Addr := BitVec.ofNat 64 (expected s).1
def resultIndex (s : State) : Addr := BitVec.ofNat 64 (expected s).2
def output (s : State) : Addr := s.readReg64 .x1

def Fits (s : State) : Prop :=
  let pair := expected s
  if (usedWord s).toNat = 0 then pair = (0, 0) else
    0 < pair.1 ∧ pair.1 % 8 = 0 ∧ pair.1 + (strideWord s).toNat ≤ (indexWord s).toNat ∧
      pair.1 + (strideWord s).toNat ≤ stateSize s ∧ pair.2 < (countWord s).toNat

def InOutput (a base : Addr) : Prop := ∃ i : Fin 16, a = base + BitVec.ofNat 64 i.val
def InState (s : State) (a : Addr) : Prop :=
  ∃ i < stateSize s, a = s.readReg64 .x0 + BitVec.ofNat 64 i

def referenceMemory (s : State) : Memory :=
  (s.mem.write64 (output s) (resultOffset s)).write64 (output s + 8) (resultIndex s)

structure Entry (base : Addr) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  layout : Layout (stateSize s) (entriesWord s).toNat (countWord s).toNat (indexWord s).toNat (strideWord s).toNat
    (headWord s).toNat (usedWord s).toNat
  stateSpan : (s.readReg64 .x0).toNat + stateSize s ≤ 2^64
  stateReadable : ∀ i < stateSize s, s.mem.canRead (field s i) 1 = true
  outputSpan : (s.readReg64 .x1).toNat + 16 ≤ 2^64
  usedReadable : s.mem.canRead (field s usedField) 8 = true
  headReadable : s.mem.canRead (field s headField) 8 = true
  countReadable : s.mem.canRead (field s capacityField) 8 = true
  entriesReadable : s.mem.canRead (field s entriesField) 8 = true
  strideReadable : s.mem.canRead (field s strideField) 8 = true
  indexWritable : s.mem.canWrite (output s + 8) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  aligned : (s.readReg64 .x0).toNat % 8 = 0 ∧ (s.readReg64 .x1).toNat % 8 = 0
  separate : ∀ address, InOutput address (s.readReg64 .x1) → ¬ InState s address
  codeSeparate : ∀ i : Fin 16, ∀ j : Fin 72,
    s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 18, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

def path : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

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

def eventAt (base state output : Addr) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (state + BitVec.ofNat 64 usedField, 8)
    | 1 => some (state + BitVec.ofNat 64 headField, 8)
    | 2 => some (state + BitVec.ofNat 64 capacityField, 8)
    | 7 => some (state + BitVec.ofNat 64 entriesField, 8)
    | 8 => some (state + BitVec.ofNat 64 strideField, 8)
    | 14 => some (output, 8)
    | 15 => some (output + 8, 8)
    | _ => none)

def callTrace (base : Addr) (s : State) : List Access :=
  path.map (eventAt base (s.readReg64 .x0) (s.readReg64 .x1))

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

end Libp2p.McTail.ARM64
