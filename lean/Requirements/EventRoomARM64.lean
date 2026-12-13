import Models.EventRoomARM64
import Requirements.EventRoom
import Models.VarintLengthARM64
import Proofs.Baseline

namespace Libp2p.EventRoom.ARM64

open Arm64

abbrev Addr := BitVec 64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev x2 : Reg := .gpr 2
def stateAddress (s : State) : Addr := s.readReg64 .x0
def eventAddress (s : State) : Addr := s.readReg64 .x1
def outputAddress (s : State) : Addr := s.readReg64 x2
def kind (s : State) : Addr := s.mem.read64 (eventAddress s + 8)
def size (s : State) : Addr := s.mem.read64 (eventAddress s)
def count (s : State) : Addr := s.mem.read64 (eventAddress s + 24)
def stateSize (s : State) : Addr := s.mem.read64 (stateAddress s)
def tableStart (s : State) : Addr := s.mem.read64 (stateAddress s + 1328)
def peers (s : State) : Addr := s.mem.read64 (stateAddress s + 1336)
def quicOffset (s : State) : Addr := s.mem.read64 (stateAddress s + 1504)
def quicAddress (s : State) : Addr := stateAddress s + quicOffset s
def quicSize (s : State) : Addr := s.mem.read64 (quicAddress s)
def quicUsed (s : State) : Addr := s.mem.read64 (quicAddress s + 16)

def input (s : State) : Input :=
  ⟨(kind s).toNat, (size s).toNat, (count s).toNat, (peers s).toNat,
    (quicSize s).toNat, (quicUsed s).toNat⟩
def result (s : State) : Addr := BitVec.ofNat 64 (bytesNeeded (input s))
def referenceMemory (s : State) : Memory := s.mem.write64 (outputAddress s) (result s)

def InBytes (address base : Addr) (width : Nat) : Prop :=
  ∃ i : Fin width, address = base + BitVec.ofNat 64 i.val

def Authorized (s : State) (address : Addr) : Prop :=
  InBytes address (stateAddress s) (stateSize s).toNat ∨
  InBytes address (eventAddress s) (size s).toNat ∨ InBytes address (outputAddress s) 8

def Protected (base : Addr) (s : State) (address : Addr) : Prop :=
  InBytes address base 148 ∨ Authorized s address ∨ InBytes address (s.readReg64 .lr) 4

structure Entry (base : Addr) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 148 ≤ 2 ^ 64
  valid : ∃ available, Valid available (stateSize s).toNat (tableStart s).toNat
    (quicOffset s).toNat (input s) ∧ (eventAddress s).toNat + available ≤ 2 ^ 64
  stateExtent : (stateAddress s).toNat + (stateSize s).toNat ≤ 2 ^ 64
  stateReadable : s.mem.canRead (stateAddress s) (stateSize s).toNat = true
  inputReadable : s.mem.canRead (eventAddress s) (size s).toNat = true
  outputWritable : s.mem.canWrite (outputAddress s) 8 = true
  stateAligned : (stateAddress s).toNat % 8 = 0
  inputAligned : (eventAddress s).toNat % 8 = 0
  outputAligned : (outputAddress s).toNat % 8 = 0
  outputExtent : (outputAddress s).toNat + 8 ≤ 2 ^ 64
  stateSeparate : ∀ i : Fin (stateSize s).toNat, ∀ k : Fin 8,
    stateAddress s + BitVec.ofNat 64 i.val ≠ outputAddress s + BitVec.ofNat 64 k.val
  inputSeparate : ∀ i : Fin (size s).toNat, ∀ k : Fin 8,
    eventAddress s + BitVec.ofNat 64 i.val ≠ outputAddress s + BitVec.ofNat 64 k.val
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 148,
    outputAddress s + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnSeparate : ∀ i : Fin 8, ∀ j : Fin 4,
    outputAddress s + BitVec.ofNat 64 i.val ≠ s.readReg64 .lr + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 37, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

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

def path (tag : Addr) : List Nat :=
  [0, 1, 2] ++
  (if tag = 24 then [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] else
    [13, 14] ++ (if tag = 4 then [15, 16, 17, 18] else
      [19, 20] ++ (if tag = 21 then [21, 22, 23, 24] else
        [25, 26] ++ (if tag = 6 then [33] else
          [27, 28] ++ (if tag = 3 then [33] else
            [29, 30] ++ (if tag = 8 then [33] else [31, 32])))))) ++
  [34, 35, 36]

def traceAt (base state event queue output : Addr) (i : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * i), match i with
    | 0 => some (event + 8, 8)
    | 3 => some (event, 8)
    | 4 => some (state + 1504, 8)
    | 6 => some (queue, 8)
    | 8 => some (queue + 16, 8)
    | 15 => some (event + 24, 8)
    | 21 => some (state + 1336, 8)
    | 34 => some (output, 8)
    | _ => none)

def callTrace (base : Addr) (s : State) : List Access :=
  (path (kind s)).map (traceAt base (stateAddress s) (eventAddress s) (quicAddress s) (outputAddress s))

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

end Libp2p.EventRoom.ARM64
