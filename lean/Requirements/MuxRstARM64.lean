import Models.MuxRstARM64
import Models.VarintLengthARM64

namespace Libp2p.MuxRst.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def inputAddr (s : State) (offset : Nat) : Addr :=
  s.readReg64 x1 + BitVec.ofNat 64 offset

def stateAddr (s : State) (offset : Nat) : Addr :=
  s.readReg64 .x0 + BitVec.ofNat 64 offset

def slotAddr (s : State) (count : Word) : Addr :=
  stateAddr s (slotOffset count)

def SpanApart (p : Addr) (n : Nat) (q : Addr) (m : Nat) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val

structure Entry (base : Addr) (s : State) (count : Word) (reset : ResetWord) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  stateSpan : (s.readReg64 .x0).toNat + queueBytes ≤ 2^64
  inputSpan : (s.readReg64 x1).toNat + inputBytes ≤ 2^64
  stateAligned : (s.readReg64 .x0).toNat % 8 = 0
  inputAligned : (s.readReg64 x1).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  returnOutside : ∀ i : Fin 10, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  inputSeparate : SpanApart (s.readReg64 .x0) queueBytes (s.readReg64 x1) inputBytes
  codeSeparate : SpanApart (s.readReg64 .x0) queueBytes base (4 * words.length)
  countReadable : s.mem.canRead (stateAddr s 0) 8 = true
  resetReadable : s.mem.canRead (inputAddr s 0) 4 = true
  countWord : s.mem.read64 (stateAddr s 0) = count
  resetWord : s.mem.read32 (inputAddr s 0) = reset
  slotWritable : hasRoom count = true → s.mem.canWrite (slotAddr s count) 4 = true
  countWritable : hasRoom count = true → s.mem.canWrite (stateAddr s 0) 8 = true

def referenceMemory (s : State) (count : Word) (reset : ResetWord) : Memory :=
  if hasRoom count then
    (s.mem.write32 (slotAddr s count) reset).write64 (stateAddr s 0) (nextCount count)
  else s.mem

abbrev Access := Addr × Option (Bool × Addr × Nat)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ w _ _ mode => some (false, (evalAddrMode s mode).1, w.bytes)
    | .str w _ mode => some (true, (evalAddrMode s mode).1, w.bytes)
    | _ => none)

def accessGranted (s : State) (i : Instr) : Prop :=
  match i with
  | .ldr _ w _ _ mode => s.mem.canRead (evalAddrMode s mode).1 w.bytes = true
  | .str w _ mode => s.mem.canWrite (evalAddrMode s mode).1 w.bytes = true
  | _ => True

def eventAt (base : Addr) (s : State) (count : Word) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (false, stateAddr s 0, 8)
    | 3 => some (false, inputAddr s 0, 4)
    | 5 => some (true, slotAddr s count, 4)
    | 7 => some (true, stateAddr s 0, 8)
    | _ => none)

def path (count : Word) : List Nat :=
  if hasRoom count then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] else [0, 1, 2, 8, 9]

def callTrace (base : Addr) (s : State) (count : Word) : List Access :=
  (path count).map (eventAt base s count)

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
  | peer {trace initial final} (address : Addr) (byte : BitVec 8)
      (code : ∀ event ∈ trace, ∀ i : Fin 4, event.1 + BitVec.ofNat 64 i.val ≠ address)
      (data : ∀ event ∈ trace, ∀ write p n, event.2 = some (write, p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ address) :
      Interleaves p trace (patchState initial address byte) final →
      Interleaves p trace initial final

end Libp2p.MuxRst.ARM64
