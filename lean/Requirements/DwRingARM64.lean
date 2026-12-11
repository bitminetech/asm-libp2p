import Models.DwRingARM64
import Models.VarintLengthARM64

namespace Libp2p.DwRing.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev Addr := BitVec 64

def tableField (s : State) : Addr := s.readReg64 .x0 + BitVec.ofNat 64 ringOffsetField
def ringSlotsAddress (s : State) : Addr := s.readReg64 .x0 + BitVec.ofNat 64 ringSlotsField
def stateSize (s : State) : Nat := (s.mem.read64 (s.readReg64 .x0)).toNat
def peerCount (s : State) : Nat := (s.mem.read64 (s.readReg64 .x0 + 1336)).toNat
def ringSlots (s : State) : Addr := s.mem.read64 (ringSlotsAddress s)
def tableStart (s : State) : Addr := s.mem.read64 (tableField s)
def peerIndex (s : State) : Addr := s.mem.read64 (s.readReg64 .x1)
def resultOffset (s : State) : Addr :=
  BitVec.ofNat 64 (ringOffset (tableStart s).toNat (ringSlots s).toNat
    (peerIndex s).toNat)

def InWord (a base : Addr) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val
def InInput (a base : Addr) : Prop := InWord a base
def InState (s : State) (a : Addr) : Prop :=
  ∃ i < stateSize s, a = s.readReg64 .x0 + BitVec.ofNat 64 i

def referenceMemory (s : State) : Memory :=
  s.mem.write64 (s.readReg64 x2) (resultOffset s)

structure Entry (base : Addr) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  layout : Layout (stateSize s) (tableStart s).toNat (peerCount s) (ringSlots s).toNat
  peerValid : (peerIndex s).toNat < peerCount s
  stateSpan : (s.readReg64 .x0).toNat + stateSize s < 2^64
  stateReadable : ∀ i < stateSize s, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 i) 1 = true
  indexSpan : (s.readReg64 .x1).toNat + 8 ≤ 2^64
  outputSpan : (s.readReg64 x2).toNat + 8 ≤ 2^64
  tableReadable : s.mem.canRead (tableField s) 8 = true
  countReadable : s.mem.canRead (ringSlotsAddress s) 8 = true
  indexReadable : s.mem.canRead (s.readReg64 .x1) 8 = true
  outputWritable : s.mem.canWrite (s.readReg64 x2) 8 = true
  aligned : (s.readReg64 .x0).toNat % 8 = 0 ∧
    (s.readReg64 .x1).toNat % 8 = 0 ∧ (s.readReg64 x2).toNat % 8 = 0
  separate : ∀ address, InWord address (s.readReg64 x2) →
    ¬ (InState s address ∨ InInput address (s.readReg64 .x1))
  codeSeparate : ∀ i : Fin 8, ∀ j : Fin 36,
    s.readReg64 x2 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  returnOutside : ∀ i : Fin 9, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  stackAligned : s.sp.toNat % 16 = 0

def path : List Nat := [0,1,2,3,4,5,6,7,8]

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

def eventAt (base input state output : Addr) (site : Nat) : Access :=
  (base + BitVec.ofNat 64 (4 * site), match site with
    | 0 => some (state + BitVec.ofNat 64 ringSlotsField, 8)
    | 1 => some (input, 8)
    | 4 => some (state + BitVec.ofNat 64 ringOffsetField, 8)
    | 6 => some (output, 8)
    | _ => none)

def callTrace (base : Addr) (s : State) : List Access :=
  path.map (eventAt base (s.readReg64 .x1) (s.readReg64 .x0) (s.readReg64 x2))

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

end Libp2p.DwRing.ARM64
