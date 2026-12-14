import Models.IdxAddARM64
import Models.VarintLengthARM64

namespace Libp2p.IdxAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev permitted (s : State) : Instr → Prop
  | .ldr _ width _ _ mode => s.mem.canRead (evalAddrMode s mode).1 width.bytes = true
  | .ldp .W64 false _ _ mode =>
    let addr := (evalAddrMode s mode).1
    s.mem.canRead addr 8 = true ∧ s.mem.canRead (addr + 8) 8 = true
  | .str width _ mode => s.mem.canWrite (evalAddrMode s mode).1 width.bytes = true
  | _ => True

abbrev Word := BitVec 64

def slot (index : Word) (i : Nat) : Word := index + BitVec.ofNat 64 (i * 4)

def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = start + BitVec.ofNat 64 i.val

structure CallBoundary (base : Word) (s : State) (q : Request) (cells : Cells) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 88 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q cells
  countWord : s.mem.read64 (s.readReg64 .x1) = BitVec.ofNat 64 q.slots
  hashWord : s.mem.read64 (s.readReg64 .x1 + 8) = q.hash
  entryWord : s.mem.read64 (s.readReg64 .x1 + 16) = BitVec.ofNat 64 q.entry
  readCount : s.mem.canRead (s.readReg64 .x1) 8 = true
  readHash : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true
  readEntry : s.mem.canRead (s.readReg64 .x1 + 16) 8 = true
  table : ∀ i < q.slots, s.mem.read32 (slot (s.readReg64 .x0) i) = cells i
  readSlot : ∀ i < q.slots, s.mem.canRead (slot (s.readReg64 .x0) i) 4 = true
  writeSlot : ∀ i < q.slots, s.mem.canWrite (slot (s.readReg64 .x0) i) 4 = true
  stateSpan : (s.readReg64 .x0).toNat + q.slots * 4 ≤ 2^64
  stateAlignment : (s.readReg64 .x0).toNat % 4 = 0
  queryExtent : (s.readReg64 .x1).toNat + 24 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  queryAlignment : (s.readReg64 .x1).toNat % 8 = 0
  separateCode : ∀ i < q.slots, ∀ j : Fin 4, ¬Contains base 88
    (slot (s.readReg64 .x0) i + BitVec.ofNat 64 j.val)
  separateInput : ∀ i < q.slots, ∀ j : Fin 4, ¬Contains (s.readReg64 .x1) 24
    (slot (s.readReg64 .x0) i + BitVec.ofNat 64 j.val)
  separateReturn : ∀ i < q.slots, ∀ j : Fin 4, ¬Contains (s.readReg64 .lr) 4
    (slot (s.readReg64 .x0) i + BitVec.ofNat 64 j.val)
  returnOutsideLeaf : ∀ i : Fin 22, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

inductive Access where
  | read (address : Word) (width : Nat)
  | write (address : Word) (width : Nat)
  deriving DecidableEq

def accesses (s : State) : Instr → List Access
  | .ldr _ width _ _ mode => [.read (evalAddrMode s mode).1 width.bytes]
  | .ldp .W64 false _ _ mode =>
    let address := (evalAddrMode s mode).1
    [.read address 8, .read (address + 8) 8]
  | .str width _ mode => [.write (evalAddrMode s mode).1 width.bytes]
  | _ => []

abbrev Observation := Word × List Access

inductive ObservedStep (base : Word) : State → Observation → State → Prop
  | retire {s : State} (site : Fin 22)
      (running : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val])
      (grant : permitted s instructions[site.val]) :
      ObservedStep base s (s.pc, accesses s instructions[site.val])
        ((program base).evalInst instructions[site.val] s)

inductive ObservedRun (base : Word) : State → List Observation → State → Prop
  | done (s : State) : ObservedRun base s [] s
  | next {s u t : State} {event : Observation} {rest : List Observation}
      (current : ObservedStep base s event u)
      (following : ObservedRun base u rest t) :
      ObservedRun base s (event :: rest) t

def Separate (event : Observation) (address : Word) : Prop :=
  (∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ address) ∧
  (∀ p n, Access.read p n ∈ event.2 ∨ Access.write p n ∈ event.2 →
    ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ address)

abbrev Write := Word × BitVec 8

def Disjoint (writes : List Write) (events : List Observation) : Prop :=
  ∀ w ∈ writes, ∀ event ∈ events, Separate event w.1

inductive Interleaves (base : Word) : State → List Observation → State → Prop
  | done (s : State) : Interleaves base s [] s
  | cpu {s u t : State} {event : Observation} {rest : List Observation}
      (one : ObservedStep base s event u) (tail : Interleaves base u rest t) :
      Interleaves base s (event :: rest) t
  | peer {s t : State} {events : List Observation} (a : Word) (b : BitVec 8)
      (apart : ∀ event ∈ events, Separate event a)
      (allowed : s.mem.canWrite a 1 = true)
      (later : Interleaves base (patchState s a b) events t) :
      Interleaves base s events t

def roundTrace (base : Word) : List Observation :=
  [(base + 20, []), (base + 24, []), (base + 28, []), (base + 32, []),
   (base + 36, []), (base + 40, []), (base + 44, [])]

def roundsTrace (base : Word) : Nat → List Observation
  | 0 => []
  | n+1 => roundTrace base ++ roundsTrace base n

def setupTrace (base input : Word) : List Observation :=
  [(base, [.read (input + 8) 8]), (base + 4, [.read (input + 16) 8]), (base + 8, [.read input 8]),
   (base + 12, []), (base + 16, [])] ++ roundsTrace base 64 ++ [(base + 48, [])]

def probeTrace (base index : Word) : List Nat → List Observation
  | [] => []
  | i :: rest => [(base + 52, [.read (slot index i) 4]), (base + 56, [])] ++
    (if rest.isEmpty then [] else [(base + 60, []), (base + 64, []), (base + 68, []), (base + 72, [])]) ++
      probeTrace base index rest

def exitTrace (base out : Word) : List Observation :=
  [(base + 76, [.write out 4]), (base + 80, []), (base + 84, [])]

def events (base : Word) (s : State) (q : Request) (cells : Cells) : List Observation :=
  setupTrace base (s.readReg64 .x1) ++ probeTrace base (s.readReg64 .x0) (visits q cells) ++
    exitTrace base (slot (s.readReg64 .x0) (target q cells))

end Libp2p.IdxAdd.ARM64
