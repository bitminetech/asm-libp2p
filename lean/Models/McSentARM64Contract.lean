import Models.McSentARM64
import Models.VarintLengthARM64
import Models.SeenDeliveredARM64Contract

namespace Libp2p.McSent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState)

abbrev permitted := SeenDelivered.ARM64.permitted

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
  | retire {s : State} (site : Fin 23)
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


def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = start + BitVec.ofNat 64 i.val

structure Input where
  entry : Word
  query : Word
  out : Word
  memory : Memory

def Input.peer (i : Input) : Word := i.memory.read64 i.query
def Input.limit (i : Input) : Word := i.memory.read64 (i.query + 8)
def Input.slot (i : Input) : Word := counterPtr i.entry i.peer
def Input.before (i : Input) : Word := i.memory.read64 i.slot
def Input.sends (i : Input) : Prop := allowed i.before i.peer i.limit
instance (i : Input) : Decidable i.sends := inferInstanceAs (Decidable (allowed _ _ _))
def Input.result (i : Input) : Word := McSent.result i.before i.peer i.limit

def Input.stateAfter (i : Input) : Memory :=
  if i.sends then i.memory.write64 i.slot (update i.before i.peer i.limit) else i.memory

def Input.finalMemory (i : Input) : Memory := i.stateAfter.write64 i.out i.result

def input (s : State) : Input := ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.mem⟩

structure CallBoundary (base : Word) (s : State) (bytes peers : Nat) : Prop where
  geometry : Geometry (input s).entry (input s).query (input s).out (input s).peer bytes peers
  image : HasImage base s.mem
  entry : s.pc = base
  live : s.status = .Running
  queryRead : s.mem.canRead (input s).query 8 = true
  limitRead : s.mem.canRead ((input s).query + 8) 8 = true
  stateRead : s.mem.canRead (input s).slot 8 = true
  stateWrite : s.mem.canWrite (input s).slot 8 = true
  outWrite : s.mem.canWrite (input s).out 8 = true
  codeSeparate : ∀ (i : Fin 23) (j : Fin 4) (byte : Word),
    Contains (input s).entry bytes byte ∨ Contains (input s).out 8 byte →
    base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ byte
  stateSeparate : ∀ byte, Contains (input s).entry bytes byte →
    ¬Contains (input s).query 16 byte ∧ ¬Contains (input s).out 8 byte ∧
      ¬Contains (s.readReg64 .lr) 4 byte
  outputSeparate : ∀ byte, Contains (input s).out 8 byte →
    ¬Contains (input s).query 16 byte ∧ ¬Contains (s.readReg64 .lr) 4 byte
  returnOutside : ∀ i : Fin 23, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExec : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  stackAlignment : s.sp.toNat % 16 = 0

def path (i : Input) : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] ++
    (if i.sends then [15,16,17,18,19] else []) ++ [20,21,22]

def project (base : Word) (i : Input) (site : Nat) : Observation :=
  (base + BitVec.ofNat 64 (4 * site),
    match site with
    | 1 => [.read i.query 8, .read (i.query + 8) 8]
    | 6 => [.read i.slot 8]
    | 18 => [.write i.slot 8]
    | 20 => [.write i.out 8]
    | _ => [])

def trace (base : Word) (i : Input) : List Observation := (path i).map (project base i)

end Libp2p.McSent.ARM64
