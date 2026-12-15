import Models.PromiseAddARM64
import Models.VarintLengthARM64

namespace Libp2p.PromiseAdd.ARM64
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

def Contains (start : Word) (length : Nat) (p : Word) : Prop :=
  ∃ i : Fin length, p = start + BitVec.ofNat 64 i.val

def owned (s : State) (_q : Request) (a : Word) : Prop :=
  Contains (s.readReg64 .x1) tableBytes a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 112 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Fields s.mem.read64 (s.readReg64 .x0) q
  table : Table s.mem.read64 (s.readReg64 .x1) q.peers
  readInput : ∀ d : Nat, d % 8 = 0 → d < 64 →
    s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 d) 8 = true
  readRow : ∀ p, InTable (s.readReg64 .x1) p → s.mem.canRead p 8 = true
  write : ∀ p, InTable (s.readReg64 .x1) p → ∀ d : Nat, d % 8 = 0 → d ≤ 48 →
    s.mem.canWrite (p + BitVec.ofNat 64 d) 8 = true
  requestSpan : (s.readReg64 .x0).toNat + 64 ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  outputSpan : (s.readReg64 .x1).toNat + tableBytes ≤ 2^64
  outputAlignment : (s.readReg64 .x1).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, owned s q a →
    ¬Contains base 112 a ∧ ¬Contains (s.readReg64 .x0) 64 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 28, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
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
  | retire {s : State} (site : Fin 28)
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

def foundTrace (b request p : Word) : List Observation :=
  [((b + 40), [.read request 8]), ((b + 44), [.write p 8]), ((b + 48), [.read (request + 8) 8]),
    ((b + 52), [.read (request + 56) 8]), ((b + 56), []), ((b + 60), [.write (p + 8) 8]),
    ((b + 64), [.read (request + 16) 8]), ((b + 68), [.write (p + 16) 8]), ((b + 72), [.read (request + 24) 8]),
    ((b + 76), [.write (p + 24) 8]), ((b + 80), [.read (request + 32) 8]), ((b + 84), [.write (p + 32) 8]),
    ((b + 88), [.read (request + 40) 8]), ((b + 92), [.write (p + 40) 8]), ((b + 96), [.read (request + 48) 8]),
    ((b + 100), [.write (p + 48) 8]), ((b + 104), []), ((b + 108), [])]

def loopTrace (b request row : Word) (vacant : List Bool) : List Observation :=
  scan [((b + 8), []), ((b + 12), []), ((b + 104), []),
    ((b + 108), [])]
    (fun p => [((b + 8), []), ((b + 12), []), ((b + 16), [.read p 8]),
    ((b + 20), []), ((b + 24), [])])
    [((b + 28), []), ((b + 32), []), ((b + 36), [])]
    (fun p => foundTrace b request p) row vacant

def publicTrace (b request row : Word) (q : Request) : List Observation :=
  [(b, []), ((b + 4), [])] ++ loopTrace b request row (slots q)

def events (b : Word) (s : State) (q : Request) : List Observation :=
  publicTrace b (s.readReg64 .x0) (s.readReg64 .x1) q

end Libp2p.PromiseAdd.ARM64
