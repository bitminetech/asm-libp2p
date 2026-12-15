import Models.PromiseKeepARM64
import Models.VarintLengthARM64

namespace Libp2p.PromiseKeep.ARM64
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
  codeExtent : base.toNat + 124 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Fields s.mem.read64 s.mem.read8 (s.readReg64 .x0) q
  table : Table s.mem.read64 s.mem.read8 q (s.readReg64 .x1) q.entries
  readInput : s.mem.canRead (s.readReg64 .x0) 8 = true
  readByte : ∀ i < q.count, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 i + 8) 1 = true
  readRow : ∀ p, InTable (s.readReg64 .x1) p → s.mem.canRead p 8 = true
  readLength : ∀ p, InTable (s.readReg64 .x1) p → s.mem.canRead (p+16) 8 = true
  readID : ∀ p, InTable (s.readReg64 .x1) p → ∀ i < q.count, s.mem.canRead (p + BitVec.ofNat 64 i + 24) 1 = true
  write : ∀ p, InTable (s.readReg64 .x1) p → s.mem.canWrite p 8 = true
  requestSpan : (s.readReg64 .x0).toNat + 40 ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  outputSpan : (s.readReg64 .x1).toNat + tableBytes ≤ 2^64
  outputAlignment : (s.readReg64 .x1).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, owned s q a →
    ¬Contains base 124 a ∧ ¬Contains (s.readReg64 .x0) 40 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 31, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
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
  | retire {s : State} (site : Fin 31)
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

def byteTrace (b request p : Word) (i n : Nat) : List Observation :=
  compareBytes [((b + 52), []), ((b + 56), [])]
    (fun i => [((b + 52), []), ((b + 56), []), ((b + 60), []), ((b + 64), []), ((b + 68), [.read (request + BitVec.ofNat 64 i + 8) 1]), ((b + 72), [.read (p + BitVec.ofNat 64 i + 24) 1]), ((b + 76), []), ((b + 80), []), ((b + 84), []), ((b + 88), [])]) i n

def finishTrace (b p : Word) (hit : Bool) : List Observation :=
  [((b + 92), []), ((b + 96), [])] ++ (if hit then [((b + 100), [.write p 8])] else []) ++ [((b + 104), []), ((b + 108), []), ((b + 112), [])]

def visitTrace (b request p : Word) (count : Nat) : Tag → List Observation
  | .vacant => [((b + 12), []), ((b + 16), []), ((b + 20), [.read p 8]), ((b + 24), []), ((b + 28), [])] ++ [((b + 104), []), ((b + 108), []), ((b + 112), [])]
  | .other => [((b + 12), []), ((b + 16), []), ((b + 20), [.read p 8]), ((b + 24), []), ((b + 28), [])] ++ [((b + 32), [.read (p + 16) 8]), ((b + 36), []), ((b + 40), [])] ++ [((b + 104), []), ((b + 108), []), ((b + 112), [])]
  | .checked hit => [((b + 12), []), ((b + 16), []), ((b + 20), [.read p 8]), ((b + 24), []), ((b + 28), [])] ++ [((b + 32), [.read (p + 16) 8]), ((b + 36), []), ((b + 40), [])] ++ [((b + 44), []), ((b + 48), [])] ++
      byteTrace b request p 0 count ++ finishTrace b p hit

def loopTrace (b request row : Word) (count : Nat) (tags : List Tag) : List Observation :=
  scan [((b + 12), []), ((b + 16), []), ((b + 116), []), ((b + 120), [])] (fun p => visitTrace b request p count) row tags

def publicTrace (b request row : Word) (q : Request) : List Observation :=
  [(b, []), ((b + 4), []), ((b + 8), [.read request 8])] ++ loopTrace b request row q.count (slots q)

def events (b : Word) (s : State) (q : Request) : List Observation :=
  publicTrace b (s.readReg64 .x0) (s.readReg64 .x1) q

end Libp2p.PromiseKeep.ARM64
