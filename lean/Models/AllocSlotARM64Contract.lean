import Models.AllocSlotARM64
import Models.VarintLengthARM64

namespace Libp2p.AllocSlot.ARM64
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

def owned (s : State) (q : Request) := Owned q (s.readReg64 .x1) (s.readReg64 .x2)

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 108 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Fields s.mem.read64 (s.readReg64 .x0) q
  table : Table s.mem.read64 (s.readReg64 .x1) q (BitVec.ofNat 64 q.offset) q.heads
  readInput : ∀ d : Nat, d % 8 = 0 → d < 24 → s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 d) 8 = true
  readRow : ∀ off, InTable q off → s.mem.canRead (s.readReg64 .x1 + off) 8 = true
  write : ∀ a, Writable q (s.readReg64 .x1) (s.readReg64 .x2) a → s.mem.canWrite a 8 = true
  resultSpan : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  resultAligned : (s.readReg64 .x2).toNat % 8 = 0
  resultApart : ∀ a, Contains (s.readReg64 .x2) 8 a → ¬Contains (s.readReg64 .x1) (q.offset + extent q) a
  requestSpan : (s.readReg64 .x0).toNat + 24 ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  outputSpan : (s.readReg64 .x1).toNat + (q.offset + extent q) ≤ 2^64
  outputAlignment : (s.readReg64 .x1).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, owned s q a →
    ¬Contains base 108 a ∧ ¬Contains (s.readReg64 .x0) 24 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 27, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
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
  | retire {s : State} (site : Fin 27)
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

def clearTrace (b p out : Word) (n : Nat) : List Observation :=
  fill [((b + 68), []), ((b + 72), []), ((b + 76), []), ((b + 80), []), ((b + 96), [.write out 8]), ((b + 100), []), ((b + 104), [])]
    (fun a => [((b + 68), []), ((b + 72), []), ((b + 76), []), ((b + 80), []), ((b + 84), [.write a 8]), ((b + 88), [])]) p n

def foundTrace (b p out : Word) (n : Nat) : List Observation :=
  [((b + 52), []), ((b + 56), []), ((b + 60), []), ((b + 64), [.write p 8])] ++ clearTrace b p out n

def loopTrace (b row out : Word) (q : Request) (flags : List Bool) : List Observation :=
  scan [((b + 12), []), ((b + 16), []), ((b + 92), []), ((b + 96), [.write out 8]), ((b + 100), []), ((b + 104), [])]
    (fun p => [((b + 12), []), ((b + 16), []), ((b + 20), []), ((b + 24), [.read p 8]), ((b + 28), []), ((b + 32), []), ((b + 36), [])]) [((b + 40), []), ((b + 44), []), ((b + 48), [])]
    (fun p => foundTrace b p out q.payload) (BitVec.ofNat 64 (stride q)) row flags

def publicTrace (b request table out : Word) (q : Request) : List Observation :=
  [(b, [.read request 8]), ((b + 4), [.read (request+8) 8]), ((b + 8), [.read (request+16) 8])] ++ loopTrace b (table + BitVec.ofNat 64 q.offset) out q (slots q)

def events (b : Word) (s : State) (q : Request) : List Observation :=
  publicTrace b (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) q

end Libp2p.AllocSlot.ARM64
