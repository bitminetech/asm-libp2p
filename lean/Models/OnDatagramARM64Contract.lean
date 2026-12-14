import Models.OnDatagramARM64
import Models.VarintLengthARM64

namespace Libp2p.OnDatagram.ARM64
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

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 100 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  extentWord : s.mem.read64 (s.readReg64 .x0) = BitVec.ofNat 64 q.extent
  offsetWord : s.mem.read64 (s.readReg64 .x0 + 8) = BitVec.ofNat 64 q.offset
  countWord : s.mem.read64 (s.readReg64 .x0 + 16) = BitVec.ofNat 64 q.count
  sizeWord : s.mem.read64 (s.readReg64 .x1) = BitVec.ofNat 64 q.length
  payloadWord : ∀ i, i < q.words → s.mem.read64 (s.readReg64 .x1 + displacement i) = q.payload i
  readExtent : s.mem.canRead (s.readReg64 .x0) 8 = true
  readOffset : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true
  readCount : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true
  readSize : s.mem.canRead (s.readReg64 .x1) 8 = true
  readBody : ∀ i, i < q.words → s.mem.canRead (s.readReg64 .x1 + displacement i) 8 = true
  write : Fits q → ∀ p, Target (s.readReg64 .x0) q p → s.mem.canWrite p 8 = true
  stateSpan : (s.readReg64 .x0).toNat + q.extent ≤ 2^64
  stateAlignment : (s.readReg64 .x0).toNat % 8 = 0
  queryExtent : (s.readReg64 .x1).toNat + q.length ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  queryAlignment : (s.readReg64 .x1).toNat % 8 = 0
  separate : ∀ a, Contains (s.readReg64 .x0) q.extent a →
    ¬Contains base 100 a ∧ ¬Contains (s.readReg64 .x1) q.length a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 25, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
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
  | retire {s : State} (site : Fin 25)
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

def checkTrace (b s r : Word) : List Observation :=
  [(b, [.read s 8]), (b+4, [.read (s+8) 8]), (b+8, [.read (s+16) 8]),
   (b+12, [.read r 8]), (b+16, []), (b+20, []), (b+24, []), (b+28, []), (b+32, [])]

def headerTrace (b s p : Word) : List Observation :=
  [(b+36, []), (b+40, []), (b+44, [.write (s+16) 8]), (b+48, [.write p 8]),
   (b+52, [.write (p+8) 8]), (b+56, [])]

def loopTrace (b r p : Word) (i : Nat) : Nat → List Observation
  | 0 => [(b+60, []), (b+64, []), (b+84, []), (b+88, [])]
  | n+1 => [(b+60, []), (b+64, []), (b+68, [.read (r + displacement i) 8]),
      (b+72, [.write (p + displacement i) 8]),
      (b+76, []), (b+80, [])] ++ loopTrace b r p (i+1) n

def events (b : Word) (s : State) (q : Request) : List Observation :=
  let state := s.readReg64 .x0
  let p := dest state q
  checkTrace b state (s.readReg64 .x1) ++
    if Fits q then headerTrace b state p ++ loopTrace b (s.readReg64 .x1) p 0 q.words
    else [(b+92, []), (b+96, [])]

end Libp2p.OnDatagram.ARM64
