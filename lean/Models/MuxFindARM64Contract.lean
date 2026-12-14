import Models.MuxFindARM64
import Models.VarintLengthARM64

namespace Libp2p.MuxFind.ARM64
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
  codeExtent : base.toNat + 92 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  data : DataAt s.mem.read64 (s.readReg64 .x0) (s.readReg64 .x1) q
  table : s.mem.canRead (s.readReg64 .x0 + 1312) 8 = true
  head : s.mem.canRead (s.readReg64 .x1) 8 = true
  id : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true
  side : s.mem.canRead (s.readReg64 .x1 + 16) 8 = true
  row : ∀ e ∈ q.chain, let p := record (s.readReg64 .x0) q e
    s.mem.canRead (p+16) 8 = true ∧ s.mem.canRead (p+24) 8 = true ∧ s.mem.canRead (p+112) 8 = true
  write : s.mem.canWrite (s.readReg64 .x2) 8 = true
  requestSpan : (s.readReg64 .x0).toNat + q.extent ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  sourceSpan : (s.readReg64 .x1).toNat + 24 ≤ 2^64
  sourceAlignment : (s.readReg64 .x1).toNat % 8 = 0
  outputSpan : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  outputAlignment : (s.readReg64 .x2).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, Contains (s.readReg64 .x2) 8 a →
    ¬Contains base 92 a ∧ ¬Contains (s.readReg64 .x1) 24 a ∧
      ¬Contains (s.readReg64 .x0) q.extent a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 23, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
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

def headerTrace (b s p : Word) : List Observation :=
  [(b,[.read (s+1312) 8]),(b+4,[.read p 8]),(b+8,[.read (p+8) 8]),
    (b+12,[.read (p+16) 8]),(b+16,[]),(b+20,[])]

def loopTrace (b state : Word) (q : Request) : List Entry → List Observation :=
  scan state q [(b+24,[]),(b+28,[]),(b+76,[])]
    (fun p => [(b+24,[]),(b+28,[]),(b+32,[]),(b+36,[]),(b+40,[.read (p+16) 8]),
      (b+44,[]),(b+48,[])])
    (fun p => [(b+52,[.read (p+24) 8]),(b+56,[]),(b+60,[]),(b+64,[])])
    (fun p => [(b+68,[.read (p+112) 8]),(b+72,[])])

def exitTrace (b dst : Word) : List Observation :=
  [(b+80,[.write dst 8]),(b+84,[]),(b+88,[])]

def events (b : Word) (s : State) (q : Request) : List Observation :=
  headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) ++
    loopTrace b (s.readReg64 .x0) q q.chain ++ exitTrace b (s.readReg64 .x2)

end Libp2p.MuxFind.ARM64
