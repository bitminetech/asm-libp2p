import Models.ConnPendingARM64
import Models.VarintLengthARM64

namespace Libp2p.ConnPending.ARM64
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
  codeExtent : base.toNat + 152 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  data : DataAt s.mem.read64 (s.readReg64 .x0) (s.readReg64 .x1) q
  table : s.mem.canRead (s.readReg64 .x0 + 1312) 8 = true
  head : s.mem.canRead (s.readReg64 .x1 + 1520#64) 8 = true
  pings : s.mem.canRead (s.readReg64 .x1 + 1496#64) 8 = true
  resets : s.mem.canRead (s.readReg64 .x1 + 1632#64) 8 = true
  flags : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  row : ∀ e ∈ q.chain, let p := record (s.readReg64 .x0) q e
    s.mem.canRead (p+24#64) 8 = true ∧
    s.mem.canRead (p+64#64) 8 = true ∧
    s.mem.canRead (p+80#64) 8 = true ∧
    s.mem.canRead (p+88#64) 8 = true ∧
    s.mem.canRead (p+112#64) 8 = true
  write : s.mem.canWrite (s.readReg64 .x2) 8 = true
  requestSpan : (s.readReg64 .x0).toNat + q.extent ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  sourceSpan : (s.readReg64 .x1).toNat + 1640 ≤ 2^64
  sourceAlignment : (s.readReg64 .x1).toNat % 8 = 0
  outputSpan : (s.readReg64 .x2).toNat + 8 ≤ 2^64
  outputAlignment : (s.readReg64 .x2).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, Contains (s.readReg64 .x2) 8 a →
    ¬Contains base 152 a ∧ ¬Contains (s.readReg64 .x1) 1640 a ∧
      ¬Contains (s.readReg64 .x0) q.extent a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutsideLeaf : ∀ i : Fin 38, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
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
  | retire {s : State} (site : Fin 38)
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

def startTrace (b state conn : Word) : List Observation :=
  [(b,[.read (state+1312) 8]),(b+4,[.read (conn+1520) 8]),(b+8,[]),(b+12,[.read (conn+1496) 8]),(b+16,[])]

def resetTrace (b conn : Word) : List Observation :=
  [(b+20,[.read (conn+1632) 8]),(b+24,[])]

def setupTrace (b : Word) : List Observation :=
  [(b+28,[]),(b+32,[]),(b+36,[]),(b+40,[])]

def pieces (b conn : Word) : Parts Observation where
  empty := [(b+44,[]),(b+48,[]),(b+136,[])]
  flags a := [(b+44,[]),(b+48,[]),(b+52,[]),(b+56,[]),(b+60,[.read (a+24) 8]),(b+64,[]),(b+68,[])]
  fin := [(b+72,[]),(b+76,[]),(b+80,[])]
  credit a := [(b+84,[.read (a+80) 8]),(b+88,[]),(b+92,[])]
  queue a := [(b+96,[.read (a+88) 8]),(b+100,[]),(b+104,[])]
  mux := [(b+108,[.read (conn+8) 8]),(b+112,[]),(b+116,[])]
  window a := [(b+120,[.read (a+64) 8]),(b+124,[])]
  advance a := [(b+128,[.read (a+112) 8]),(b+132,[])]

def exitTrace (b out : Word) : List Observation :=
  [(b+140,[.write (out) 8]),(b+144,[]),(b+148,[])]

def pathTrace (b state conn : Word) (q : Request) : List Observation :=
  startTrace b state conn ++ (if q.pings ≠ 0 then [] else
    resetTrace b conn ++ (if q.resets ≠ 0 then [] else
      setupTrace b ++ scan state q (pieces b conn) q.chain))

def events (b : Word) (s : State) (q : Request) : List Observation :=
  pathTrace b (s.readReg64 .x0) (s.readReg64 .x1) q ++ exitTrace b (s.readReg64 .x2)

end Libp2p.ConnPending.ARM64
