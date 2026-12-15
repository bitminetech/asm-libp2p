import Models.HeapFreeARM64Path
import Models.IdxDelARM64Schedule
import Models.McDropTailARM64
import Models.StreamResetARM64Contract
import Requirements.McDropTail
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32#64
def saved (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def spill (s : State) (m : Memory) :=
  (m.write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def result (_b : Word) (s : State) (q : Request) :=
  reference q Memory.write64 Memory.write32 (ptr s) (spill s) id (saved s)
def freeState (b : Word) (s : State) := (s.writeReg64 .lr (b+32)).setPC (b-49296)
def delState (b : Word) (s : State) (q : Request) :=
  ((((s.writeReg64 .x0 (cells (ptr s) q)).writeReg64 .x1 (arg s+8)).writeReg64 .x2
    (table (ptr s) q)).writeReg64 .lr (b+84)).setPC (b-1776)
def localBytes (s : State) := Contains (frame s) 32
def before (s : State) (q : Request) (x : Word) :=
  localBytes s x ∨ HeapByte (ptr s) q x
def marked (s : State) (q : Request) (x : Word) :=
  before s q x ∨ Byte (flag (ptr s) q) 8 x
def prior (s : State) (q : Request) (x : Word) :=
  marked s q x ∨ Byte (count (ptr s)) 8 x
def owned (s : State) (q : Request) (x : Word) :=
  prior s q x ∨ Byte (cells (ptr s) q) (4*q.del.slots) x

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : b.toNat + 92 ≤ 2^64
  lower : 49296 ≤ b.toNat
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  data : Metadata s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  space : 32 ≤ s.sp.toNat
  stack : ∀ j < 4, s.mem.canRead (frame s + word (j*8)) 8 = true ∧ s.mem.canWrite (frame s + word (j*8)) 8 = true
  counter : s.mem.canRead (count (ptr s)) 8 = true
  row : s.mem.canRead (arg s+32) 8 = true
  write : s.mem.canWrite (count (ptr s)) 8 = true
  clear : s.mem.canWrite (flag (ptr s) q) 8 = true
  entries : s.mem.canRead (ptr s+1392) 8 = true
  index : s.mem.canRead (ptr s+1408) 8 = true
  free : q.used ≠ 0 → HeapFree.ARM64.CallBoundary (b-49296) (freeState b s) q.heap
  del : q.used ≠ 0 → IdxDel.ARM64.CallBoundary (b-1776) (delState b s q) q.del
  outside : ¬Contains b 92 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  apart : ∀ x, owned s q x → ¬Contains (s.readReg64 .lr) 4 x ∧ ¬Contains b 92 x
  freeCode : Clear (localBytes s) (b-49296) 228
  delCode : Clear (prior s q) (b-1776) 260
  heapStack : ∀ i, HeapFree.Slot q.heap i → Clear (localBytes s) (ptr s+word i) 8
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 40 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  argStack : Clear (localBytes s) (arg s) 8
  unmarked : Clear (marked s q) (count (ptr s)) 8
  rowApart : Clear (before s q) (arg s+32) 8
  entriesApart : Clear (prior s q) (ptr s+1392) 8
  indexApart : Clear (prior s q) (ptr s+1408) 8
  inputs : DisjointData (ptr s) (arg s) q (prior s q)
  stackApart : ∀ x, localBytes s x → ¬Changed (ptr s) q x ∧ ¬Byte (cells (ptr s) q) (4*q.del.slots) x

def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => PeerRelease.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ PeerRelease.ARM64.permitted s i
  | _ => PeerRelease.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 23)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)


def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a)

end Libp2p.McDropTail.ARM64
