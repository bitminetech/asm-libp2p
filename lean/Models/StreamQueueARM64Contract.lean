import Models.GSAllocARM64Contract
import Models.HeapFreeARM64Path
import Models.IdxDelARM64Schedule
import Models.StreamQueueARM64
import Models.StreamResetARM64Contract
import Requirements.StreamQueue
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev src (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 48#64
def saved (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def pair (s : State) (m : Memory) :=
  (m.write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def spill (s : State) (m : Memory) := (pair s m).write64 (frame s+32) (src s)
def result (_b : Word) (s : State) (q : Request) :=
  if q.count = 0 then saved s else
    reference Memory.write64 Memory.write8 (ptr s) (arg s) q (spill s (saved s))
def allocState (b : Word) (s : State) := (s.writeReg64 .lr (b+28)).setPC (b-272)
def localBytes (s : State) := Contains (frame s) 48
def before (s : State) (q : Request) (x : Word) :=
  localBytes s x ∨ Allocated (ptr s) (arg s) q x
def owned (s : State) (q : Request) (x : Word) :=
  localBytes s x ∨ Writes (ptr s) (arg s) q x

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : b.toNat + 152 ≤ 2^64
  lower : 272 ≤ b.toNat
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  data : Metadata s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  space : 48 ≤ s.sp.toNat
  stack : ∀ j < 6, s.mem.canRead (frame s + word (j*8)) 8 = true ∧ s.mem.canWrite (frame s + word (j*8)) 8 = true
  alloc : q.count ≠ 0 → GSAlloc.ARM64.CallBoundary (b-272) (allocState b s) q.heap
  outside : ¬Contains b 152 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  apart : ∀ x, owned s q x → ¬Contains (s.readReg64 .lr) 4 x ∧ ¬Contains b 152 x
  allocCode : Clear (localBytes s) (b-272) 268
  heapStack : ∀ i, GSAlloc.Slot q.heap i → Clear (localBytes s) (ptr s+word i) 8
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 24 ≤ 2^64
  sourceSpan : (src s).toNat + q.count ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (src s).toNat % 8 = 0
  stackApart : ∀ x, localBytes s x → ¬Writes (ptr s) (arg s) q x
  offsetApart : Clear (HeapByte (ptr s) q) (arg s) 8
  countApart : Clear (before s q) (arg s+8) 8
  rowApart : Clear (before s q) (arg s+16) 8
  tailApart : Clear (before s q) (StreamQueue.slot (ptr s) q+96) 8
  totalApart : Clear (before s q) (StreamQueue.slot (ptr s) q+104) 8
  borrowed : Clear (owned s q) (src s) q.count
  bytes : ∀ i (hi : i < q.count), s.mem.read8 (src s+word i) = q.bytes[i]
  offsetR : s.mem.canRead (arg s) 8 = true
  countR : s.mem.canRead (arg s+8) 8 = true
  rowR : s.mem.canRead (arg s+16) 8 = true
  tailR : s.mem.canRead (StreamQueue.slot (ptr s) q+96) 8 = true
  totalR : s.mem.canRead (StreamQueue.slot (ptr s) q+104) 8 = true
  linkW : q.offset ≠ 0 → s.mem.canWrite (link (ptr s) q) 8 = true
  tailW : q.offset ≠ 0 → s.mem.canWrite (StreamQueue.slot (ptr s) q+96) 8 = true
  totalW : q.offset ≠ 0 → s.mem.canWrite (StreamQueue.slot (ptr s) q+104) 8 = true
  byteR : ∀ i < q.count, s.mem.canRead (src s+word i) 1 = true
  byteW : q.offset ≠ 0 → ∀ i < q.count, s.mem.canWrite (dst (ptr s) q+word i) 1 = true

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
  | step {s t : State} {es : List Observation} (i : Fin 38)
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

end Libp2p.StreamQueue.ARM64
