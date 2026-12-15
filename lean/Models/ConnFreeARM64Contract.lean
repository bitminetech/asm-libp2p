import Models.ConnFreeARM64
import Models.HeapFreeARM64Path
import Requirements.ConnFree
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.ConnFree.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.heap.extent
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  callee : HeapFree.ARM64.HasImage (base-25392) s.mem
  codeExtent : base.toNat + 60 ≤ 2^64
  codeStart : 25392 ≤ base.toNat
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  request : s.mem.canRead (arg s) 8 = true
  stateFlag : s.mem.canWrite (record (ptr s) q + 4) 4 = true
  rights : ∀ i, HeapFree.Slot q.heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 8 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  stack : ∀ i, i + 8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  separate : ∀ a, owned s q a → ¬Contains base 60 a ∧ ¬Contains (base-25392) 228 a ∧
    ¬Contains (arg s) 8 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 15, s.readReg64 .lr ≠ base + word (4*i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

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
  | step {s t : State} {es : List Observation} (i : Fin 15)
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

def before (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),(b+8,[.read (arg s) 8]),
   (b+12,[]),(b+16,[.read (record (ptr s) q+128) 8]),(b+20,[.write (record (ptr s) q+128) 8]),
   (b+24,[.write (record (ptr s) q+4) 4]),(b+28,[.read (ptr s+1584) 8]),(b+32,[]),
   (b+36,[.write (ptr s+1584) 8]),(b+40,[.write (frame s+16) 8]),(b+44,[]),(b+48,[])]

def afterCall (b : Word) (s : State) : List Observation :=
  [(b+52,[.read (frame s) 8,.read (frame s+8) 8]),(b+56,[])]

def middle (b : Word) (s : State) (q : Request) :=
  HeapFree.ARM64.path (b-25392) (ptr s) (frame s+16) q.heap

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ middle b s q ++ afterCall b s

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (before b s q) u ∧
    HeapFree.ARM64.CallBoundary (b-25392) u q.heap ∧
    ptr u = ptr s ∧ arg u = frame s+16 ∧ u.readReg64 .lr = b+52 ∧
    HeapFree.ARM64.Segment (b-25392) u (middle b s q) v ∧
    Segment b v (afterCall b s) t

def spills (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def zero32 (m : Memory) (p : Word) := m.write32 p 0
def cleared (s : State) (q : Request) := clear Memory.write64 zero32 (ptr s) q (spills s)
def counted (s : State) (q : Request) := debit Memory.write64 (ptr s) q (cleared s q)
def saved (s : State) (q : Request) := (counted s q).write64 (frame s+16) q.heap.offset
def result (s : State) (q : Request) :=
  reference Memory.write64 zero32 (fun m => m.write64 (frame s+16) q.heap.offset) (ptr s) q (spills s)

end Libp2p.ConnFree.ARM64
