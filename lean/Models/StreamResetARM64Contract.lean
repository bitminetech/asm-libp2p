import Models.StreamResetARM64
import Models.HeapFreeARM64Path
import Requirements.StreamReset
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.StreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 48
def localBytes (s : State) := Contains (frame s) 48
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.heap.extent
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  callee : HeapFree.ARM64.HasImage (base-35472) s.mem
  codeExtent : base.toNat + 116 ≤ 2^64
  codeStart : 35472 ≤ base.toNat
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  request : s.mem.canRead (arg s) 8 = true
  requestSpan : (arg s).toNat + 8 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  rights : ∀ i, HeapFree.Slot q.heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 48 ≤ s.sp.toNat
  stack : ∀ i, i + 8 ≤ 48 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  separate : ∀ a, owned s q a → ¬Contains base 116 a ∧ ¬Contains (base-35472) 228 a ∧
    ¬Contains (arg s) 8 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 29, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 29)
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

def entry (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),(b+8,[.write (frame s+16) 8]),
   (b+12,[.read (arg s) 8]),(b+16,[]),(b+20,[.write (frame s+32) 8])]

def before (b : Word) (s : State) (q : Request) (h : Node) : List Observation :=
  [(b+24,[.read (record (ptr s) q+88) 8]),(b+28,[]),(b+32,[]),(b+36,[]),(b+40,[.read (ptr s+h.offset) 8]),
   (b+44,[.write (record (ptr s) q+88) 8]),(b+48,[.write (frame s+24) 8]),(b+52,[]),(b+56,[])]

def resume (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (frame s+16) 8]),(b+64,[.read (frame s+32) 8]),(b+68,[])]

def exitPath (b : Word) (s : State) (q : Request) : List Observation :=
  let a := record (ptr s) q
  [(b+24,[.read (a+88) 8]),(b+28,[]),(b+32,[]),(b+72,[.write (a+96) 8]),
   (b+76,[.write (a+104) 8]),(b+80,[.read (a+24) 8]),(b+84,[]),(b+88,[]),
   (b+92,[]),(b+96,[]),(b+100,[.write (a+24) 8]),(b+104,[]),
   (b+108,[.read (frame s) 8,.read (frame s+8) 8]),(b+112,[])]

def middle (b : Word) (s : State) (h : Node) :=
  HeapFree.ARM64.path (b-35472) (ptr s) (frame s+24) h

def visits (b : Word) (s : State) (q : Request) : List Node → List Observation
  | [] => exitPath b s q
  | h::xs => before b s q h ++ middle b s h ++ resume b s ++ visits b s q xs

def events (b : Word) (s : State) (q : Request) := entry b s ++ visits b s q q.nodes

def Loop (b : Word) (s : State) (q : Request) : List Node → State → State → Prop
  | [], m, t => Segment b m (exitPath b s q) t
  | h::xs, m, t => ∃ u v w, Segment b m (before b s q h) u ∧
    HeapFree.ARM64.CallBoundary (b-35472) u h ∧
    ptr u = ptr s ∧ arg u = frame s+24 ∧ u.readReg64 .lr = b+60 ∧
    HeapFree.ARM64.Segment (b-35472) u (middle b s h) v ∧
    Segment b v (resume b s) w ∧ Loop b s q xs w t

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u, Segment b s (entry b s) u ∧ Loop b s q q.nodes u t

def initialFrame (s : State) :=
  ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)).write64
    (frame s+16) (ptr s)
def spills (s : State) (q : Request) := (initialFrame s).write64 (frame s+32) (record (ptr s) q)
def marshal (s : State) (m : Memory) (off : Word) := m.write64 (frame s+24) off
def result (s : State) (q : Request) :=
  reference Memory.write64 (marshal s) (ptr s) q q.nodes (spills s q)

end Libp2p.StreamReset.ARM64
