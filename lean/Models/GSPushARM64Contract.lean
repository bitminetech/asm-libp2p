import Models.GSPushARM64
import Models.HeapFreeARM64Path
import Requirements.GSPush
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.GSPush.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.heap.extent
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ Contains (arg s+8) 8 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  callee : HeapFree.ARM64.HasImage (base-51552) s.mem
  codeExtent : base.toNat + 172 ≤ 2^64
  codeStart : 51552 ≤ base.toNat
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  request : s.mem.canRead (arg s) 8 = true
  peerRead : s.mem.canRead (arg s+8) 8 = true
  peerWrite : s.mem.canWrite (arg s+8) 8 = true
  rights : ∀ i, HeapFree.Slot q.heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 16 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  stack : ∀ i, i + 8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬Contains (arg s+8) 8 a
  separate : ∀ a, owned s q a → ¬Contains base 172 a ∧ ¬Contains (base-51552) 228 a ∧
    ¬Contains (arg s) 8 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 43, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 43)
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

def tagPhase (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.read ((arg s)+8) 8]),
   (b+12,[]),
   (b+16,[.read (record (ptr s) q) 8]),
   (b+20,[]),
   (b+24,[]),
   (b+28,[])]

def flagsPhase (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+32,[.read (record (ptr s) q+72) 8]),
   (b+36,[]),
   (b+40,[])]

def peerPhase (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+44,[.read (record (ptr s) q+80) 8]),
   (b+48,[]),
   (b+52,[])]

def sizePhase (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+56,[.read ((ptr s)+1312) 8]),
   (b+60,[]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[.read (stream (ptr s) q+104) 8]),
   (b+76,[.read ((ptr s)+720) 8]),
   (b+80,[]),
   (b+84,[])]

def chunkPhase (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+88,[.read ((arg s)) 8]),
   (b+92,[]),
   (b+96,[.read (chunk (ptr s) q+8) 8]),
   (b+100,[]),
   (b+104,[.read (stream (ptr s) q+96) 8]),
   (b+108,[]),
   (b+112,[])]

def emptyPhase (b : Word) : List Observation :=
  [(b+124,[])]

def fullPhase (b : Word) : List Observation :=
  [(b+116,[]),
   (b+120,[])]

def attachPhase (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+128,[.write (link (ptr s) q) 8]),
   (b+132,[.write (stream (ptr s) q+96) 8]),
   (b+136,[.write (stream (ptr s) q+104) 8]),
   (b+140,[]),
   (b+144,[.write ((arg s)+8) 8]),
   (b+148,[]),
   (b+152,[])]

def releasePhase (b : Word) (s : State) : List Observation :=
  [(b+156,[.write ((arg s)+8) 8]),
   (b+160,[])]

def afterCall (b : Word) (s : State) : List Observation :=
  [(b+164,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+168,[])]


def gates (b : Word) (s : State) (q : Request) :=
  tagPhase b s q ++
  if q.tag >>> 32 ≠ 1 then [] else
    flagsPhase b s q ++
    if q.flags &&& 2#64 = 0 then [] else
      peerPhase b s q ++ if q.outbound = -1 then [] else sizePhase b s q

def appendTrace (b : Word) (s : State) (q : Request) :=
  chunkPhase b s q ++ (if q.tail = -1 then emptyPhase b else fullPhase b) ++ attachPhase b s q

def before (b : Word) (s : State) (q : Request) :=
  gates b s q ++ if accept q then appendTrace b s q else releasePhase b s

def middle (b : Word) (s : State) (q : Request) :=
  HeapFree.ARM64.path (b-51552) (ptr s) (arg s) q.heap

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ (if accept q then [] else middle b s q) ++ afterCall b s

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (before b s q) u ∧
    (if accept q then v = u else
    HeapFree.ARM64.CallBoundary (b-51552) u q.heap ∧
    ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .lr = b+164 ∧
    HeapFree.ARM64.Segment (b-51552) u (middle b s q) v) ∧
    Segment b v (afterCall b s) t

def spills (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def saved (s : State) := (spills s).write64 (arg s+8) 0
def result (s : State) (q : Request) :=
  reference Memory.write64 id (ptr s) (arg s) q (spills s)

end Libp2p.GSPush.ARM64
