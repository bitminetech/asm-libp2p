import Models.ChunkTakeARM64
import Models.HeapFreeARM64Path
import Requirements.ChunkTake
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev dst (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.heap.extent
def transport (s : State) (q : Request) := Contains (dest (dst s) q) (count q).toNat
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ Contains (arg s+8) 8 a ∨ transport s q a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  callee : HeapFree.ARM64.HasImage (base-41552) s.mem
  codeExtent : base.toNat + 172 ≤ 2^64
  codeStart : 41552 ≤ base.toNat
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  request : s.mem.canRead (arg s) 8 = true
  sourceRead : ∀ j < (count q).toNat, s.mem.canRead (source (ptr s) q+word j) 1 = true
  dstWrite : ∀ j < (count q).toNat, s.mem.canWrite (dest (dst s) q+word j) 1 = true
  slotRead : s.mem.canRead (arg s+16) 8 = true
  shiftRead : s.mem.canRead (arg s+24) 8 = true
  limitRead : s.mem.canRead (arg s+8) 8 = true
  reportWrite : s.mem.canWrite (arg s+8) 8 = true
  rights : ∀ i, HeapFree.Slot q.heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 32 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  stack : ∀ i, i + 8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬Contains (arg s+8) 8 a
  outAlign : (dst s).toNat % 8 = 0
  outSpan : (dst s).toNat + q.shift + (count q).toNat ≤ 2^64
  sourceSpan : ∀ j < (count q).toNat, stateBytes s q (source (ptr s) q+word j)
  apart : ∀ a, transport s q a → ¬stateBytes s q a ∧ ¬localBytes s a ∧ ¬Contains ((arg s)+8) 8 a
  otherFields : ∀ a, owned s q a → ¬Contains ((arg s)+16) 8 a ∧ ¬Contains ((arg s)+24) 8 a
  separate : ∀ a, owned s q a → ¬Contains base 172 a ∧ ¬Contains (base-41552) 228 a ∧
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

def initial (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.read ((arg s)) 8]),
   (b+12,[]),
   (b+16,[.read (chunk (ptr s) q+8) 8]),
   (b+20,[.read (chunk (ptr s) q+16) 8]),
   (b+24,[]),
   (b+28,[.read ((arg s)+8) 8]),
   (b+32,[]),
   (b+36,[])]

def clamp (b : Word) : List Observation :=
  [(b+40,[])]

def prepareCopy (b : Word) (s : State) : List Observation :=
  [(b+44,[.read ((arg s)+24) 8]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[])]

def copyStep (b : Word) (src dst : Word) : List Observation :=
  [(b+64,[]),
   (b+68,[.read (src) 1]),
   (b+72,[.write (dst) 1]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[]),
   (b+88,[])]

def book (b : Word) : List Observation :=
  [(b+64,[])]

def commitHead (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+92,[.read ((arg s)+16) 8]),
   (b+96,[]),
   (b+100,[.read (stream (ptr s) q+104) 8]),
   (b+104,[]),
   (b+108,[]),
   (b+112,[.write ((arg s)+8) 8]),
   (b+116,[.write (chunk (ptr s) q+16) 8]),
   (b+120,[.write (stream (ptr s) q+104) 8]),
   (b+124,[]),
   (b+128,[])]

def partialHead (b : Word) : List Observation :=
  [(b+132,[]),
   (b+136,[])]

def removeHead (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+140,[.read (chunk (ptr s) q) 8]),
   (b+144,[.write (stream (ptr s) q+88) 8]),
   (b+148,[]),
   (b+152,[])]

def clearTail (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+156,[.write (stream (ptr s) q+96) 8])]

def releasePhase (b : Word) : List Observation :=
  [(b+160,[])]

def afterCall (b : Word) (s : State) : List Observation :=
  [(b+164,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+168,[])]

def before (b : Word) (s : State) (q : Request) :=
  initial b s q ++ (if remaining q < q.limit then [] else clamp b) ++ prepareCopy b s ++
  payloadTrace (copyStep b) (source (ptr s) q) (dest (dst s) q) (count q).toNat ++ book b ++
  commitHead b s q ++ (if ¬complete q then partialHead b else
    removeHead b s q ++ (if q.next = -1 then clearTail b s q else []) ++ releasePhase b)

def middle (b : Word) (s : State) (q : Request) :=
  HeapFree.ARM64.path (b-41552) (ptr s) (arg s) q.heap

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ (if ¬complete q then [] else middle b s q) ++ afterCall b s

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (before b s q) u ∧
    (if ¬complete q then v = u else
    HeapFree.ARM64.CallBoundary (b-41552) u q.heap ∧
    ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .lr = b+164 ∧
    HeapFree.ARM64.Segment (b-41552) u (middle b s q) v) ∧
    Segment b v (afterCall b s) t

def spills (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def copied (s : State) (q : Request) :=
  copy s.mem.read8 Memory.write8 (source (ptr s) q) (dest (dst s) q) (spills s) (count q).toNat
def updated (s : State) (q : Request) :=
  advance Memory.write64 (ptr s) (arg s) q (copied s q)
def saved (s : State) (q : Request) := detach Memory.write64 (ptr s) q (updated s q)
def result (s : State) (q : Request) :=
  reference s.mem.read8 Memory.write8 Memory.write64 id (ptr s) (arg s) (dst s) q (spills s)

end Libp2p.ChunkTake.ARM64
