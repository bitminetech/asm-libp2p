import Models.GSRpcARM64
import Models.HeapFreeARM64Path
import Requirements.GSRpc
import Models.GSAllocARM64Contract
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.GSRpc.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.heap.extent
def requestBytes (s : State) := Contains (arg s) 40
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ requestBytes s a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  callee : GSAlloc.ARM64.HasImage (base-1744) s.mem
  codeExtent : base.toNat + 208 ≤ 2^64
  codeStart : 1744 ≤ base.toNat
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  request : ∀ i, i % 8 = 0 → i+8 ≤ 40 → s.mem.canRead (arg s+word i) 8 = true ∧
    s.mem.canWrite (arg s+word i) 8 = true
  headerWrite : chunk q ≠ 0 → ∀ i < (header q).length, s.mem.canWrite (GSRpc.start (ptr s) q+word i) 1 = true
  rights : ∀ i, GSAlloc.Slot q.heap i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 40 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  stack : ∀ i, i + 8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬requestBytes s a
  separate : ∀ a, owned s q a → ¬Contains base 208 a ∧ ¬Contains (base-1744) 268 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 52, s.readReg64 .lr ≠ base + word (4 * i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 52)
      (pc : s.pc = b + BitVec.ofNat 64 (4 * i.val))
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

def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[.write (frame s+24) 8]),
   (b+16,[.read ((arg s)+16) 8]),
   (b+20,[])]

def innerRound (b : Word) : List Observation :=
  [(b+24,[]),
   (b+28,[]),
   (b+32,[])]

def saveBody (b : Word) (s : State) : List Observation :=
  [(b+36,[.write ((arg s)+32) 8]),
   (b+40,[])]

def outerRound (b : Word) : List Observation :=
  [(b+44,[]),
   (b+48,[]),
   (b+52,[])]

def reserve (b : Word) (s : State) : List Observation :=
  [(b+56,[.write ((arg s)+8) 8]),
   (b+60,[])]

def checkChunk (b : Word) (s : State) : List Observation :=
  [(b+64,[.read (frame s+24) 8]),
   (b+68,[.read ((arg s)) 8]),
   (b+72,[])]

def prepareWrite (b : Word) (s : State) : List Observation :=
  [(b+76,[.read (frame s+16) 8]),
   (b+80,[]),
   (b+84,[]),
   (b+88,[.read ((arg s)+32) 8])]

def outerMore (b : Word) (a : Word) : List Observation :=
  [(b+92,[]),
   (b+96,[]),
   (b+100,[]),
   (b+104,[.write (a) 1]),
   (b+108,[]),
   (b+112,[]),
   (b+116,[])]

def outerLast (b : Word) (a : Word) : List Observation :=
  [(b+92,[]),
   (b+96,[]),
   (b+120,[.write (a) 1]),
   (b+124,[])]

def innerMore (b : Word) (a : Word) : List Observation :=
  [(b+152,[]),
   (b+156,[]),
   (b+160,[]),
   (b+164,[.write (a) 1]),
   (b+168,[]),
   (b+172,[]),
   (b+176,[])]

def innerLast (b : Word) (a : Word) : List Observation :=
  [(b+152,[]),
   (b+156,[]),
   (b+180,[.write (a) 1]),
   (b+184,[])]

def writeKey (b : Word) (s : State) (a : Word) : List Observation :=
  [(b+128,[.read ((arg s)+24) 8]),
   (b+132,[]),
   (b+136,[]),
   (b+140,[.write (a) 1]),
   (b+144,[]),
   (b+148,[.read ((arg s)+16) 8])]

def finishBytes (b : Word) : List Observation :=
  [(b+188,[])]

def exitPhase (b : Word) (s : State) : List Observation :=
  [(b+192,[.write ((arg s)+8) 8]),
   (b+196,[]),
   (b+200,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+204,[])]

def origin (s : State) (q : Request) := start (ptr s) q
def keyAt (s : State) (q : Request) := origin s q + word (code (body q)).length

def before (b : Word) (s : State) (q : Request) :=
  initial b s ++ steps (innerRound b) (innerRound b) (code q.length).length ++ saveBody b s ++
  steps (outerRound b) (outerRound b) (code (body q)).length ++ reserve b s

def writePhase (b : Word) (s : State) (q : Request) :=
  prepareWrite b s ++ writes (outerMore b) (outerLast b) (origin s q) (code (body q)).length ++
    writeKey b s (keyAt s q) ++ writes (innerMore b) (innerLast b) (keyAt s q+1) (code q.length).length ++
    finishBytes b

def afterCall (b : Word) (s : State) (q : Request) :=
  checkChunk b s ++ (if chunk q = 0 then [] else writePhase b s q) ++ exitPhase b s

def middle (b : Word) (s : State) (q : Request) := GSAlloc.ARM64.events (b-1744) s q.heap

def events (b : Word) (s : State) (q : Request) := before b s q ++ middle b s q ++ afterCall b s q

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (before b s q) u ∧
    GSAlloc.ARM64.CallBoundary (b-1744) u q.heap ∧
    ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .lr = b+64 ∧
    GSAlloc.ARM64.Segment (b-1744) u (middle b s q) v ∧ Segment b v (afterCall b s q) t

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  (m.write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def saved (s : State) (q : Request) := prepare Memory.write64 (arg s) q (spills s)
def allocated (s : State) (q : Request) := GSAlloc.expected Memory.write64 (ptr s) (arg s) q.heap (saved s q)
def result (s : State) (q : Request) :=
  reference Memory.write64 Memory.write8 id (ptr s) (arg s) q (spills s)

end Libp2p.GSRpc.ARM64
