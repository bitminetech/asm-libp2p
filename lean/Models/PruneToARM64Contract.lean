import Requirements.BackoffSecsARM64Equal
import Models.PruneToARM64
import Requirements.PruneTo
import Requirements.GSSendPruneARM64Equal

namespace Libp2p.PruneTo.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg

def frame (s : State) := s.sp - 112
def localBytes (s : State) := Contains (frame s) 112
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.prune.heap.extent
def requestBytes (s : State) := Contains (arg s) 32
def spills (s : State) :=
  ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)).write64
    (frame s+16) (ptr s)
def nested (s : State) := ({s with sp := frame s} : State).writeReg64 .x1 (frame s+32)
def edits (s : State) (q : Request) := GSSendPrune.ARM64.footprint (nested s) q.prune
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ edits s q a
def joined (s : State) (q : Request) :=
  extendBackoff Memory.write64 (ptr s) (frame s) q (spills s)
def convert (s : State) (v : Word) (m : Memory) := m.write64 (frame s+96) v
def send (b : Word) (s : State) (r : GSSendPrune.Request) (m : Memory) :=
  let t := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+132)).setMem m
  GSSendPrune.ARM64.result (b-6832) t r
def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64 (convert s) (send b s) (ptr s) (frame s) q (spills s)
def fields (s : State) (q : Request) (a : Word) :=
  a = (arg s) ∨
  a = (arg s)+8 ∨
  a = (arg s)+16 ∨
  a = (ptr s)+1352 ∨
  a = (ptr s)+1360 ∨
  a = (ptr s)+1328 ∨
  a = (ptr s)+1344 ∨
  a = arg s+24 ∨ a = cell (ptr s) q+16
def changes (s : State) (q : Request) (a : Word) := a = cell (ptr s) q+16
structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : 6832 ≤ b.toNat ∧ b.toNat + 140 ≤ 2^64
  valid : Valid q
  stateSpan : (ptr s).toNat + q.prune.heap.extent ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 32 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  inputs : Inputs s.mem.read64 (ptr s) (arg s) q
  read : ∀ a, fields s q a → s.mem.canRead a 8 = true
  write : ∀ a, changes s q a → s.mem.canWrite a 8 = true
  data : ∀ a, fields s q a ∨ changes s q a → ∀ x, Contains a 8 x → stateBytes s q x ∨ requestBytes s x
  cellData : ∀ a, Contains (cell (ptr s) q+16) 8 a → stateBytes s q a
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 176 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 112 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 140 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  disjoint : ∀ a, localBytes s a → ¬stateBytes s q a ∧ ¬requestBytes s a
  reserved : ∀ a, Contains (frame s) 32 a → ¬edits s q a
  readonly : ∀ a, requestBytes s a → ¬owned s q a
  outside : ¬Contains b 140 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

  converter : ∀ t : State, t.pc = b-64 → t.status = .Running → t.sp = frame s →
    t.readReg64 .lr = b+120 → t.readReg64 .x29 = frame s → ptr t = frame s+24 → arg t = frame s+96 →
    t.mem = joined s q → ambient t = ambient (nested s) → BackoffSecs.ARM64.Entry (b-64) t
  prune : ∀ t : State, t.pc = b-6832 → t.status = .Running → t.sp = frame s →
    t.readReg64 .lr = b+132 → t.readReg64 .x29 = frame s → ptr t = ptr s → arg t = frame s+32 →
    t.mem = convert s (seconds q) (joined s q) → ambient t = ambient (nested s) →
    GSSendPrune.ARM64.CallBoundary (b-6832) t q.prune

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
  | step {s t : State} {es : List Observation} (i : Fin 35)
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


def initial (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[.read ((arg s)) 8]),
   (b+16,[.read ((arg s)+8) 8]),
   (b+20,[.read ((arg s)+16) 8]),
   (b+24,[.read ((ptr s)+1352) 8]),
   (b+28,[]),
   (b+32,[.read ((ptr s)+1360) 8]),
   (b+36,[]),
   (b+40,[]),
   (b+44,[]),
   (b+48,[.read ((ptr s)+1328) 8]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[.read ((ptr s)+1344) 8]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[.read (arg s+24) 8]),(b+76,[.read (cell (ptr s) q+16) 8]),
   (b+80,[]),(b+84,[]),(b+88,[]),(b+92,[.write (cell (ptr s) q+16) 8]),
   (b+96,[.write (frame s+72) 8]),(b+100,[.write (frame s+80) 8]),(b+104,[.write (frame s+24) 8]),
   (b+108,[]),(b+112,[]),(b+116,[])]
def middle (b : Word) (s : State) : List Observation :=
  [(b+120,[.read (frame s+16) 8]),(b+124,[]),(b+128,[])]
def epilogue (b : Word) (s : State) : List Observation :=
  [(b+132,[.read (frame s) 8,.read (frame s+8) 8]),(b+136,[])]
def conversion (b : Word) (s : State) :=
  (List.range 15).map (BackoffSecs.ARM64.traceAt (b-64) (frame s+24) (frame s+96))
def events (b : Word) (s : State) (q : Request) :=
  (initial b s q).map (Sum.inl (β:=BackoffSecs.ARM64.Access)) ++
    (conversion b s).map Sum.inr ++ (middle b s).map Sum.inl ++
    (GSSendPrune.ARM64.events (b-6832) (nested s) q.prune).map Sum.inl ++
    (epilogue b s).map Sum.inl

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v y z, Segment b s (initial b s q) u ∧
    BackoffSecs.ARM64.Run (b-64) u v ∧ BackoffSecs.ARM64.callTrace (b-64) u = conversion b s ∧
    Segment b v (middle b s) y ∧ GSSendPrune.ARM64.Run (b-6832) y z q.prune ∧
    GSSendPrune.ARM64.events (b-6832) y q.prune =
      GSSendPrune.ARM64.events (b-6832) (nested s) q.prune ∧
    Segment b z (epilogue b s) t

end Libp2p.PruneTo.ARM64
