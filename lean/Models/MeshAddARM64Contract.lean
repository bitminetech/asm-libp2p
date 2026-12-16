import Models.MeshAddARM64
import Requirements.MeshAdd
import Requirements.GSSendGraftARM64Equal

namespace Libp2p.MeshAdd.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 16
def localBytes (s : State) := Contains (frame s) 16
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.graft.heap.extent
def requestBytes (s : State) := Contains (arg s) 64
def spills (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def nested (s : State) := {s with sp := frame s}
def edits (s : State) (q : Request) := GSSendGraft.ARM64.footprint (nested s) q.graft
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ edits s q a
def joined (s : State) (q : Request) :=
  joinMesh Memory.write64 (ptr s) (arg s) q (spills s)
def send (b : Word) (s : State) (r : GSSendGraft.Request) (m : Memory) :=
  let t := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+112)).setMem m
  GSSendGraft.ARM64.result (b-9984) t r
def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64 (send b s) (ptr s) (arg s) q (spills s)

def fields (s : State) (q : Request) (a : Word) :=
  a = (arg s) ∨
  a = (arg s)+8 ∨
  a = (arg s)+16 ∨
  a = (ptr s)+1352 ∨
  a = (ptr s)+1360 ∨
  a = (ptr s)+1328 ∨
  a = (ptr s)+1344 ∨
  a = cell (ptr s) q ∨
  a = topicSlot (ptr s) q+288
def changes (s : State) (q : Request) (a : Word) :=
  a = cell (ptr s) q ∨
  a = cell (ptr s) q+8 ∨
  a = topicSlot (ptr s) q+288 ∨
  a = (arg s)+40 ∨
  a = (arg s)+48

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : 9984 ≤ b.toNat ∧ b.toNat + 120 ≤ 2^64
  valid : Valid q
  stateSpan : (ptr s).toNat + q.graft.heap.extent ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 64 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  inputs : Inputs s.mem.read64 (ptr s) (arg s) q
  read : ∀ a, fields s q a → s.mem.canRead a 8 = true
  write : ∀ a, changes s q a → s.mem.canWrite a 8 = true
  data : ∀ a, fields s q a ∨ changes s q a → ∀ x, Contains a 8 x → stateBytes s q x ∨ requestBytes s x
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 80 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 16 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 120 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  disjoint : ∀ a, localBytes s a → ¬edits s q a
  outside : ¬Contains b 120 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  graft : ∀ t : State, t.pc = b-9984 → t.status = .Running → t.sp = frame s →
    t.readReg64 .lr = b+112 → t.readReg64 .x29 = frame s → ptr t = ptr s → arg t = arg s →
    t.mem = joined s q → ambient t = ambient (nested s) →
    GSSendGraft.ARM64.CallBoundary (b-9984) t q.graft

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
  | step {s t : State} {es : List Observation} (i : Fin 30)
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
   (b+8,[.read ((arg s)) 8]),
   (b+12,[.read ((arg s)+8) 8]),
   (b+16,[.read ((arg s)+16) 8]),
   (b+20,[.read ((ptr s)+1352) 8]),
   (b+24,[]),
   (b+28,[.read ((ptr s)+1360) 8]),
   (b+32,[]),
   (b+36,[]),
   (b+40,[]),
   (b+44,[.read ((ptr s)+1328) 8]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[.read ((ptr s)+1344) 8]),
   (b+60,[]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[.read (cell (ptr s) q) 8]),
   (b+76,[]),
   (b+80,[.read (topicSlot (ptr s) q+288) 8]),
   (b+84,[]),
   (b+88,[.write (cell (ptr s) q) 8]),
   (b+92,[.write (cell (ptr s) q+8) 8]),
   (b+96,[.write (topicSlot (ptr s) q+288) 8]),
   (b+100,[.write ((arg s)+40) 8]),
   (b+104,[.write ((arg s)+48) 8]),
   (b+108,[])]
def epilogue (b : Word) (s : State) : List Observation :=
  [(b+112,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+116,[])]
def events (b : Word) (s : State) (q : Request) :=
  initial b s q ++ GSSendGraft.ARM64.events (b-9984) (nested s) q.graft ++ epilogue b s
def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (initial b s q) u ∧
    GSSendGraft.ARM64.Run (b-9984) u v q.graft ∧
    GSSendGraft.ARM64.events (b-9984) u q.graft =
      GSSendGraft.ARM64.events (b-9984) (nested s) q.graft ∧
    Segment b v (epilogue b s) t

end Libp2p.MeshAdd.ARM64
