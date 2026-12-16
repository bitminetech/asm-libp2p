import Requirements.MsProtoPutARM64Equal
import Requirements.StreamQueueARM64Equal
import Models.StreamMsProtoARM64
import Requirements.StreamMsProto
namespace Libp2p.StreamMsProto.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev src (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 192#64
def saved (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def pair (s : State) (q : Request) :=
  ((saved s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (word q.stream)
def spill (s : State) (q : Request) :=
  ((pair s q).write64 (frame s+32) (word q.bytes.length)).write64 (frame s+40) 0
def encoded (s : State) (q : Request) :=
  MsProtoPut.referenceLayout Memory.write8 Memory.write64 (frame s+48) q.slice (spill s q)
def header (s : State) (q : Request) :=
  ((encoded s q).write64 (frame s+32) 0).write64 (frame s+40) (word q.frame.length)
def prepared (s : State) (q : Request) :=
  (header s q).write64 (frame s+48) (word q.stream)
def queueState (b : Word) (s : State) (q : Request) :=
  let t := ({s with sp := frame s, mem := prepared s q} : State)
  (((t.writeReg64 .x29 (frame s)).writeReg64 .lr (b+76)).writeReg64 .x1 (frame s+32)).writeReg64 .x2 (frame s+56)
def result (b : Word) (s : State) (q : Request) :=
  StreamQueue.ARM64.result (b+67936) (queueState b s q) q.queue
def localBytes (s : State) := Contains (frame s) 192
def owned (s : State) (q : Request) (x : Word) :=
  localBytes s x ∨ Contains (frame s-48) 48 x ∨ StreamQueue.Writes (ptr s) (frame s+32) q.queue x

def EncodeArgs (b : Word) (s t : State) (q : Request) :=
  t.pc = b-9760 ∧ t.status = .Running ∧ t.sp = frame s ∧ t.readReg64 .lr = b+48 ∧
  ptr t = frame s+32 ∧ arg t = ptr s+word q.entry+8 ∧ src t = frame s+48 ∧
  t.mem = spill s q ∧ t.mem.read64 (frame s+32) = word q.bytes.length ∧ t.mem.read64 (frame s+40) = 0
def QueueArgs (b : Word) (s t : State) (q : Request) :=
  t.pc = b+67936 ∧ t.status = .Running ∧ t.sp = frame s ∧ t.readReg64 .lr = b+76 ∧
  ptr t = ptr s ∧ arg t = frame s+32 ∧ src t = frame s+56 ∧ t.mem = prepared s q ∧
  t.mem.read64 (frame s+32) = 0 ∧ t.mem.read64 (frame s+40) = word q.frame.length ∧
  t.mem.read64 (frame s+48) = word q.stream ∧
  ∀ i (hi : i < q.frame.length), t.mem.read8 (frame s+56+word i) = q.frame[i]

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : b.toNat + 67936 + 152 ≤ 2^64
  lower : 9760 ≤ b.toNat
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  data : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  space : 240 ≤ s.sp.toNat
  stack : ∀ j < 24, s.mem.canRead (frame s+word (j*8)) 8 = true ∧ s.mem.canWrite (frame s+word (j*8)) 8 = true
  encode : ∀ t, EncodeArgs b s t q → MsProtoPut.ARM64.CallBoundary (b-9760) t q.slice
  queue : ∀ t, QueueArgs b s t q → StreamQueue.ARM64.CallBoundary (b+67936) t q.queue
  outside : ¬Contains b 84 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  apart : ∀ x, owned s q x → ¬Contains (s.readReg64 .lr) 4 x ∧ ¬Contains b 84 x
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 16 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  requestApart : StreamQueue.Clear (localBytes s) (arg s) 16
  entryApart : StreamQueue.Clear (localBytes s) (ptr s+word q.entry) 136
  savedApart : StreamQueue.Clear (StreamQueue.ARM64.owned (queueState b s q) q.queue) (frame s) 16
  requestR : s.mem.canRead (arg s) 8 = true
  entryR : s.mem.canRead (arg s+8) 8 = true
  countR : s.mem.canRead (ptr s+word q.entry) 8 = true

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
  | step {s t : State} {es : List Observation} (i : Fin 21)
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

end Libp2p.StreamMsProto.ARM64
