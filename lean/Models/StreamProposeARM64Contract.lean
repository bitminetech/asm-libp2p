import Requirements.GsProposalARM64Equal
import Requirements.StreamMsOutARM64Equal
import Requirements.StreamMsProtoARM64Equal
import Models.StreamProposeARM64
import Requirements.StreamPropose
namespace Libp2p.StreamPropose.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev src (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 64#64
def saved (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def pair (s : State) (q : Request) :=
  ((saved s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (word q.stream)
def localBytes (s : State) := Contains (frame s) 64
def spill (_b : Word) (s : State) (q : Request) := pair s q
def encoded (b : Word) (s : State) (q : Request) :=
  let v := GsProposal.proposal q.version
  ((spill b s q).write64 (frame s+40) v.1).write64 (frame s+40+8) v.2
def header (b : Word) (s : State) (q : Request) :=
  (encoded b s q).write64 (frame s+32) 15
def application (s : State) (q : Request) :=
  (pair s q).write64 (frame s+32) (word q.entry)
def gsState (b : Word) (s : State) (q : Request) :=
  let t := ({s with sp := frame s, mem := header b s q} : State)
  (((t.writeReg64 .x29 (frame s)).writeReg64 .lr (b+68)).writeReg64 .x1 (frame s+24)).writeReg64 .x2 (frame s+40)
def appState (b : Word) (s : State) (q : Request) :=
  let t := ({s with sp := frame s, mem := application s q} : State)
  ((t.writeReg64 .x29 (frame s)).writeReg64 .lr (b+96)).writeReg64 .x1 (frame s+24)
def result (b : Word) (s : State) (q : Request) :=
  if q.proposals = 0 then StreamMsOut.ARM64.result (b+448) (gsState b s q) q.gossip
  else StreamMsProto.ARM64.result (b+528) (appState b s q) q.app

def owned (s : State) (q : Request) (x : Word) :=
  localBytes s x ∨ if q.proposals = 0 then StreamMsOut.ARM64.owned (gsState 0 s q) q.gossip x
    else StreamMsProto.ARM64.owned (appState 0 s q) q.app x

def SelectArgs (b : Word) (s t : State) (q : Request) :=
  t.pc = b+928 ∧ t.status = .Running ∧ t.sp = frame s ∧ t.readReg64 .lr = b+44 ∧
  ptr t = ptr s+520 ∧ arg t = ptr s+word q.stream+304 ∧ src t = frame s+40 ∧ t.mem = spill b s q

def GossipArgs (b : Word) (s t : State) (q : Request) :=
  t.pc = b+448 ∧ t.status = .Running ∧ t.sp = frame s ∧ t.readReg64 .lr = b+68 ∧
  ptr t = ptr s ∧ arg t = frame s+24 ∧ src t = frame s+40 ∧ t.mem = (gsState b s q).mem

def AppArgs (b : Word) (s t : State) (q : Request) :=
  t.pc = b+528 ∧ t.status = .Running ∧ t.sp = frame s ∧ t.readReg64 .lr = b+96 ∧
  ptr t = ptr s ∧ arg t = frame s+24 ∧ t.mem = (appState b s q).mem

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : b.toNat + 928 + 104 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  data : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  space : 304 ≤ s.sp.toNat
  stack : ∀ j < 8, s.mem.canRead (frame s+word (j*8)) 8 = true ∧ s.mem.canWrite (frame s+word (j*8)) 8 = true
  select : q.proposals = 0 → ∀ t, SelectArgs b s t q → GsProposal.ARM64.Entry (b+928) t
  gossip : q.proposals = 0 → ∀ t, GossipArgs b s t q → StreamMsOut.ARM64.CallBoundary (b+448) t q.gossip
  app : q.proposals ≠ 0 → ∀ t, AppArgs b s t q → StreamMsProto.ARM64.CallBoundary (b+528) t q.app
  outside : ¬Contains b 104 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  apart : ∀ x, owned s q x → ¬Contains (s.readReg64 .lr) 4 x ∧ ¬Contains b 104 x
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 8 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  requestApart : StreamQueue.Clear (localBytes s) (arg s) 8
  stateApart : StreamQueue.Clear (localBytes s) (ptr s) q.heap.extent
  savedApart : ∀ i < 16, ¬(if q.proposals = 0 then StreamMsOut.ARM64.owned (gsState 0 s q) q.gossip
    else StreamMsProto.ARM64.owned (appState 0 s q) q.app) (frame s + word i)
  requestR : s.mem.canRead (arg s) 8 = true
  listR : s.mem.canRead (ptr s+word q.stream+288) 8 = true
  indexR : s.mem.canRead (ptr s+word q.stream+304) 8 = true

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
  | step {s t : State} {es : List Observation} (i : Fin 26)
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

end Libp2p.StreamPropose.ARM64
