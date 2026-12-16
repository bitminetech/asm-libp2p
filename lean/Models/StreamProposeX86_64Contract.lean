import Requirements.GsProposalX86_64Equal
import Requirements.StreamMsOutX86_64Equal
import Requirements.StreamMsProtoX86_64Equal
import Models.StreamProposeX86_64
import Requirements.StreamPropose
namespace Libp2p.StreamPropose.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
abbrev src (s : Cpu) := s.regs.rdx
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def frame (s : Cpu) := s.regs.rsp - 72#64
def slot (s : Cpu) := frame s - 8#64
def writeWord (m : Mem) (a v : Word) := m.writeSize .q a v
def pair (s : Cpu) (q : Request) :=
  (s.mem.writeSize .q (frame s+32) (ptr s)).writeSize .q (frame s+40) (word q.stream)
def localBytes (s : Cpu) := Region (slot s) 80
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 26, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def spill (b : Word) (s : Cpu) (q : Request) := (pair s q).writeSize .q (slot s) (b+56)
def encoded (b : Word) (s : Cpu) (q : Request) :=
  let v := GsProposal.proposal q.version
  ((spill b s q).writeSize .q (frame s+56) v.1).writeSize .q (frame s+56+8) v.2
def header (b : Word) (s : Cpu) (q : Request) :=
  (encoded b s q).writeSize .q (frame s+48) 15
def application (s : Cpu) (q : Request) :=
  (pair s q).writeSize .q (frame s+48) (word q.entry)
def gsState (b : Word) (s : Cpu) (q : Request) :=
  {s with regs := {s.regs with rsp := slot s, rsi := frame s+40, rdx := frame s+56}, mem := (header b s q).writeSize .q (slot s) (b+85)}
def appState (b : Word) (s : Cpu) (q : Request) :=
  {s with regs := {s.regs with rsp := slot s, rsi := frame s+40}, mem := (application s q).writeSize .q (slot s) (b+119)}
def result (b : Word) (s : Cpu) (q : Request) :=
  if q.proposals = 0 then StreamMsOut.X86_64.result (b-528) (gsState b s q) q.gossip
  else StreamMsProto.X86_64.result (b-400) (appState b s q) q.app

def owned (s : Cpu) (q : Request) (x : Word) :=
  localBytes s x ∨ if q.proposals = 0 then StreamMsOut.X86_64.owned (gsState 0 s q) q.gossip x
    else StreamMsProto.X86_64.owned (appState 0 s q) q.app x

def SelectArgs (b : Word) (s t : Cpu) (q : Request) :=
  t.rip = b-880 ∧ t.ms = none ∧ t.regs.rsp = slot s ∧ ret t = b+56 ∧
  ptr t = ptr s+520 ∧ arg t = ptr s+word q.stream+304 ∧ src t = frame s+56 ∧ t.mem = spill b s q

def GossipArgs (b : Word) (s t : Cpu) (q : Request) :=
  t.rip = b-528 ∧ t.ms = none ∧ t.regs.rsp = slot s ∧ ret t = b+85 ∧
  ptr t = ptr s ∧ arg t = frame s+40 ∧ src t = frame s+56 ∧ t.mem = (gsState b s q).mem

def AppArgs (b : Word) (s t : Cpu) (q : Request) :=
  t.rip = b-400 ∧ t.ms = none ∧ t.regs.rsp = slot s ∧ ret t = b+119 ∧
  ptr t = ptr s ∧ arg t = frame s+40 ∧ t.mem = (appState b s q).mem

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : ImageLoaded b s.mem
  code : CodeRights r b
  extent : b.toNat + 124 ≤ 2^64
  lower : 880 ≤ b.toNat
  entry : s.rip = b
  live : s.ms = none
  valid : Valid q
  data : Inputs (s.mem.readSize .q) (ptr s) (arg s) q
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  space : 368 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ j < 10, r.read (slot s+word (j*8)) 8 ∧ r.write (slot s+word (j*8)) 8
  select : q.proposals = 0 → ∀ t, SelectArgs b s t q → GsProposal.X86_64.Entry (b-880) t
  gossip : q.proposals = 0 → ∀ t, GossipArgs b s t q → StreamMsOut.X86_64.Boundary r (b-528) t q.gossip
  app : q.proposals ≠ 0 → ∀ t, AppArgs b s t q → StreamMsProto.X86_64.Boundary r (b-400) t q.app
  outside : ¬Region b 124 (ret s)
  readReturn : r.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  selectPC : canonical (b-880) = true
  gossipPC : canonical (b-528) = true
  appPC : canonical (b-400) = true
  branchPC : canonical (b+87) = true
  resumePC : canonical (b+119) = true
  apart : ∀ x, owned s q x → ¬Region s.regs.rsp 8 x ∧ ¬Region b 124 x ∧ ¬Region (ret s) 1 x
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 8 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  requestApart : StreamQueue.Clear (localBytes s) (arg s) 8
  stateApart : StreamQueue.Clear (localBytes s) (ptr s) q.heap.extent
  requestR : r.read (arg s) 8
  listR : r.read (ptr s+word q.stream+288) 8
  indexR : r.read (ptr s+word q.stream+304) 8

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi,8)
    | 5 => some (s.regs.rax+288,8)
    | 12 => some (s.regs.rsp+32,8)
    | 18 => some (s.regs.rax+304,8)
    | 25 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 2 => some (s.regs.rsp+32,8)
    | 3 => some (s.regs.rsp+40,8)
    | 13 | 21 => some (s.regs.rsp+48,8)
    | 11 | 16 | 23 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 26)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

end Libp2p.StreamPropose.X86_64
