import Requirements.TopicFindX86_64Equal
import Requirements.ScoreDeliveryX86_64Equal
import Requirements.ScoreInvalidX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.OnPartialScoreX86_64
import Requirements.OnPartialScore
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnPartialScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
def frame (s : Cpu) := s.regs.rsp - 72
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 72
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.key.extent a
def saved (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 36, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rsi+272,8)
    | 7 => some (s.regs.rdi+1336,8)
    | 10 => some (s.regs.rdi+1328,8)
    | 15 => some (s.regs.rax,8)
    | 20 => some (s.regs.rsp+32,8)
    | 23 => some (s.regs.rsp,8)
    | 24 => some (s.regs.rsp+8,8)
    | 25 => some (s.regs.rcx+280,8)
    | 35 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 17 => some (s.regs.rsp+24,8)
    | 19 => some (s.regs.rsp-8,8)
    | 26 => some (s.regs.rsp+40,8)
    | 30 => some (s.regs.rsp-8,8)
    | 32 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 36)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 36) : Observation :=
  let read := match i.val with
    | 3 => some (arg s+272,8)
    | 7 => some (ptr s+1336,8)
    | 10 => some (ptr s+1328,8)
    | 15 => some (peerAddr (ptr s) q,8)
    | 20 => some (frame s+32,8)
    | 23 => some (frame s,8)
    | 24 => some (frame s+8,8)
    | 25 => some (arg s+280,8)
    | 35 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 17 => some (frame s+24,8)
    | 19 => some (link s,8)
    | 26 => some (frame s+40,8)
    | 30 => some (link s,8)
    | 32 => some (link s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 36) := [0,1,2,3,4,5,6,7,8]
def checkPath : List (Fin 36) := [9,10,11,12,13,14,15,16]
def findPath : List (Fin 36) := [17,18,19]
def inspectPath : List (Fin 36) := [20,21,22]
def preparePath : List (Fin 36) := [23,24,25,26,27,28,29]
def deliverPath : List (Fin 36) := [30]
def resumePath : List (Fin 36) := [31]
def invalidPath : List (Fin 36) := [32]
def exitPath : List (Fin 36) := [33,34,35]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 36)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.OnPartialScore.X86_64
