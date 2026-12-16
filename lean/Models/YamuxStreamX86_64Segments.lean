import Requirements.StreamNewX86_64Equal
import Requirements.MuxRstX86_64Equal
import Requirements.MuxFindX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.YamuxStreamX86_64
import Requirements.YamuxStream
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.YamuxStream.X86_64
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
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a ∨ Region (link s-80) 80 a
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.stream.extent a ∨ Region (out s) 8 a
def pair (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def saved (s : Cpu) := write (pair s) (frame s+16) (out s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 65, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rsi,8)
    | 7 => some (s.regs.rcx+1520,8)
    | 9 => some (s.regs.rsi+8,8)
    | 11 => some (s.regs.rsi+16,8)
    | 15 => some (s.regs.rsp+16,8)
    | 16 => some (s.regs.rdx,8)
    | 17 => some (s.regs.rsp+40,8)
    | 23 => some (s.regs.rsp,8)
    | 29 => some (s.regs.rsp+48,8)
    | 30 => some (s.regs.rcx+8,8)
    | 31 => some (s.regs.rsp+32,8)
    | 34 => some (s.regs.rcx+1536,8)
    | 39 => some (s.regs.rsp,8)
    | 40 => some (s.regs.rsp+8,8)
    | 41 => some (s.regs.rsi,8)
    | 45 => some (s.regs.rsp+16,8)
    | 46 => some (s.regs.rdx,8)
    | 49 => some (s.regs.rsp,8)
    | 52 => some (s.regs.rsp+48,8)
    | 53 => some (s.regs.rsp+56,8)
    | 56 => some (s.regs.rsp+48,8)
    | 64 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp+16,8)
    | 6 => some (s.regs.rsp+48,8)
    | 8 => some (s.regs.rsp+24,8)
    | 10 => some (s.regs.rsp+32,8)
    | 12 => some (s.regs.rsp+40,8)
    | 14 => some (s.regs.rsp-8,8)
    | 22 => some (s.regs.rsp+40,8)
    | 25 => some (s.regs.rsp-8,8)
    | 38 => some (s.regs.rsp+56,8)
    | 42 => some (s.regs.rsp+24,8)
    | 44 => some (s.regs.rsp-8,8)
    | 51 => some (s.regs.rax+24,8)
    | 54 => some (s.regs.rcx+1536,8)
    | 59 => some (s.regs.rsp-8,8)
    | 61 => some (s.regs.rdx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 65)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 65) : Observation :=
  let read := match i.val with
    | 4 => some (arg s,8)
    | 7 => some (ptr s+conn q+1520,8)
    | 9 => some (arg s+8,8)
    | 11 => some (arg s+16,8)
    | 15 => some (frame s+16,8)
    | 16 => some (out s,8)
    | 17 => some (frame s+40,8)
    | 23 => some (frame s,8)
    | 29 => some (frame s+48,8)
    | 30 => some (ptr s+conn q+8,8)
    | 31 => some (frame s+32,8)
    | 34 => some (ptr s+conn q+1536,8)
    | 39 => some (frame s,8)
    | 40 => some (frame s+8,8)
    | 41 => some (arg s,8)
    | 45 => some (frame s+16,8)
    | 46 => some (out s,8)
    | 49 => some (frame s,8)
    | 52 => some (frame s+48,8)
    | 53 => some (frame s+56,8)
    | 56 => some (frame s+48,8)
    | 64 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 3 => some (frame s+16,8)
    | 6 => some (frame s+48,8)
    | 8 => some (frame s+24,8)
    | 10 => some (frame s+32,8)
    | 12 => some (frame s+40,8)
    | 14 => some (link s,8)
    | 22 => some (frame s+40,8)
    | 25 => some (link s,8)
    | 38 => some (frame s+56,8)
    | 42 => some (frame s+24,8)
    | 44 => some (link s,8)
    | 51 => some (ptr s+StreamNew.slot q.stream+24,8)
    | 54 => some (ptr s+conn q+1536,8)
    | 59 => some (link s,8)
    | 61 => some (out s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def firstPath : List (Fin 65) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def branchPath : List (Fin 65) := [15,16,17,18,19]
def checkPath : List (Fin 65) := [20,21]
def otherPath : List (Fin 65) := [22,23,24,25]
def resumeOtherPath : List (Fin 65) := [26]
def duplicatePath : List (Fin 65) := [27,28]
def parityPath : List (Fin 65) := [29,30,31,32,33]
def backlogPath : List (Fin 65) := [34,35,36]
def makePath : List (Fin 65) := [37,38,39,40,41,42,43,44]
def testNewPath : List (Fin 65) := [45,46,47,48]
def ackPath : List (Fin 65) := [49,50,51,52,53,54,55]
def resetPath : List (Fin 65) := [56,57,58,59]
def resumeResetPath : List (Fin 65) := [60]
def rejectPath : List (Fin 65) := [61]
def exitPath : List (Fin 65) := [62,63,64]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 65)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.YamuxStream.X86_64
