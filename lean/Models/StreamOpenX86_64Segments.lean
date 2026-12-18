import Requirements.StreamNewX86_64Equal
import Requirements.StreamFreeX86_64Equal
import Requirements.StreamMsOutX86_64Equal
import Requirements.StreamProposeX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.StreamOpenX86_64
import Requirements.StreamOpen
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.StreamOpen.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
def frame (s : Cpu) := s.regs.rsp - 232
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 232
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a
def nested (s : Cpu) (x : Word) := Region (link s-1024) 1024 x
def edits (s : Cpu) (q : Request) (x : Word) :=
  Region (ptr s) q.extent x ∨ Region (out s) 8 x ∨ nested s x
def owned (s : Cpu) (q : Request) (x : Word) := scratch s x ∨ edits s q x
def inputs (s : Cpu) := write (write s.mem (frame s+32) (ptr s)) (frame s+40) (arg s)
def saved (s : Cpu) := write (inputs s) (frame s+48) (out s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 113, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rsi,8)
    | 7 => some (s.regs.rcx+8,8)
    | 11 => some (s.regs.rcx+1488,8)
    | 24 => some (s.regs.rsp+88,8)
    | 27 => some (s.regs.rsp+32,8)
    | 28 => some (s.regs.rsp+40,8)
    | 33 => some (s.regs.r8+8,8)
    | 35 => some (s.regs.r8+16,8)
    | 37 => some (s.regs.r8+24,8)
    | 39 => some (s.regs.r8+32,8)
    | 48 => some (s.regs.rsp+32,8)
    | 53 => some (s.regs.rsp+64,8)
    | 55 => some (s.regs.rsp+32,8)
    | 56 => some (s.regs.rsp+64,8)
    | 58 => some (s.regs.rsp+40,8)
    | 59 => some (s.regs.r8,8)
    | 64 => some (s.regs.rcx+288,8)
    | 69 => some (s.regs.r8+1520,8)
    | 71 => some (s.regs.r8+1528,8)
    | 73 => some (s.regs.r8+1544,8)
    | 75 => some (s.regs.r8+1464,8)
    | 77 => some (s.regs.rcx+24,8)
    | 79 => some (s.regs.rcx+96,8)
    | 81 => some (s.regs.rcx+104,8)
    | 83 => some (s.regs.rcx,8)
    | 87 => some (s.regs.rcx+112,8)
    | 94 => some (s.regs.rdi+1312,8)
    | 103 => some (s.regs.rsp+32,8)
    | 104 => some (s.regs.rsp+40,8)
    | 108 => some (s.regs.rsp+48,8)
    | 112 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+32,8)
    | 2 => some (s.regs.rsp+40,8)
    | 3 => some (s.regs.rsp+48,8)
    | 5 => some (s.regs.rsp+64,8)
    | 17 => some (s.regs.rcx+1488,8)
    | 18 => some (s.regs.rsp+72,8)
    | 20 => some (s.regs.rsp+80,8)
    | 23 => some (s.regs.rsp-8,8)
    | 29 => some (s.regs.rsp+64,8)
    | 32 => some (s.regs.rcx+24,8)
    | 34 => some (s.regs.rcx+352,8)
    | 36 => some (s.regs.rcx+48,8)
    | 38 => some (s.regs.rcx+288,8)
    | 40 => some (s.regs.rcx+296,8)
    | 42 => some (s.regs.rsp+72,8)
    | 45 => some (s.regs.rsp-8,8)
    | 50 => some (s.regs.rsp-8,8)
    | 60 => some (s.regs.rsp+96,8)
    | 62 => some (s.regs.rsp+72,8)
    | 63 => some (s.regs.rsp+120,8)
    | 65 => some (s.regs.rsp+80,8)
    | 67 => some (s.regs.rsp+104,8)
    | 70 => some (s.regs.rsp+88,8)
    | 72 => some (s.regs.rsp+176,8)
    | 74 => some (s.regs.rsp+184,8)
    | 76 => some (s.regs.rsp+192,8)
    | 78 => some (s.regs.rsp+128,8)
    | 80 => some (s.regs.rsp+136,8)
    | 82 => some (s.regs.rsp+144,8)
    | 86 => some (s.regs.rsp+152,8)
    | 88 => some (s.regs.rsp+160,8)
    | 90 => some (s.regs.rsp+168,8)
    | 99 => some (s.regs.rsp+112,8)
    | 101 => some (s.regs.rsp-8,8)
    | 106 => some (s.regs.rsp-8,8)
    | 109 => some (s.regs.rdx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 113)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 113) : Observation :=
  let read := match i.val with
    | 4 => some (arg s,8)
    | 7 => some (ptr s+conn q+8,8)
    | 11 => some (ptr s+conn q+1488,8)
    | 24 => some (frame s+88,8)
    | 27 => some (frame s+32,8)
    | 28 => some (frame s+40,8)
    | 33 => some (arg s+8,8)
    | 35 => some (arg s+16,8)
    | 37 => some (arg s+24,8)
    | 39 => some (arg s+32,8)
    | 48 => some (frame s+32,8)
    | 53 => some (frame s+64,8)
    | 55 => some (frame s+32,8)
    | 56 => some (frame s+64,8)
    | 58 => some (frame s+40,8)
    | 59 => some (arg s,8)
    | 64 => some (ptr s+slot q+288,8)
    | 69 => some (ptr s+conn q+1520,8)
    | 71 => some (ptr s+conn q+1528,8)
    | 73 => some (ptr s+conn q+1544,8)
    | 75 => some (ptr s+conn q+1464,8)
    | 77 => some (ptr s+slot q+24,8)
    | 79 => some (ptr s+slot q+96,8)
    | 81 => some (ptr s+slot q+104,8)
    | 83 => some (ptr s+slot q,8)
    | 87 => some (ptr s+slot q+112,8)
    | 94 => some (ptr s+1312,8)
    | 103 => some (frame s+32,8)
    | 104 => some (frame s+40,8)
    | 108 => some (frame s+48,8)
    | 112 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s+32,8)
    | 2 => some (frame s+40,8)
    | 3 => some (frame s+48,8)
    | 5 => some (frame s+64,8)
    | 17 => some (ptr s+conn q+1488,8)
    | 18 => some (frame s+72,8)
    | 20 => some (frame s+80,8)
    | 23 => some (link s,8)
    | 29 => some (frame s+64,8)
    | 32 => some (ptr s+slot q+24,8)
    | 34 => some (ptr s+slot q+352,8)
    | 36 => some (ptr s+slot q+48,8)
    | 38 => some (ptr s+slot q+288,8)
    | 40 => some (ptr s+slot q+296,8)
    | 42 => some (frame s+72,8)
    | 45 => some (link s,8)
    | 50 => some (link s,8)
    | 60 => some (frame s+96,8)
    | 62 => some (frame s+72,8)
    | 63 => some (frame s+120,8)
    | 65 => some (frame s+80,8)
    | 67 => some (frame s+104,8)
    | 70 => some (frame s+88,8)
    | 72 => some (frame s+176,8)
    | 74 => some (frame s+184,8)
    | 76 => some (frame s+192,8)
    | 78 => some (frame s+128,8)
    | 80 => some (frame s+136,8)
    | 82 => some (frame s+144,8)
    | 86 => some (frame s+152,8)
    | 88 => some (frame s+160,8)
    | 90 => some (frame s+168,8)
    | 99 => some (frame s+112,8)
    | 101 => some (link s,8)
    | 106 => some (link s,8)
    | 109 => some (out s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def savePath : List (Fin 113) := [0,1,2,3,4,5,6,7,8,9,10]
def muxPath : List (Fin 113) := [11,12,13,14]
def yamuxPath : List (Fin 113) := [15]
def bumpPath : List (Fin 113) := [16,17]
def allocatePath : List (Fin 113) := [18,19,20,21,22,23]
def inspectPath : List (Fin 113) := [24,25,26]
def configurePath : List (Fin 113) := [27,28,29,30,31,32]
def sendPath : List (Fin 113) := [33,34,35,36,37,38,39,40,41,42,43,44,45]
def checkHeaderPath : List (Fin 113) := [46,47]
def proposePath : List (Fin 113) := [48,49,50]
def checkProposalPath : List (Fin 113) := [51,52]
def successPath : List (Fin 113) := [53,54]
def cleanupPath : List (Fin 113) := [55,56,57,58,59,60,61,62,63,64,65,66,67]
def fieldsPath : List (Fin 113) := [68,69,70,71,72,73,74,75,76]
def linksPath : List (Fin 113) := [77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93]
def successorPath : List (Fin 113) := [94,95,96,97,98]
def retirePath : List (Fin 113) := [99,100,101]
def returnedPath : List (Fin 113) := [102]
def unusedPath : List (Fin 113) := [103,104,105,106]
def clearPath : List (Fin 113) := [107]
def finishPath : List (Fin 113) := [108,109,110,111,112]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 113)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.StreamOpen.X86_64
