import Requirements.ConnNewX86_64Equal
import Requirements.ConnFreeX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.OnDialX86_64
import Requirements.OnDial
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnDial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
abbrev clock (s : Cpu) := s.regs.rcx
def frame (s : Cpu) := s.regs.rsp - 72
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 72
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a ∨ Region (link s-80) 80 a
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.allocation.heap.extent a ∨ Region (out s) q.size a
def saved (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 90, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rcx,8)
    | 5 => some (s.regs.rsi+112,8)
    | 13 => some (s.regs.rsp,8)
    | 14 => some (s.regs.rsp+8,8)
    | 15 => some (s.regs.rsp+16,8)
    | 16 => some (s.regs.rsp+48,8)
    | 17 => some (s.regs.rdx+16,8)
    | 19 => some (s.regs.rdx,8)
    | 22 => some (s.regs.rsi+16,8)
    | 36 => some (s.regs.rsi+24,8)
    | 38 => some (s.regs.rsi+32,8)
    | 40 => some (s.regs.rsi+40,8)
    | 42 => some (s.regs.rsi+48,8)
    | 44 => some (s.regs.rsi+56,8)
    | 52 => some (s.regs.rsi+112,8)
    | 56 => some (s.regs.rsi+120,8)
    | 59 => some (s.regs.rcx,8)
    | 62 => some (s.regs.rsp+48,8)
    | 63 => some (s.regs.rdi+1296,8)
    | 73 => some (s.regs.rsp+8,8)
    | 74 => some (s.regs.rsi+24,8)
    | 76 => some (s.regs.rsi+32,8)
    | 78 => some (s.regs.rsi+40,8)
    | 80 => some (s.regs.rsi+48,8)
    | 89 => some (s.regs.rsp,8)
    | 49 => some (s.regs.rsi+s.regs.rax+64,1)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp+16,8)
    | 8 => some (s.regs.rsp+32,8)
    | 9 => some (s.regs.rsp+40,8)
    | 12 => some (s.regs.rsp-8,8)
    | 27 => some (s.regs.r9,8)
    | 28 => some (s.regs.r9+8,8)
    | 29 => some (s.regs.r9+16,8)
    | 30 => some (s.regs.r9+24,8)
    | 32 => some (s.regs.rdx+16,8)
    | 35 => some (s.regs.rcx+24,8)
    | 37 => some (s.regs.rcx+32,8)
    | 39 => some (s.regs.rcx+40,8)
    | 41 => some (s.regs.rcx+48,8)
    | 43 => some (s.regs.rcx+56,8)
    | 45 => some (s.regs.rcx+72,8)
    | 55 => some (s.regs.rcx+8,8)
    | 57 => some (s.regs.rcx+1672,8)
    | 70 => some (s.regs.r9,8)
    | 71 => some (s.regs.r9+8,8)
    | 72 => some (s.regs.r9+16,8)
    | 75 => some (s.regs.r9+24,8)
    | 77 => some (s.regs.r9+32,8)
    | 79 => some (s.regs.r9+40,8)
    | 81 => some (s.regs.r9+48,8)
    | 83 => some (s.regs.rdx+16,8)
    | 86 => some (s.regs.rsp-8,8)
    | 50 => some (s.regs.rcx+s.regs.rax+80,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 90)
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

def eventAt (b : Val) (s : Cpu) (q : Request) (index : Nat) (i : Fin 90) : Observation :=
  let read := match i.val with
    | 4 => some (clock s,8)
    | 5 => some (arg s+112,8)
    | 13 => some (frame s,8)
    | 14 => some (frame s+8,8)
    | 15 => some (frame s+16,8)
    | 16 => some (frame s+48,8)
    | 17 => some (out s+16,8)
    | 19 => some (out s,8)
    | 22 => some (arg s+16,8)
    | 36 => some (arg s+24,8)
    | 38 => some (arg s+32,8)
    | 40 => some (arg s+40,8)
    | 42 => some (arg s+48,8)
    | 44 => some (arg s+56,8)
    | 52 => some (arg s+112,8)
    | 56 => some (arg s+120,8)
    | 59 => some (row (ptr s) q,8)
    | 62 => some (frame s+48,8)
    | 63 => some (ptr s+1296,8)
    | 73 => some (frame s+8,8)
    | 74 => some (arg s+24,8)
    | 76 => some (arg s+32,8)
    | 78 => some (arg s+40,8)
    | 80 => some (arg s+48,8)
    | 89 => some (s.regs.rsp,8)
    | 49 => some (arg s+word index+64,1)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 3 => some (frame s+16,8)
    | 8 => some (frame s+32,8)
    | 9 => some (frame s+40,8)
    | 12 => some (link s,8)
    | 27 => some (cursor (out s) q,8)
    | 28 => some (cursor (out s) q+8,8)
    | 29 => some (cursor (out s) q+16,8)
    | 30 => some (cursor (out s) q+24,8)
    | 32 => some (out s+16,8)
    | 35 => some (row (ptr s) q+24,8)
    | 37 => some (row (ptr s) q+32,8)
    | 39 => some (row (ptr s) q+40,8)
    | 41 => some (row (ptr s) q+48,8)
    | 43 => some (row (ptr s) q+56,8)
    | 45 => some (row (ptr s) q+72,8)
    | 55 => some (row (ptr s) q+8,8)
    | 57 => some (row (ptr s) q+1672,8)
    | 70 => some (cursor (out s) q,8)
    | 71 => some (cursor (out s) q+8,8)
    | 72 => some (cursor (out s) q+16,8)
    | 75 => some (cursor (out s) q+24,8)
    | 77 => some (cursor (out s) q+32,8)
    | 79 => some (cursor (out s) q+40,8)
    | 81 => some (cursor (out s) q+48,8)
    | 83 => some (out s+16,8)
    | 86 => some (link s,8)
    | 50 => some (row (ptr s) q+word index+80,1)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 90) := [0,1,2,3,4,5,6,7,8,9,10,11,12]
def resumePath : List (Fin 90) := [13,14,15,16,17,18,19,20,21,22,23,24]
def smallPath : List (Fin 90) := [25,26]
def failurePath : List (Fin 90) := [27,28,29,30,31,32,33]
def copyPath : List (Fin 90) := [34,35,36,37,38,39,40,41,42,43,44,45]
def loopPath : List (Fin 90) := [46,47,48,49,50,51]
def checkPath : List (Fin 90) := [52,53,54]
def quicPath : List (Fin 90) := [55,56,57,58]
def tcpPath : List (Fin 90) := [59,60,61]
def dialPath : List (Fin 90) := [62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84]
def undoPath : List (Fin 90) := [85,86]
def exitPath : List (Fin 90) := [87,88,89]

def AtIndex (index : Nat) (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 90)) (u v : Cpu) :=
  Segment r b u (is.map (eventAt b s q index)) v

abbrev event (b : Word) (s : Cpu) (q : Request) := eventAt b s q 0
abbrev Part := AtIndex 0

end Libp2p.OnDial.X86_64
