import Requirements.IdxAddX86_64Equal
import Requirements.McDropTailX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.McPutX86_64
import Requirements.McPut
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.McPut.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def frame (s : Cpu) := s.regs.rsp - 24
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 24
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.extent a ∨ Region (link s-64) 64 a
def saved (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 57, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rdi+1552,8)
    | 4 => some (s.regs.rdi+1400,8)
    | 8 => some (s.regs.rsp,8)
    | 9 => some (s.regs.rsp+8,8)
    | 10 => some (s.regs.rsi,8)
    | 13 => some (s.regs.rsp,8)
    | 14 => some (s.regs.rsp+8,8)
    | 15 => some (s.regs.rsi+24,8)
    | 16 => some (s.regs.rsi+64,8)
    | 18 => some (s.regs.rsi+72,8)
    | 20 => some (s.regs.rsi+80,8)
    | 22 => some (s.regs.rsi+88,8)
    | 24 => some (s.regs.rsi+96,8)
    | 26 => some (s.regs.rsi+104,8)
    | 28 => some (s.regs.rsi+112,8)
    | 30 => some (s.regs.rsi+120,8)
    | 32 => some (s.regs.rsi+128,8)
    | 34 => some (s.regs.rsi+136,8)
    | 38 => some (s.regs.rsi+56,8)
    | 47 => some (s.regs.rdi+1400,8)
    | 51 => some (s.regs.rdi+1552,8)
    | 56 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 7 => some (s.regs.rsp-8,8)
    | 12 => some (s.regs.rsp-8,8)
    | 19 => some (s.regs.r8,8)
    | 21 => some (s.regs.r8+8,8)
    | 23 => some (s.regs.r8+16,8)
    | 25 => some (s.regs.r8+24,8)
    | 27 => some (s.regs.r8+32,8)
    | 29 => some (s.regs.r8+40,8)
    | 31 => some (s.regs.r8+48,8)
    | 33 => some (s.regs.r8+56,8)
    | 35 => some (s.regs.r8+64,8)
    | 37 => some (s.regs.r8+72,8)
    | 42 => some (s.regs.r8,8)
    | 50 => some (s.regs.rdi+1544,8)
    | 53 => some (s.regs.rdi+1552,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 57)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 57) : Observation :=
  let read := match i.val with
    | 3 => some (ptr s+1552,8)
    | 4 => some (ptr s+1400,8)
    | 8 => some (frame s,8)
    | 9 => some (frame s+8,8)
    | 10 => some (arg s,8)
    | 13 => some (frame s,8)
    | 14 => some (frame s+8,8)
    | 15 => some (arg s+24,8)
    | 16 => some (arg s+64,8)
    | 18 => some (arg s+72,8)
    | 20 => some (arg s+80,8)
    | 22 => some (arg s+88,8)
    | 24 => some (arg s+96,8)
    | 26 => some (arg s+104,8)
    | 28 => some (arg s+112,8)
    | 30 => some (arg s+120,8)
    | 32 => some (arg s+128,8)
    | 34 => some (arg s+136,8)
    | 38 => some (arg s+56,8)
    | 47 => some (ptr s+1400,8)
    | 51 => some (ptr s+1552,8)
    | 56 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 7 => some (link s,8)
    | 12 => some (link s,8)
    | 19 => some (row (ptr s) q,8)
    | 21 => some (row (ptr s) q+8,8)
    | 23 => some (row (ptr s) q+16,8)
    | 25 => some (row (ptr s) q+24,8)
    | 27 => some (row (ptr s) q+32,8)
    | 29 => some (row (ptr s) q+40,8)
    | 31 => some (row (ptr s) q+48,8)
    | 33 => some (row (ptr s) q+56,8)
    | 35 => some (row (ptr s) q+64,8)
    | 37 => some (row (ptr s) q+72,8)
    | 42 => some (cursor (ptr s) q 0,8)
    | 50 => some (ptr s+1544,8)
    | 53 => some (ptr s+1552,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 57) := [0,1,2,3,4,5]
def dropPath : List (Fin 57) := [6,7]
def indexPath : List (Fin 57) := [8,9,10,11,12]
def reloadPath : List (Fin 57) := [13,14,15,16,17]
def fillPath : List (Fin 57) := [18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41]
def loopPath : List (Fin 57) := [42,43,44,45]
def testPath : List (Fin 57) := [46,47,48]
def wrapPath : List (Fin 57) := [49]
def exitPath : List (Fin 57) := [50,51,52,53,54,55,56]

def loopTrace (b : Word) (s : Cpu) (q : Request) (n : Nat) : List Observation :=
  ⟨b+word 178,3,none,some (cursor (ptr s) q n,8)⟩ :: [43,44,45].map (event b s q)

def clearedTrace (b : Word) (s : Cpu) (q : Request) (count : Nat) :=
  (List.range count).flatMap (loopTrace b s q)

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 57)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.McPut.X86_64
