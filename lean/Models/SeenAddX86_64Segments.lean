import Requirements.IdxAddX86_64Equal
import Requirements.SeenDropTailX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.SeenAddX86_64
import Requirements.SeenAdd
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.SeenAdd.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
def frame (s : Cpu) := s.regs.rsp - 40
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 40
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.extent a ∨ Region (out s) 8 a
def saved (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 58, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rdi+1536,8)
    | 5 => some (s.regs.rdi+1376,8)
    | 8 => some (s.regs.rdi+1368,8)
    | 10 => some (s.regs.rsi,8)
    | 13 => some (s.regs.rsp,8)
    | 14 => some (s.regs.rsp+8,8)
    | 15 => some (s.regs.rsi,8)
    | 18 => some (s.regs.rsp,8)
    | 19 => some (s.regs.rsp+8,8)
    | 20 => some (s.regs.rsp+16,8)
    | 21 => some (s.regs.rsi+24,8)
    | 24 => some (s.regs.rdi+1368,8)
    | 26 => some (s.regs.rsi+56,8)
    | 28 => some (s.regs.rsi+64,8)
    | 30 => some (s.regs.rsi+72,8)
    | 32 => some (s.regs.rsi+80,8)
    | 34 => some (s.regs.rsi+88,8)
    | 36 => some (s.regs.rsi+96,8)
    | 38 => some (s.regs.rsi+104,8)
    | 40 => some (s.regs.rsi+112,8)
    | 48 => some (s.regs.rdi+1376,8)
    | 52 => some (s.regs.rdi+1536,8)
    | 57 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp+16,8)
    | 12 => some (s.regs.rsp-8,8)
    | 17 => some (s.regs.rsp-8,8)
    | 22 => some (s.regs.rdx,8)
    | 27 => some (s.regs.r8,8)
    | 29 => some (s.regs.r8+8,8)
    | 31 => some (s.regs.r8+16,8)
    | 33 => some (s.regs.r8+24,8)
    | 35 => some (s.regs.r8+32,8)
    | 37 => some (s.regs.r8+40,8)
    | 39 => some (s.regs.r8+48,8)
    | 41 => some (s.regs.r8+64,8)
    | 43 => some (s.regs.r8+56,8)
    | 44 => some (s.regs.r8+72,8)
    | 45 => some (s.regs.r8+80,8)
    | 46 => some (s.regs.r8+88,8)
    | 51 => some (s.regs.rdi+1528,8)
    | 54 => some (s.regs.rdi+1536,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 58)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 58) : Observation :=
  let read := match i.val with
    | 4 => some (ptr s+1536,8)
    | 5 => some (ptr s+1376,8)
    | 8 => some (ptr s+1368,8)
    | 10 => some (arg s,8)
    | 13 => some (frame s,8)
    | 14 => some (frame s+8,8)
    | 15 => some (arg s,8)
    | 18 => some (frame s,8)
    | 19 => some (frame s+8,8)
    | 20 => some (frame s+16,8)
    | 21 => some (arg s+24,8)
    | 24 => some (ptr s+1368,8)
    | 26 => some (arg s+56,8)
    | 28 => some (arg s+64,8)
    | 30 => some (arg s+72,8)
    | 32 => some (arg s+80,8)
    | 34 => some (arg s+88,8)
    | 36 => some (arg s+96,8)
    | 38 => some (arg s+104,8)
    | 40 => some (arg s+112,8)
    | 48 => some (ptr s+1376,8)
    | 52 => some (ptr s+1536,8)
    | 57 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 3 => some (frame s+16,8)
    | 12 => some (link s,8)
    | 17 => some (link s,8)
    | 22 => some (out s,8)
    | 27 => some (row (ptr s) q,8)
    | 29 => some (row (ptr s) q+8,8)
    | 31 => some (row (ptr s) q+16,8)
    | 33 => some (row (ptr s) q+24,8)
    | 35 => some (row (ptr s) q+32,8)
    | 37 => some (row (ptr s) q+40,8)
    | 39 => some (row (ptr s) q+48,8)
    | 41 => some (row (ptr s) q+64,8)
    | 43 => some (row (ptr s) q+56,8)
    | 44 => some (row (ptr s) q+72,8)
    | 45 => some (row (ptr s) q+80,8)
    | 46 => some (row (ptr s) q+88,8)
    | 51 => some (ptr s+1528,8)
    | 54 => some (ptr s+1536,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 58) := [0,1,2,3,4,5,6]
def dropPath : List (Fin 58) := [7,8,9,10,11,12]
def indexPath : List (Fin 58) := [13,14,15,16,17]
def reloadPath : List (Fin 58) := [18,19,20,21,22,23,24,25]
def fillPath : List (Fin 58) := [26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49]
def wrapPath : List (Fin 58) := [50]
def exitPath : List (Fin 58) := [51,52,53,54,55,56,57]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 58)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.SeenAdd.X86_64
