import Requirements.HeapFreeX86_64Equal
import Requirements.StreamResetX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.StreamFreeX86_64
import Requirements.StreamFree
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.StreamFree.X86_64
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
  scratch s a ∨ Region (ptr s) q.extent a ∨ Region (link s-32) 32 a
def saved (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 69, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rsp,8)
    | 5 => some (s.regs.rsp+8,8)
    | 8 => some (s.regs.rsp,8)
    | 9 => some (s.regs.rsp+8,8)
    | 12 => some (s.regs.rsp,8)
    | 13 => some (s.regs.rsp+8,8)
    | 14 => some (s.regs.rsi,8)
    | 16 => some (s.regs.rsi+64,8)
    | 18 => some (s.regs.rsi+72,8)
    | 20 => some (s.regs.rsi+80,8)
    | 22 => some (s.regs.rsi+88,8)
    | 24 => some (s.regs.rsi+40,8)
    | 26 => some (s.regs.rsi+96,8)
    | 28 => some (s.regs.rsi+48,8)
    | 32 => some (s.regs.rsi+104,8)
    | 34 => some (s.regs.rsi+32,8)
    | 36 => some (s.regs.rsi+112,8)
    | 39 => some (s.regs.rsi+24,8)
    | 41 => some (s.regs.rsi+120,8)
    | 45 => some (s.regs.rsi+128,8)
    | 49 => some (s.regs.rsi+56,8)
    | 53 => some (s.regs.rsi+136,8)
    | 54 => some (s.regs.rsi+152,8)
    | 62 => some (s.regs.rsi+144,8)
    | 68 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 7 => some (s.regs.rsp-8,8)
    | 11 => some (s.regs.rsp-8,8)
    | 17 => some (s.regs.rdx+24,8)
    | 19 => some (s.regs.rdx+96,8)
    | 21 => some (s.regs.rdx+104,8)
    | 23 => some (s.regs.rdx,8)
    | 27 => some (s.regs.rdx,8)
    | 33 => some (s.regs.rdx,8)
    | 38 => some (s.regs.rdx+1528,8)
    | 44 => some (s.regs.rdx+1544,8)
    | 48 => some (s.regs.rdx+1464,8)
    | 60 => some (s.regs.rdx+80,8)
    | 61 => some (s.regs.rdx+72,8)
    | 65 => some (s.regs.rdx+88,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 69)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 69) : Observation :=
  let read := match i.val with
    | 4 => some (frame s,8)
    | 5 => some (frame s+8,8)
    | 8 => some (frame s,8)
    | 9 => some (frame s+8,8)
    | 12 => some (frame s,8)
    | 13 => some (frame s+8,8)
    | 14 => some (arg s,8)
    | 16 => some (arg s+64,8)
    | 18 => some (arg s+72,8)
    | 20 => some (arg s+80,8)
    | 22 => some (arg s+88,8)
    | 24 => some (arg s+40,8)
    | 26 => some (arg s+96,8)
    | 28 => some (arg s+48,8)
    | 32 => some (arg s+104,8)
    | 34 => some (arg s+32,8)
    | 36 => some (arg s+112,8)
    | 39 => some (arg s+24,8)
    | 41 => some (arg s+120,8)
    | 45 => some (arg s+128,8)
    | 49 => some (arg s+56,8)
    | 53 => some (arg s+136,8)
    | 54 => some (arg s+152,8)
    | 62 => some (arg s+144,8)
    | 68 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 3 => some (link s,8)
    | 7 => some (link s,8)
    | 11 => some (link s,8)
    | 17 => some (ptr s+slot q+24,8)
    | 19 => some (ptr s+slot q+96,8)
    | 21 => some (ptr s+slot q+104,8)
    | 23 => some (ptr s+slot q,8)
    | 27 => some (ptr s+word (left q),8)
    | 33 => some (ptr s+word (right q),8)
    | 38 => some (ptr s+word (conn q)+1528,8)
    | 44 => some (ptr s+word (conn q)+1544,8)
    | 48 => some (ptr s+word (conn q)+1464,8)
    | 60 => some (ptr s+word (gossip q)+80,8)
    | 61 => some (ptr s+word (gossip q)+72,8)
    | 65 => some (ptr s+word (gossip q)+88,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 69) := [0,1,2,3]
def rpcPath : List (Fin 69) := [4,5,6,7]
def propsPath : List (Fin 69) := [8,9,10,11]
def restorePath : List (Fin 69) := [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
def nextPath : List (Fin 69) := [31,32,33]
def ownerPath : List (Fin 69) := [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51]
def gossipPath : List (Fin 69) := [52,53,54,55,56,57,58,59,60,61,62,63,64,65]
def exitPath : List (Fin 69) := [66,67,68]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 69)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.StreamFree.X86_64
