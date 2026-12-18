import Requirements.GSSendIdsX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.GSIDontWantX86_64
import Requirements.GSIDontWant
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GSIDontWant.X86_64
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
def nested (s : Cpu) (x : Word) := Region (link s) 8 x ∨ Region (link s-32) 32 x ∨ Region (link s-32-32) 32 x
def edits (s : Cpu) (q : Request) (x : Word) :=
  Region (ptr s) q.size x ∨ Region (arg s+48) 196712 x ∨ nested s x
def owned (s : Cpu) (q : Request) (x : Word) := localBytes s x ∨ edits s q x
def saved (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 54, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rdi+1168,8)
    | 6 => some (s.regs.rsi,8)
    | 8 => some (s.regs.rdi+1336,8)
    | 9 => some (s.regs.rdi+1328,8)
    | 10 => some (s.regs.rsi+16,8)
    | 13 => some (s.regs.rsi+8,8)
    | 16 => some (s.regs.r9,8)
    | 20 => some (s.regs.r9+72,8)
    | 25 => some (s.regs.r9+80,8)
    | 27 => some (s.regs.rdi+s.regs.r8,8)
    | 34 => some (s.regs.rsi+32,8)
    | 42 => some (s.regs.rsp,8)
    | 43 => some (s.regs.rsp+8,8)
    | 44 => some (s.regs.rsp+16,8)
    | 45 => some (s.regs.rsp+24,8)
    | 46 => some (s.regs.rsp+32,8)
    | 47 => some (s.regs.rsi+24,8)
    | 53 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 36 => some (s.regs.rsp+16,8)
    | 37 => some (s.regs.rsp+24,8)
    | 38 => some (s.regs.rsp+32,8)
    | 40 => some (s.regs.rsi+40,8)
    | 41 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 54)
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

def event (b : Val) (s : Cpu) (a d : Word) (i : Fin 54) : Observation :=
  let read := match i.val with
    | 3 => some (ptr s+1168,8)
    | 6 => some (arg s,8)
    | 8 => some (ptr s+1336,8)
    | 9 => some (ptr s+1328,8)
    | 10 => some (arg s+16,8)
    | 13 => some (arg s+8,8)
    | 16 => some (ptr s+a,8)
    | 20 => some (ptr s+a+72,8)
    | 25 => some (ptr s+a+80,8)
    | 27 => some (ptr s+d,8)
    | 34 => some (arg s+32,8)
    | 42 => some (frame s,8)
    | 43 => some (frame s+8,8)
    | 44 => some (frame s+16,8)
    | 45 => some (frame s+24,8)
    | 46 => some (frame s+32,8)
    | 47 => some (arg s+24,8)
    | 53 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 36 => some (frame s+16,8)
    | 37 => some (frame s+24,8)
    | 38 => some (frame s+32,8)
    | 40 => some (arg s+48+40,8)
    | 41 => some (link s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 54) := [0,1,2,3,4,5]
def thresholdPath : List (Fin 54) := [6,7]
def beginScanPath : List (Fin 54) := [8,9,10]
def testPath : List (Fin 54) := [11,12]
def senderPath : List (Fin 54) := [13,14]
def tagPath : List (Fin 54) := [15,16,17,18,19]
def flagsPath : List (Fin 54) := [20,21,22,23,24]
def streamPath : List (Fin 54) := [25,26]
def memberPath : List (Fin 54) := [27,28,29,30,31]
def partialPath : List (Fin 54) := [32,33,34,35]
def sendPath : List (Fin 54) := [36,37,38,39,40,41]
def restorePath : List (Fin 54) := [42,43,44,45,46]
def advancePath : List (Fin 54) := [47,48,49,50]
def exitPath : List (Fin 54) := [51,52,53]

def Part (r : Rights) (b : Val) (s : Cpu) (a d : Word) (is : List (Fin 54)) (u v : Cpu) :=
  Segment r b u (is.map (event b s a d)) v

end Libp2p.GSIDontWant.X86_64
