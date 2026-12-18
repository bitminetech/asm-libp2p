import Requirements.StreamOpenX86_64Equal
import Requirements.DwRingX86_64Equal
import Requirements.ZeroX86_64Equal
import Requirements.StreamIndexX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.GossipPeerUpX86_64
import Requirements.GossipPeerUp
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GossipPeerUp.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
def frame (s : Cpu) := s.regs.rsp - 136
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 136
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a
def nested (s : Cpu) (x : Word) := Region (link s-1280) 1280 x
def edits (s : Cpu) (q : Request) (x : Word) :=
  Region (ptr s) q.extent x ∨ nested s x
def owned (s : Cpu) (q : Request) (x : Word) := scratch s x ∨ edits s q x
def inputs (s : Cpu) := write (write s.mem (frame s+32) (ptr s)) (frame s+40) (arg s)
def saved (s : Cpu) (q : Request) := write (inputs s) (frame s+48) (peer q)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 65, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rsi,8)
    | 6 => some (s.regs.rdi+1328,8)
    | 15 => some (s.regs.rsp+32,8)
    | 16 => some (s.regs.rsi+1176,8)
    | 23 => some (s.regs.rsp+64,8)
    | 27 => some (s.regs.rsp+32,8)
    | 28 => some (s.regs.rsp+48,8)
    | 30 => some (s.regs.r8+8,8)
    | 33 => some (s.regs.rdi+1296,8)
    | 41 => some (s.regs.rdi+1160,8)
    | 42 => some (s.regs.rdi+1208,8)
    | 50 => some (s.regs.rsp+104,8)
    | 53 => some (s.regs.rsp+32,8)
    | 57 => some (s.regs.rsp+32,8)
    | 58 => some (s.regs.rsp+48,8)
    | 60 => some (s.regs.rsp+112,8)
    | 64 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+32,8)
    | 2 => some (s.regs.rsp+40,8)
    | 8 => some (s.regs.rsp+48,8)
    | 11 => some (s.regs.r8+168,8)
    | 12 => some (s.regs.r8+176,8)
    | 14 => some (s.regs.rsp-8,8)
    | 19 => some (s.regs.rsp+72,8)
    | 21 => some (s.regs.rsp+80,8)
    | 22 => some (s.regs.rsp+88,8)
    | 26 => some (s.regs.rsp-8,8)
    | 35 => some (s.regs.rsp+64,8)
    | 37 => some (s.regs.rsp+72,8)
    | 39 => some (s.regs.rsp+80,8)
    | 40 => some (s.regs.rsp+88,8)
    | 46 => some (s.regs.rsp+96,8)
    | 49 => some (s.regs.rsp-8,8)
    | 56 => some (s.regs.rsp-8,8)
    | 61 => some (s.regs.r8+80,8)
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
    | 3 => some (arg s,8)
    | 6 => some (ptr s+1328,8)
    | 15 => some (frame s+32,8)
    | 16 => some (ptr s+1176,8)
    | 23 => some (frame s+64,8)
    | 27 => some (frame s+32,8)
    | 28 => some (frame s+48,8)
    | 30 => some (ptr s+peer q+8,8)
    | 33 => some (ptr s+1296,8)
    | 41 => some (ptr s+1160,8)
    | 42 => some (ptr s+1208,8)
    | 50 => some (frame s+104,8)
    | 53 => some (frame s+32,8)
    | 57 => some (frame s+32,8)
    | 58 => some (frame s+48,8)
    | 60 => some (frame s+112,8)
    | 64 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s+32,8)
    | 2 => some (frame s+40,8)
    | 8 => some (frame s+48,8)
    | 11 => some (ptr s+peer q+168,8)
    | 12 => some (ptr s+peer q+176,8)
    | 14 => some (link s,8)
    | 19 => some (frame s+72,8)
    | 21 => some (frame s+80,8)
    | 22 => some (frame s+88,8)
    | 26 => some (link s,8)
    | 35 => some (frame s+64,8)
    | 37 => some (frame s+72,8)
    | 39 => some (frame s+80,8)
    | 40 => some (frame s+88,8)
    | 46 => some (frame s+96,8)
    | 49 => some (link s,8)
    | 56 => some (link s,8)
    | 61 => some (ptr s+peer q+80,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def savePath : List (Fin 65) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def preparePath : List (Fin 65) := [15,16,17,18,19,20,21,22,23,24,25,26]
def planPath : List (Fin 65) := [27,28,29,30,31,32,33,34,35]
def submitPath : List (Fin 65) := [36,37,38,39,40,41,42,43,44,45,46,47,48,49]
def inspectPath : List (Fin 65) := [50,51,52]
def resolvePath : List (Fin 65) := [53,54,55,56]
def publishPath : List (Fin 65) := [57,58,59,60,61]
def finishPath : List (Fin 65) := [62,63,64]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 65)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.GossipPeerUp.X86_64
