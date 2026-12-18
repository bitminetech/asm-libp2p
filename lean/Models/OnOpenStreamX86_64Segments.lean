import Requirements.StreamOpenX86_64Equal
import Requirements.ActionReserveX86_64Equal
import Requirements.CopyX86_64Equal
import Requirements.PeerX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.OnOpenStreamX86_64
import Requirements.OnOpenStream
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.OnOpenStream.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
def frame (s : Cpu) := s.regs.rsp - 152
def link (s : Cpu) := frame s-8
def localBytes (s : Cpu) := Region (frame s) 152
def scratch (s : Cpu) (a : Val) := localBytes s a ∨ Region (link s) 8 a
def nested (s : Cpu) (x : Word) := Region (link s-1280) 1280 x
def edits (s : Cpu) (q : Request) (x : Word) :=
  Region (ptr s) q.extent x ∨ Region (out s) q.capacity x ∨ nested s x
def owned (s : Cpu) (q : Request) (x : Word) := scratch s x ∨ edits s q x
def inputs (s : Cpu) := write (write s.mem (frame s+32) (ptr s)) (frame s+40) (arg s)
def spilled (s : Cpu) := write (inputs s) (frame s+48) (out s)
def saved (s : Cpu) := write (write (inputs s) (frame s+48) (out s)) (frame s+56) 6
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 93, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 9 => some (s.regs.rsp+88,8)
    | 12 => some (s.regs.rsp+32,8)
    | 14 => some (s.regs.r8+8,8)
    | 17 => some (s.regs.rdi+1296,8)
    | 21 => some (s.regs.r8,8)
    | 27 => some (s.regs.rsp+40,8)
    | 28 => some (s.regs.rsi+32,8)
    | 36 => some (s.regs.rsp+72,8)
    | 39 => some (s.regs.rsp+32,8)
    | 41 => some (s.regs.rsp+40,8)
    | 43 => some (s.regs.rsp+96,8)
    | 52 => some (s.regs.rsp+64,8)
    | 56 => some (s.regs.rsp+40,8)
    | 57 => some (s.regs.rsi+24,8)
    | 59 => some (s.regs.rsp+72,8)
    | 61 => some (s.regs.rsp+80,8)
    | 63 => some (s.regs.rsp+32,8)
    | 67 => some (s.regs.rsp+128,8)
    | 74 => some (s.regs.rsp+48,8)
    | 79 => some (s.regs.rsp+48,8)
    | 80 => some (s.regs.r8+8,8)
    | 81 => some (s.regs.r8+16,8)
    | 85 => some (s.regs.rsp+40,8)
    | 86 => some (s.regs.rsi+24,8)
    | 88 => some (s.regs.rsp+56,8)
    | 92 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+32,8)
    | 2 => some (s.regs.rsp+40,8)
    | 3 => some (s.regs.rsp+48,8)
    | 5 => some (s.regs.rsp+56,8)
    | 8 => some (s.regs.rsp-8,8)
    | 19 => some (s.regs.rsp+64,8)
    | 26 => some (s.regs.rsp+56,8)
    | 29 => some (s.regs.rsp+80,8)
    | 32 => some (s.regs.rsp+96,8)
    | 35 => some (s.regs.rsp-8,8)
    | 44 => some (s.regs.rsp+104,8)
    | 45 => some (s.regs.rsp+128,8)
    | 47 => some (s.regs.rsp+88,8)
    | 48 => some (s.regs.rsp+112,8)
    | 49 => some (s.regs.rsp+120,8)
    | 51 => some (s.regs.rsp-8,8)
    | 53 => some (s.regs.rsp+88,8)
    | 55 => some (s.regs.rsp+96,8)
    | 58 => some (s.regs.rsp+104,8)
    | 60 => some (s.regs.rsp+112,8)
    | 62 => some (s.regs.rsp+120,8)
    | 66 => some (s.regs.rsp-8,8)
    | 71 => some (s.regs.rsp+88,8)
    | 73 => some (s.regs.rsp+96,8)
    | 76 => some (s.regs.rsp-8,8)
    | 87 => some (s.regs.r8+16,8)
    | 89 => some (s.regs.r8+24,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 93)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 93) : Observation :=
  let read := match i.val with
    | 9 => some (frame s+88,8)
    | 12 => some (frame s+32,8)
    | 14 => some (ptr s+peer q+8,8)
    | 17 => some (ptr s+1296,8)
    | 21 => some (ptr s+conn q,8)
    | 27 => some (frame s+40,8)
    | 28 => some (arg s+32,8)
    | 36 => some (frame s+72,8)
    | 39 => some (frame s+32,8)
    | 41 => some (frame s+40,8)
    | 43 => some (frame s+96,8)
    | 52 => some (frame s+64,8)
    | 56 => some (frame s+40,8)
    | 57 => some (arg s+24,8)
    | 59 => some (frame s+72,8)
    | 61 => some (frame s+80,8)
    | 63 => some (frame s+32,8)
    | 67 => some (frame s+128,8)
    | 74 => some (frame s+48,8)
    | 79 => some (frame s+48,8)
    | 80 => some (out s+8,8)
    | 81 => some (out s+16,8)
    | 85 => some (frame s+40,8)
    | 86 => some (arg s+24,8)
    | 88 => some (frame s+56,8)
    | 92 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s+32,8)
    | 2 => some (frame s+40,8)
    | 3 => some (frame s+48,8)
    | 5 => some (frame s+56,8)
    | 8 => some (link s,8)
    | 19 => some (frame s+64,8)
    | 26 => some (frame s+56,8)
    | 29 => some (frame s+80,8)
    | 32 => some (frame s+96,8)
    | 35 => some (link s,8)
    | 44 => some (frame s+104,8)
    | 45 => some (frame s+128,8)
    | 47 => some (frame s+88,8)
    | 48 => some (frame s+112,8)
    | 49 => some (frame s+120,8)
    | 51 => some (link s,8)
    | 53 => some (frame s+88,8)
    | 55 => some (frame s+96,8)
    | 58 => some (frame s+104,8)
    | 60 => some (frame s+112,8)
    | 62 => some (frame s+120,8)
    | 66 => some (link s,8)
    | 71 => some (frame s+88,8)
    | 73 => some (frame s+96,8)
    | 76 => some (link s,8)
    | 87 => some (ShellEvent.dest (out s) (action q)+16,8)
    | 89 => some (ShellEvent.dest (out s) (action q)+24,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def savePath : List (Fin 93) := [0,1,2,3,4,5,6,7,8]
def checkPath : List (Fin 93) := [9,10,11]
def inspectPath : List (Fin 93) := [12,13,14,15,16,17,18,19,20,21,22,23,24]
def preparePath : List (Fin 93) := [25,26,27,28,29,30,31,32,33,34,35]
def reservePath : List (Fin 93) := [36,37,38]
def prepareCopyPath : List (Fin 93) := [39,40,41,42,43,44,45,46,47,48,49,50,51]
def submitPath : List (Fin 93) := [52,53,54,55,56,57,58,59,60,61,62,63,64,65,66]
def inspectOpenPath : List (Fin 93) := [67,68,69]
def requestPath : List (Fin 93) := [70,71,72,73,74,75,76]
def checkRoomPath : List (Fin 93) := [77,78]
def reportPath : List (Fin 93) := [79,80,81,82,83,84,85,86,87,88,89]
def finishPath : List (Fin 93) := [90,91,92]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 93)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.OnOpenStream.X86_64
