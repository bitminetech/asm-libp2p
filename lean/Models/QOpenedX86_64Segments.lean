import Requirements.StreamX86_64Equal
import Requirements.StreamAbortX86_64Equal
import Requirements.QConnOfX86_64Equal
import Requirements.StreamNewX86_64Equal
import Requirements.QResetX86_64Equal
import Requirements.QStreamBindX86_64Equal
import Models.QOpenedX86_64
import Requirements.QOpened
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.QOpened.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rsi
abbrev arg (s : Cpu) := s.regs.rdi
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
def saved (s : Cpu) (q : Request) := write (spilled s) (frame s+56) q.wire
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 88, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 7 => some (s.regs.rsi+16,8)
    | 9 => some (s.regs.rsi+32,8)
    | 16 => some (s.regs.rsp+64,8)
    | 19 => some (s.regs.rsp+32,8)
    | 21 => some (s.regs.r8+16,8)
    | 24 => some (s.regs.r8+8,8)
    | 27 => some (s.regs.rdi+1296,8)
    | 30 => some (s.regs.r8+8,8)
    | 34 => some (s.regs.r8+1664,8)
    | 35 => some (s.regs.rsp+40,8)
    | 36 => some (s.regs.rsi+24,8)
    | 39 => some (s.regs.rsp+56,8)
    | 45 => some (s.regs.rsp+48,8)
    | 51 => some (s.regs.rsp+88,8)
    | 54 => some (s.regs.rsp+32,8)
    | 56 => some (s.regs.r8,8)
    | 60 => some (s.regs.rsp+56,8)
    | 69 => some (s.regs.rsp+64,8)
    | 73 => some (s.regs.rsp+56,8)
    | 76 => some (s.regs.rsp+32,8)
    | 77 => some (s.regs.rdi+1504,8)
    | 82 => some (s.regs.rsp+32,8)
    | 87 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 4 => some (s.regs.rsp+32,8)
    | 5 => some (s.regs.rsp+40,8)
    | 6 => some (s.regs.rsp+48,8)
    | 8 => some (s.regs.rsp+56,8)
    | 12 => some (s.regs.rsp+72,8)
    | 15 => some (s.regs.rsp-8,8)
    | 43 => some (s.regs.rsp+80,8)
    | 46 => some (s.regs.rsp-8,8)
    | 50 => some (s.regs.rsp-8,8)
    | 63 => some (s.regs.rsp+96,8)
    | 65 => some (s.regs.rsp+104,8)
    | 68 => some (s.regs.rsp-8,8)
    | 80 => some (s.regs.rsp-8,8)
    | 84 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 88)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 88) : Observation :=
  let read := match i.val with
    | 7 => some (arg s+16,8)
    | 9 => some (arg s+32,8)
    | 16 => some (frame s+64,8)
    | 19 => some (frame s+32,8)
    | 21 => some (ptr s+localSlot q+16,8)
    | 24 => some (ptr s+localSlot q+8,8)
    | 27 => some (ptr s+1296,8)
    | 30 => some (ptr s+ownerOffset q+8,8)
    | 34 => some (ptr s+ownerOffset q+1664,8)
    | 35 => some (frame s+40,8)
    | 36 => some (arg s+24,8)
    | 39 => some (frame s+56,8)
    | 45 => some (frame s+48,8)
    | 51 => some (frame s+88,8)
    | 54 => some (frame s+32,8)
    | 56 => some (ptr s+inbound q,8)
    | 60 => some (frame s+56,8)
    | 69 => some (frame s+64,8)
    | 73 => some (frame s+56,8)
    | 76 => some (frame s+32,8)
    | 77 => some (ptr s+1504,8)
    | 82 => some (frame s+32,8)
    | 87 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 4 => some (frame s+32,8)
    | 5 => some (frame s+40,8)
    | 6 => some (frame s+48,8)
    | 8 => some (frame s+56,8)
    | 12 => some (frame s+72,8)
    | 15 => some (link s,8)
    | 43 => some (frame s+80,8)
    | 46 => some (link s,8)
    | 50 => some (link s,8)
    | 63 => some (frame s+96,8)
    | 65 => some (frame s+104,8)
    | 68 => some (link s,8)
    | 80 => some (link s,8)
    | 84 => some (link s,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def savePath : List (Fin 88) := [0,1,2,3,4,5,6,7,8,9,10,11]
def findPath : List (Fin 88) := [12,13,14,15]
def checkPath : List (Fin 88) := [16,17,18]
def waitingPath : List (Fin 88) := [19,20,21,22,23]
def transportPath : List (Fin 88) := [24,25,26,27,28,29,30,31,32,33]
def matchConnPath : List (Fin 88) := [34,35,36,37,38]
def kindPath : List (Fin 88) := [39,40,41]
def cancelPath : List (Fin 88) := [42,43,44,45,46]
def cancelledPath : List (Fin 88) := [47]
def resolvePath : List (Fin 88) := [48,49,50]
def foundPath : List (Fin 88) := [51,52,53]
def inspectPath : List (Fin 88) := [54,55,56,57,58,59]
def wirePath : List (Fin 88) := [60,61,62]
def createPath : List (Fin 88) := [63,64,65,66,67,68]
def madePath : List (Fin 88) := [69,70,71]
def acceptPath : List (Fin 88) := [72]
def unwantedPath : List (Fin 88) := [73,74,75]
def rejectPath : List (Fin 88) := [76,77,78,79,80]
def rejectedPath : List (Fin 88) := [81]
def bindPath : List (Fin 88) := [82,83,84]
def finishPath : List (Fin 88) := [85,86,87]

def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 88)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

end Libp2p.QOpened.X86_64
