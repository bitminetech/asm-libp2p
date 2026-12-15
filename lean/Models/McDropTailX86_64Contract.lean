import Models.HeapFreeX86_64Contract
import Models.IdxDelX86_64Schedule
import Models.TopicGetScanX86_64Contract
import Models.StreamResetX86_64Contract
import Models.McDropTailX86_64
import Requirements.McDropTail
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.McDropTail.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) (a : Word) (v : Cell) := m.writeSize .d a (v.setWidth 64)
def read32 (m : Mem) (a : Word) : Cell := (m.readSize .d a).setWidth 32
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def heapRights (r : Rights) : PeerRelease.X86_64.Rights := ⟨r.read,r.write,r.execute⟩
def frame (s : Cpu) := s.regs.rsp - 56#64
def slot (s : Cpu) := frame s - 8#64
def spill (b : Word) (s : Cpu) (m : Mem) :=
  ((m.writeSize .q (frame s+32) (ptr s)).writeSize .q (frame s+40) (arg s)).writeSize .q (slot s) (b+31)
def writeWord (m : Mem) (a v : Word) := m.writeSize .q a v
def result (b : Word) (s : Cpu) (q : Request) :=
  reference q writeWord write (ptr s) (spill b s) (fun m => writeWord m (slot s) (b+97)) s.mem
def freeState (b : Word) (s : Cpu) := s.setRip (b-50816)
def delState (b : Word) (s : Cpu) (q : Request) :=
  { s with rip := b-1744, regs := { s.regs with rdi := cells (ptr s) q, rsi := arg s+8, rdx := table (ptr s) q }}
def localBytes (s : Cpu) := Region (slot s) 64
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 21, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def before (s : Cpu) (q : Request) (x : Word) :=
  localBytes s x ∨ HeapByte (ptr s) q x
def marked (s : Cpu) (q : Request) (x : Word) :=
  before s q x ∨ Byte (flag (ptr s) q) 8 x
def prior (s : Cpu) (q : Request) (x : Word) :=
  marked s q x ∨ Byte (count (ptr s)) 8 x
def owned (s : Cpu) (q : Request) (x : Word) :=
  prior s q x ∨ Byte (cells (ptr s) q) (4*q.del.slots) x

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : ImageLoaded b s.mem
  code : CodeRights r b
  extent : b.toNat + 102 ≤ 2^64
  lower : 50816 ≤ b.toNat
  entry : s.rip = b
  live : s.ms = none
  valid : Valid q
  data : Metadata (s.mem.readSize .q) (ptr s) (arg s) q
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  space : 64 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ j < 8, r.read (slot s + word (j*8)) 8 ∧ r.write (slot s + word (j*8)) 8
  counter : r.read (count (ptr s)) 8
  row : r.read (arg s+32) 8
  write : r.write (count (ptr s)) 8
  clear : r.write (flag (ptr s) q) 8
  entries : r.read (ptr s+1392) 8
  index : r.read (ptr s+1408) 8
  free : q.used ≠ 0 → HeapFree.X86_64.Boundary (heapRights r) (b-50816) (freeState b s) q.heap
  del : q.used ≠ 0 → IdxDel.X86_64.Boundary r (b-1744) (delState b s q) q.del
  outside : ¬Region b 102 (ret s)
  readReturn : r.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  freePC : canonical (b-50816) = true
  delPC : canonical (b-1744) = true
  afterFree : canonical (b+31) = true
  afterDel : canonical (b+97) = true
  apart : ∀ x, owned s q x → ¬Region s.regs.rsp 8 x ∧ ¬Region b 102 x ∧ ¬Region (ret s) 1 x
  freeCode : Clear (localBytes s) (b-50816) HeapFree.X86_64.image.length
  delCode : Clear (prior s q) (b-1744) IdxDel.X86_64.image.length
  heapCode : ∀ i, HeapFree.Slot q.heap i → ∀ j < 8, ¬Region b 102 (ptr s + word i + word j)
  heapStack : ∀ i, HeapFree.Slot q.heap i → Clear (localBytes s) (ptr s+word i) 8
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 40 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  argStack : Clear (localBytes s) (arg s) 8
  unmarked : Clear (marked s q) (count (ptr s)) 8
  rowApart : Clear (before s q) (arg s+32) 8
  entriesApart : Clear (prior s q) (ptr s+1392) 8
  indexApart : Clear (prior s q) (ptr s+1408) 8
  inputs : DisjointData (ptr s) (arg s) q (prior s q)
  stackApart : ∀ x, localBytes s x → ¬Changed (ptr s) q x ∧ ¬Byte (cells (ptr s) q) (4*q.del.slots) x

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 | 11 => some (s.regs.rdi+1552,8)
    | 7 => some (s.regs.rsp+32,8)
    | 8 => some (s.regs.rsp+40,8)
    | 9 => some (s.regs.rsi+32,8)
    | 14 => some (s.regs.rdi+1392,8)
    | 16 => some (s.regs.rdi+1408,8)
    | 20 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 4 => some (s.regs.rsp+32,8)
    | 5 => some (s.regs.rsp+40,8)
    | 6 | 18 => some (s.regs.rsp-8,8)
    | 10 => some (s.regs.rdi+s.regs.rdx+72,8)
    | 13 => some (s.regs.rdi+1552,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 21)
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

end Libp2p.McDropTail.X86_64
