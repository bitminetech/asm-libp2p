import Requirements.AllocSlotX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Models.ConnNewX86_64
import Requirements.ConnNew
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ConnNew.X86_64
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
def owned (s : Cpu) (q : Request) (a : Val) :=
  scratch s a ∨ Region (ptr s) q.heap.extent a ∨ Region (out s) 8 a
def pair (s : Cpu) := write (write s.mem (frame s) (ptr s)) (frame s+8) (arg s)
def saved (s : Cpu) := write (pair s) (frame s+16) (out s)
def fields (s : Cpu) (q : Request) :=
  write (write (saved s) (frame s+24) (word q.table.offset)) (frame s+32) (word q.table.heads.length)
def prepared (s : Cpu) (q : Request) := write (fields s q) (frame s+40) 1680
def probe (b : Val) (s : Cpu) (q : Request) : Cpu :=
  {s with regs := {s.regs with rsp := link s, rsi := ptr s, rdi := frame s+24, rax := word q.table.heads.length}, rip := b-100816, mem := write (prepared s q) (link s) (b+64), flags := Flags.sub .q s.regs.rsp 72 s.flags}
def reserve (b : Val) (s : Cpu) (q : Request) (m : Mem) :=
  AllocSlot.reference write (ptr s) (out s) q.table (write m (link s) (b+64))
def checked (b : Val) (s : Cpu) (q : Request) := reserve b s q (prepared s q)
def buffer (b : Val) (s : Cpu) (q : Request) (m : Mem) :=
  HeapAlloc.expected write (ptr s) (frame s+56) q.heap
    (write (write m (frame s+48) 65552) (link s) (b+123))
def result (b : Val) (s : Cpu) (q : Request) :=
  reference write (reserve b s q) (buffer b s q) (ptr s) (out s) q (prepared s q)
def HeapArgs (b : Val) (s t : Cpu) (q : Request) :=
  t.rip = b-256 ∧ t.ms = none ∧ ptr t = ptr s ∧ arg t = frame s+48 ∧ out t = frame s+56 ∧
  t.regs.rsp = link s ∧ t.mem = write (write (checked b s q) (frame s+48) 65552) (link s) (b+123)

def slotRights (r : Rights) : AllocSlot.X86_64.Rights := ⟨r.read,r.write,r.execute⟩

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 56, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  extent : 100816 ≤ b.toNat ∧ b.toNat + 274 ≤ 2^64
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackSpace : 80 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, b + word off ≠ ret s
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  c170 : canonical (b+170) = true
  c183 : canonical (b+183) = true
  c267 : canonical (b+267) = true
  cAlloc : canonical (b-100816) = true
  cHeap : canonical (b-256) = true
  stack : ∀ i, i+8 ≤ 72 → r.read (frame s+word i) 8 ∧ r.write (frame s+word i) 8
  linkW : r.write (link s) 8
  returnR : r.read s.regs.rsp 8
  eventSpan : (arg s).toNat + 16 ≤ 2^64
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  actionSpan : (out s).toNat + 8 ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (arg s) 16 a ∧ ¬Region s.regs.rsp 8 a
  buffers : ∀ a, Region (ptr s) q.heap.extent a → ¬Region (out s) 8 a
  stackApart : ∀ a, scratch s a → ¬Region (ptr s) q.heap.extent a ∧ ¬Region (out s) 8 a
  stateRights : ∀ i, i+8 ≤ q.heap.extent → r.read (ptr s+word i) 8 ∧ r.write (ptr s+word i) 8
  flagsR : r.read (arg s) 8
  timeR : r.read (arg s+8) 8
  resultRights : r.read (out s) 8 ∧ r.write (out s) 8
  slotEntry : AllocSlot.X86_64.Boundary (slotRights r) (b-100816) (probe b s q) q.table
  heapEntry : needsHeap q → ∀ u, HeapArgs b s u q → HeapAlloc.X86_64.Boundary r (b-256) u q.heap

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 => some (s.regs.rsi+1296,8)
    | 7 => some (s.regs.rsi+1304,8)
    | 12 => some (s.regs.rsp+16,8)
    | 13 => some (s.regs.rdx,8)
    | 16 => some (s.regs.rsp,8)
    | 17 => some (s.regs.rsp+8,8)
    | 18 => some (s.regs.rsi,8)
    | 24 => some (s.regs.rsp,8)
    | 25 => some (s.regs.rsp+8,8)
    | 26 => some (s.regs.rsp+16,8)
    | 27 => some (s.regs.rdx,8)
    | 28 => some (s.regs.rsp+56,8)
    | 32 => some (s.regs.rax,8)
    | 41 => some (s.regs.rsi,8)
    | 47 => some (s.regs.rsi+8,8)
    | 48 => some (s.regs.rdi+704,8)
    | 50 => some (s.regs.rdi+1584,8)
    | 55 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp+16,8)
    | 6 => some (s.regs.rsp+24,8)
    | 8 => some (s.regs.rsp+32,8)
    | 9 => some (s.regs.rsp+40,8)
    | 11 => some (s.regs.rsp-8,8)
    | 20 => some (s.regs.rsp+48,8)
    | 23 => some (s.regs.rsp-8,8)
    | 34 => some (s.regs.rax,8)
    | 35 => some (s.regs.rdx,8)
    | 39 => some (s.regs.rdx+128,8)
    | 42 => some (s.regs.rax+8,8)
    | 43 => some (s.regs.rax+16,8)
    | 44 => some (s.regs.rax+1520,8)
    | 45 => some (s.regs.rax+1464,8)
    | 46 => some (s.regs.rax+1544,8)
    | 49 => some (s.regs.rax+64,8)
    | 52 => some (s.regs.rdi+1584,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 56)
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

def event (b : Val) (s : Cpu) (q : Request) (i : Fin 56) : Observation :=
  let read := match i.val with
    | 5 => some (ptr s+1296,8)
    | 7 => some (ptr s+1304,8)
    | 12 => some (frame s+16,8)
    | 13 => some (out s,8)
    | 16 => some (frame s,8)
    | 17 => some (frame s+8,8)
    | 18 => some (arg s,8)
    | 24 => some (frame s,8)
    | 25 => some (frame s+8,8)
    | 26 => some (frame s+16,8)
    | 27 => some (out s,8)
    | 28 => some (frame s+56,8)
    | 32 => some (ptr s+slot q,8)
    | 41 => some (arg s,8)
    | 47 => some (arg s+8,8)
    | 48 => some (ptr s+704,8)
    | 50 => some (ptr s+1584,8)
    | 55 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 1 => some (frame s,8)
    | 2 => some (frame s+8,8)
    | 3 => some (frame s+16,8)
    | 6 => some (frame s+24,8)
    | 8 => some (frame s+32,8)
    | 9 => some (frame s+40,8)
    | 11 => some (link s,8)
    | 20 => some (frame s+48,8)
    | 23 => some (link s,8)
    | 34 => some (ptr s+slot q,8)
    | 35 => some (out s,8)
    | 39 => some (ptr s+slot q+128,8)
    | 42 => some (ptr s+slot q+8,8)
    | 43 => some (ptr s+slot q+16,8)
    | 44 => some (ptr s+slot q+1520,8)
    | 45 => some (ptr s+slot q+1464,8)
    | 46 => some (ptr s+slot q+1544,8)
    | 49 => some (ptr s+slot q+64,8)
    | 52 => some (ptr s+1584,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def startPath : List (Fin 56) := [0,1,2,3,4,5,6,7,8,9,10,11]
def selectPath (q : Request) : List (Fin 56) :=
  if slot q = 0 then [12,13,14,15] else [12,13,14,15,16,17,18,19]
def heapPath : List (Fin 56) := [20,21,22,23]
def receivePath (q : Request) : List (Fin 56) :=
  if rx q = 0 then [24,25,26,27,28,29,30,31,32,33,34,35,36] else [24,25,26,27,28,29,30,37,38,39]
def publishPath : List (Fin 56) := [40,41,42,43,44,45,46,47,48,49,50,51,52]
def exitPath : List (Fin 56) := [53,54,55]
def Part (r : Rights) (b : Val) (s : Cpu) (q : Request) (is : List (Fin 56)) (u v : Cpu) :=
  Segment r b u (is.map (event b s q)) v

def heapState (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := link s, rsi := frame s+48, rdx := frame s+56}}
def heapTrace (b : Word) (s : Cpu) (q : Request) :=
  HeapAlloc.X86_64.events (b-256) (heapState s) q.heap

open scoped Classical in
def HeapRun (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) :=
  if needsHeap q then ∃ x y, Part r b s q heapPath u x ∧
    HeapAlloc.X86_64.Boundary r (b-256) x q.heap ∧
    HeapAlloc.X86_64.events (b-256) x q.heap = heapTrace b s q ∧
    HeapAlloc.X86_64.Run r (b-256) x y q.heap ∧ Part r b s q (receivePath q) y v
  else u = v

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ x y z v, Part r b s q startPath s (probe b s q) ∧
    AllocSlot.X86_64.Run (slotRights r) (b-100816) (probe b s q) x q.table ∧
    Part r b s q (selectPath q) x y ∧ HeapRun r b s q y z ∧
    (if offset q = 0 then z = v else Part r b s q publishPath z v) ∧ Part r b s q exitPath v t

end Libp2p.ConnNew.X86_64
