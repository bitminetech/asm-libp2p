import Models.GSAllocX86_64Contract
import Models.HeapFreeX86_64Contract
import Models.IdxDelX86_64Schedule
import Models.TopicGetScanX86_64Contract
import Models.StreamResetX86_64Contract
import Models.StreamQueueX86_64
import Requirements.StreamQueue
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.StreamQueue.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
abbrev src (s : Cpu) := s.regs.rdx
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def heapRights (r : Rights) : PeerRelease.X86_64.Rights := ⟨r.read,r.write,r.execute⟩
def frame (s : Cpu) := s.regs.rsp - 56#64
def slot (s : Cpu) := frame s - 8#64
def pair (s : Cpu) (m : Mem) :=
  (m.writeSize .q (frame s+32) (ptr s)).writeSize .q (frame s+40) (arg s)
def triple (s : Cpu) (m : Mem) := (pair s m).writeSize .q (frame s+48) (src s)
def spill (b : Word) (s : Cpu) (m : Mem) := (triple s m).writeSize .q (slot s) (b+33)
def writeWord (m : Mem) (a v : Word) := m.writeSize .q a v
def result (b : Word) (s : Cpu) (q : Request) :=
  if q.count = 0 then s.mem else reference writeWord Mem.write (ptr s) (arg s) q (spill b s s.mem)
def allocState (b : Word) (s : Cpu) := s.setRip (b-272)
def localBytes (s : Cpu) := Region (slot s) 64
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 41, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def before (s : Cpu) (q : Request) (x : Word) :=
  localBytes s x ∨ Allocated (ptr s) (arg s) q x
def owned (s : Cpu) (q : Request) (x : Word) :=
  localBytes s x ∨ Writes (ptr s) (arg s) q x

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : ImageLoaded b s.mem
  code : CodeRights r b
  extent : b.toNat + 148 ≤ 2^64
  lower : 272 ≤ b.toNat
  entry : s.rip = b
  live : s.ms = none
  valid : Valid q
  data : Metadata (s.mem.readSize .q) (ptr s) (arg s) q
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  space : 64 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ j < 8, r.read (slot s + word (j*8)) 8 ∧ r.write (slot s + word (j*8)) 8
  alloc : q.count ≠ 0 → GSAlloc.X86_64.Boundary (heapRights r) (b-272) (allocState b s) q.heap
  outside : ¬Region b 148 (ret s)
  readReturn : r.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  allocPC : canonical (b-272) = true
  afterAlloc : canonical (b+33) = true
  loopPC : canonical (b+111) = true
  successPC : canonical (b+131) = true
  failurePC : canonical (b+138) = true
  linkPC : canonical (b+87) = true
  joinPC : canonical (b+93) = true
  donePC : canonical (b+143) = true
  apart : ∀ x, owned s q x → ¬Region s.regs.rsp 8 x ∧ ¬Region b 148 x ∧ ¬Region (ret s) 1 x
  allocCode : Clear (localBytes s) (b-272) GSAlloc.X86_64.image.length
  resumeClear : ∀ x, (GSAlloc.X86_64.owned s q.heap x) →
    ¬Region (slot s) 8 x ∧ ¬Region (b+33) 1 x
  heapStack : ∀ i, GSAlloc.Slot q.heap i → Clear (localBytes s) (ptr s+word i) 8
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 24 ≤ 2^64
  sourceSpan : (src s).toNat + q.count ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (src s).toNat % 8 = 0
  stackApart : ∀ x, localBytes s x → ¬Writes (ptr s) (arg s) q x
  offsetApart : Clear (HeapByte (ptr s) q) (arg s) 8
  countApart : Clear (before s q) (arg s+8) 8
  rowApart : Clear (before s q) (arg s+16) 8
  tailApart : Clear (before s q) (StreamQueue.slot (ptr s) q+96) 8
  totalApart : Clear (before s q) (StreamQueue.slot (ptr s) q+104) 8
  borrowed : Clear (owned s q) (src s) q.count
  bytes : ∀ i (hi : i < q.count), s.mem.read (src s+word i) = q.bytes[i]
  offsetR : r.read (arg s) 8
  countR : r.read (arg s+8) 8
  rowR : r.read (arg s+16) 8
  tailR : r.read (StreamQueue.slot (ptr s) q+96) 8
  totalR : r.read (StreamQueue.slot (ptr s) q+104) 8
  linkW : q.offset ≠ 0 → r.write (link (ptr s) q) 8
  tailW : q.offset ≠ 0 → r.write (StreamQueue.slot (ptr s) q+96) 8
  totalW : q.offset ≠ 0 → r.write (StreamQueue.slot (ptr s) q+104) 8
  byteR : ∀ i < q.count, r.read (src s+word i) 1
  byteW : q.offset ≠ 0 → ∀ i < q.count, r.write (dst (ptr s) q+word i) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 | 16 => some (s.regs.rsi+8,8)
    | 8 => some (s.regs.rsp+32,8)
    | 9 => some (s.regs.rsp+40,8)
    | 10 => some (s.regs.rsp+48,8)
    | 11 => some (s.regs.rsi,8)
    | 14 => some (s.regs.rsi+16,8)
    | 17 => some (s.regs.r9+96,8)
    | 18 => some (s.regs.r9+104,8)
    | 30 => some (s.regs.rdx,1)
    | 40 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 4 => some (s.regs.rsp+32,8)
    | 5 => some (s.regs.rsp+40,8)
    | 6 => some (s.regs.rsp+48,8)
    | 7 => some (s.regs.rsp-8,8)
    | 21 => some (s.regs.r9+88,8)
    | 24 => some (s.regs.r11,8)
    | 25 => some (s.regs.r9+96,8)
    | 27 => some (s.regs.r9+104,8)
    | 31 => some (s.regs.r8,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 41)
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

end Libp2p.StreamQueue.X86_64
