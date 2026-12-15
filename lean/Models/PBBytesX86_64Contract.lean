import Models.StreamResetX86_64Contract
import Models.PBBytesX86_64
import Requirements.PBBytes
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.PBBytes.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev input (s : Cpu) := s.regs.rdx
abbrev out (s : Cpu) := s.regs.rcx
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (dest (input s) q) q.total a ∨ Region (out s) 8 a

def result (s : Cpu) (q : Request) :=
  resultLayout Mem.write write (input s) (out s) q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 40, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 134 ≤ 2^64
  c22 : canonical (base+22) = true
  c52 : canonical (base+52) = true
  c62 : canonical (base+62) = true
  c92 : canonical (base+92) = true
  c102 : canonical (base+102) = true
  c125 : canonical (base+125) = true
  fields : Fields (read s.mem) (ptr s) q
  bytes : Contents s.mem.read (source (arg s) q) q.bytes
  reqSpan : (ptr s).toNat + 32 ≤ 2^64
  srcSpan : (arg s).toNat + q.src + q.count ≤ 2^64
  dstSpan : (input s).toNat + q.dst + q.total ≤ 2^64
  outSpan : (out s).toNat + 8 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧
    (input s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  request : ∀ i < 32, ¬owned s q (address (ptr s) i)
  borrowed : ∀ i < q.count, ¬owned s q (address (source (arg s) q) i)
  outputs : ∀ i < 8, ¬Region (dest (input s) q) q.total (address (out s) i)
  field : rights.read (ptr s) 8
  size : rights.read (ptr s+8) 8
  src : rights.read (ptr s+16) 8
  dst : rights.read (ptr s+24) 8
  frameR : ∀ i < q.count, rights.read (address (source (arg s) q) i) 1
  frameW : ∀ i < q.total, rights.write (address (dest (input s) q) i) 1
  lengthW : rights.write (out s) 8
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rdi+16,8)
    | 1 => some (s.regs.rdi+24,8)
    | 3 => some (s.regs.rdi,8)
    | 16 | 27 => some (s.regs.rdi+8,8)
    | 30 => some (s.regs.rsi,1)
    | 39 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 10 | 14 | 21 | 25 | 31 => some (s.regs.r8,1)
    | 37 => some (s.regs.rcx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 40)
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

def startTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,some (ptr s+16,8),none⟩,
   ⟨b+4,4,some (ptr s+24,8),none⟩,
   ⟨b+8,3,none,none⟩,
   ⟨b+11,3,some (ptr s,8),none⟩,
   ⟨b+14,4,none,none⟩,
   ⟨b+18,4,none,none⟩]
def more0 (b : Word) (d : Word) : List Observation :=
  [⟨b+22,6,none,none⟩,
   ⟨b+28,2,none,none⟩,
   ⟨b+30,3,none,none⟩,
   ⟨b+33,7,none,none⟩,
   ⟨b+40,3,none,some (d,1)⟩,
   ⟨b+43,3,none,none⟩,
   ⟨b+46,4,none,none⟩,
   ⟨b+50,2,none,none⟩]
def last0 (b : Word) (d : Word) : List Observation :=
  [⟨b+22,6,none,none⟩,
   ⟨b+28,2,none,none⟩,
   ⟨b+52,3,none,some (d,1)⟩,
   ⟨b+55,3,none,none⟩]
def load0 (b : Word) (s : Cpu) : List Observation :=
  [⟨b+58,4,some (ptr s+8,8),none⟩]
def more1 (b : Word) (d : Word) : List Observation :=
  [⟨b+62,6,none,none⟩,
   ⟨b+68,2,none,none⟩,
   ⟨b+70,3,none,none⟩,
   ⟨b+73,7,none,none⟩,
   ⟨b+80,3,none,some (d,1)⟩,
   ⟨b+83,3,none,none⟩,
   ⟨b+86,4,none,none⟩,
   ⟨b+90,2,none,none⟩]
def last1 (b : Word) (d : Word) : List Observation :=
  [⟨b+62,6,none,none⟩,
   ⟨b+68,2,none,none⟩,
   ⟨b+92,3,none,some (d,1)⟩,
   ⟨b+95,3,none,none⟩]
def load1 (b : Word) (s : Cpu) : List Observation :=
  [⟨b+98,4,some (ptr s+8,8),none⟩]
def copyStep (b : Word) (a d : Word) : List Observation :=
  [⟨b+102,3,none,none⟩,
   ⟨b+105,2,none,none⟩,
   ⟨b+107,4,some (a,1),none⟩,
   ⟨b+111,3,none,some (d,1)⟩,
   ⟨b+114,3,none,none⟩,
   ⟨b+117,3,none,none⟩,
   ⟨b+120,3,none,none⟩,
   ⟨b+123,2,none,none⟩]
def finishTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+102,3,none,none⟩,
   ⟨b+105,2,none,none⟩,
   ⟨b+125,3,none,none⟩,
   ⟨b+128,3,none,some (out s,8)⟩,
   ⟨b+131,2,none,none⟩,
   ⟨b+133,1,some (s.regs.rsp,8),none⟩]

def keyEnd (s : Cpu) (q : Request) := address (dest (input s) q) (wire q.key).length
def body (s : Cpu) (q : Request) := address (keyEnd s q) (wire q.value).length
def events (b : Word) (s : Cpu) (q : Request) :=
  startTrace b s ++ varTrace (more0 b) (last0 b) (dest (input s) q) ((wire q.key).length-1) ++
    load0 b s ++ varTrace (more1 b) (last1 b) (keyEnd s q) ((wire q.value).length-1) ++
    load1 b s ++ payloadTrace (copyStep b) (source (arg s) q) (body s q) q.count ++ finishTrace b s
def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Segment r b s (events b s q) t

end Libp2p.PBBytes.X86_64
