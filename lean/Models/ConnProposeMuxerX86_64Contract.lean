import Models.StreamResetX86_64Contract
import Models.ConnProposeMuxerX86_64
import Requirements.ConnProposeMuxer
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ConnProposeMuxer.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (s.regs.rdi+8) 8 a ∨ Region (s.regs.rdi+152) 8 a ∨
    (fits q ∧ Region (dest s.regs.rdi q) 34 a)

def result (s : Cpu) (q : Request) := reference write Mem.write s.regs.rdi q s.mem

def booked (s : Cpu) (q : Request) := book write s.regs.rdi q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 28, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 112 ≤ 2^64
  c103 : canonical (base+103) = true
  c41 : canonical (base+41) = true
  c53 : canonical (base+53) = true
  c109 : canonical (base+109) = true
  c83 : canonical (base+83) = true
  fields : Inputs (read s.mem) s.mem.read s.regs.rdi s.regs.rsi s.regs.rdx q
  connSpan : s.regs.rdi.toNat + 1680 ≤ 2^64
  connAlign : s.regs.rdi.toNat % 8 = 0
  tableSpan : s.regs.rsi.toNat + 80 ≤ 2^64
  tableAlign : s.regs.rsi.toNat % 8 = 0
  muxerSpan : s.regs.rdx.toNat + 8 ≤ 2^64
  muxerAlign : s.regs.rdx.toNat % 8 = 0
  buffers : ∀ a, Region s.regs.rdi 1680 a → ¬Region s.regs.rsi 80 a
  borrowed : ∀ a, Region s.regs.rdx 8 a → ¬Region s.regs.rdi 1680 a ∧ ¬Region s.regs.rsi 80 a
  flags : rights.read (s.regs.rdi+8) 8
  used : rights.read (s.regs.rdi+152) 8
  muxers : rights.read (s.regs.rdx) 8
  flagsW : rights.write (s.regs.rdi+8) 8
  usedW : rights.write (s.regs.rdi+152) 8
  frameR : ∀ i < 34, rights.read (address (source s.regs.rsi q) i) 1
  frameW : fits q → ∀ i < 34, rights.write (address (dest s.regs.rdi q) i) 1
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rdi+152,8)
    | 3 => some (s.regs.rdi+8,8)
    | 5 => some (s.regs.rdx,8)
    | 20 => some (s.regs.rsi+s.regs.rdx,1)
    | 25 | 27 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 12 => some (s.regs.rdi+8,8)
    | 14 => some (s.regs.rdi+152,8)
    | 21 => some (s.regs.r9+s.regs.rdx,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 28)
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

def copying (b src dst : Val) (i : Nat) : Nat → List Observation
  | 0 => [⟨b+83,3,none,none⟩,⟨b+86,2,none,none⟩]
  | n+1 => [⟨b+83,3,none,none⟩,⟨b+86,2,none,none⟩,⟨b+88,5,some (address src i,1),none⟩,
      ⟨b+93,4,none,some (address dst i,1)⟩,⟨b+97,4,none,none⟩,⟨b+101,2,none,none⟩] ++
      copying b src dst (i+1) n

def start (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,7,some (s.regs.rdi+152,8),none⟩, ⟨b+7,7,none,none⟩, ⟨b+14,2,none,none⟩] ++
    if fits q then
      [⟨b+16,4,some (s.regs.rdi+8,8),none⟩, ⟨b+20,4,none,none⟩, ⟨b+24,3,some (s.regs.rdx,8),none⟩, ⟨b+27,6,none,none⟩, ⟨b+33,2,none,none⟩] ++
      (if yamux q then [] else [⟨b+35,6,none,none⟩]) ++ [⟨b+41,6,none,none⟩, ⟨b+47,2,none,none⟩] ++
      (if mplex q then [⟨b+49,4,none,none⟩] else []) ++
      [⟨b+53,4,none,some (s.regs.rdi+8,8)⟩, ⟨b+57,4,none,none⟩, ⟨b+61,7,none,some (s.regs.rdi+152,8)⟩, ⟨b+68,8,none,none⟩, ⟨b+76,5,none,none⟩, ⟨b+81,2,none,none⟩]
    else [⟨b+103,5,none,none⟩, ⟨b+108,1,some (s.regs.rsp,8),none⟩]

def finish (b : Word) (s : Cpu) : List Observation := [⟨b+109,2,none,none⟩, ⟨b+111,1,some (s.regs.rsp,8),none⟩]

def events (b : Word) (s : Cpu) (q : Request) : List Observation :=
  start b s q ++ if fits q then
    copying b (source s.regs.rsi q) (dest s.regs.rdi q) 0 34 ++ finish b s else []

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  Segment r b s (events b s q) t

end Libp2p.ConnProposeMuxer.X86_64
