import Models.SortScoreX86_64
import Requirements.SortScore
import Requirements.PeerReleaseX86_64Equal

set_option maxRecDepth 40000
namespace Libp2p.SortScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 62, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


abbrev table (s : Cpu) := s.regs.rdx

def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (ptr s) (4*q.input.length) a

def Packed (m : Mem) (p : Word) (xs : List Peer) : Prop :=
  ∀ i x, xs[i]? = some x → m.readSize .d (cell p i) = x.setWidth 64

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (q : Request) : Prop where
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  targets : ∀ i ∈ offsets, canonical (base+word i) = true
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  codeExtent : base.toNat + image.length ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + word off ≠ ret s
  retR : rights.read s.regs.rsp 8
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧ ¬Region s.regs.rsp 8 a
  countR : rights.read (arg s) 8
  listR : ∀ k, k < q.input.length → rights.read (cell (ptr s) k) 4
  listW : ∀ k, k < q.input.length → rights.write (cell (ptr s) k) 4
  scoreR : ∀ x ∈ q.input, rights.read (field (table s) x) 8
  contents : Packed s.mem (ptr s) q.input
  valid : Valid q
  count : read s.mem (arg s) = word q.input.length
  scores : ∀ x ∈ q.input, read s.mem (field (table s) x) = q.score x
  listSpan : (ptr s).toNat + 4*q.input.length ≤ 2^64
  listAlign : (ptr s).toNat % 4 = 0
  countSpan : (arg s).toNat + 8 ≤ 2^64
  countAlign : (arg s).toNat % 8 = 0
  tableSpan : (table s).toNat + q.slots*PeerAt.peerStride ≤ 2^64
  tableAlign : (table s).toNat % 8 = 0
  apart : ∀ a, owned s q a → ¬Region (arg s) 8 a ∧ ¬Region (table s) (q.slots*PeerAt.peerStride) a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rsi,8)
    | 4 => some (s.regs.rdi + s.regs.rcx * 4,4)
    | 7 => some (s.regs.r10+160,8)
    | 29 | 53 => some (s.regs.rdi + s.regs.rax * 4,4)
    | 32 => some (s.regs.r11+160,8)
    | 61 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 54 | 57 => some (s.regs.rdi + s.regs.r8 * 4,4)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 62)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

end Libp2p.SortScore.X86_64
