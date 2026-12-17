import Models.CandidatesX86_64
import Requirements.Candidates
import Requirements.PeerReleaseX86_64Equal

set_option maxRecDepth 40000
namespace Libp2p.Candidates.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev peers (s : Cpu) := s.regs.rdi
abbrev column (s : Cpu) := s.regs.rsi
def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 86, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


abbrev arg (s : Cpu) := s.regs.rdx

abbrev ptr (s : Cpu) := s.regs.rcx

def region (s : Cpu) (q : Request) (a : Word) := Region (ptr s) (4*q.count) a
def owned (s : Cpu) (q : Request) (a : Word) :=
  region s q a ∨ Region (arg s) 8 a

def Packed (m : Mem) (p : Word) (xs : List Index) : Prop :=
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
  valid : Valid q
  inputs : Inputs (read s.mem) (fun a => (s.mem.readSize .d a).setWidth 32) (peers s) (column s) q
  transfer : Transfer (read s.mem) (arg s) q
  listW : ∀ k, k < q.count → rights.write (cell (ptr s) k) 4
  countW : rights.write (arg s) 8
  sourceR : ∀ a n, Source (peers s) (column s) (arg s) q a n → rights.read a n
  listSpan : (ptr s).toNat + 4*q.count ≤ 2^64
  listAlign : (ptr s).toNat % 8 = 0
  argSpan : (arg s).toNat + 48 ≤ 2^64
  argAlign : (arg s).toNat % 8 = 0
  peersSpan : (peers s).toNat + 184*q.count ≤ 2^64
  peersAlign : (peers s).toNat % 8 = 0
  columnSpan : (column s).toNat + columnBytes q ≤ 2^64
  columnAlign : (column s).toNat % 8 = 0
  listApart : ∀ a n, Source (peers s) (column s) (arg s) q a n →
    ∀ j < n, ¬region s q (a + word j)
  inputsApart : ∀ a, Region (arg s) 48 a ∨ region s q a →
    ¬Region (peers s) (184*q.count) a ∧ ¬Region (column s) (columnBytes q) a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 2 => some (s.regs.rdx,8)
    | 5 => some (s.regs.rdi + 4,4)
    | 8 => some (s.regs.rdi + 72,8)
    | 11 => some (s.regs.rdi + 80,8)
    | 14 | 20 => some (s.regs.rdx + 16,8)
    | 19 => some (s.regs.rsi,8)
    | 27 => some (s.regs.rdx + 24,8)
    | 34 => some (s.regs.rsi + 16,8)
    | 35 => some (s.regs.rdx + 40,8)
    | 38 => some (s.regs.rdi + 160,8)
    | 56 => some (s.regs.rdx + 32,8)
    | 80 => some (s.regs.rdx + 8,8)
    | 85 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 76 => some (s.regs.rcx + s.regs.r9 * 4,4)
    | 83 => some (s.regs.rdx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 86)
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

end Libp2p.Candidates.X86_64
