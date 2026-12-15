import Models.TopicGetScanX86_64Contract
import Models.StreamResetX86_64Contract
import Models.IdxDelX86_64
import Requirements.IdxDel
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.IdxDel.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) (a : Word) (v : Cell) := m.writeSize .d a (v.setWidth 64)
def read32 (m : Mem) (a : Word) : Cell := (m.readSize .d a).setWidth 32
def owned (s : Cpu) (q : Request) (a : Word) := Region s.regs.rdi (4*q.slots) a
def result (s : Cpu) (q : Request) := reference q write s.regs.rdi s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 64, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  entry : s.rip = base
  live : s.ms = none
  codeImage : ImageLoaded base s.mem
  code : CodeRights rights base
  extent : base.toNat + image.length ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (base + word off) = true
  layout : Layout q s.regs.rdi s.regs.rsi s.regs.rdx
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  data : DataAt (s.mem.readSize .q) (read32 s.mem) s.mem.read s.regs.rdi s.regs.rsi s.regs.rdx q
  header : ∀ j < 3, rights.read (s.regs.rsi + word (j * 8)) 8
  slot : ∀ i < q.slots, rights.read (cell s.regs.rdi i) 4
  writes : ∀ i < q.slots, rights.write (cell s.regs.rdi i) 4
  rows : ∀ e ∈ q.target :: q.entries, let p := row s.regs.rdx q e
    rights.read p 8 ∧ ∀ j < 32, rights.read (p + 8 + word j) 1
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧ ¬Region s.regs.rsp 8 a ∧
    ¬Region s.regs.rsi 24 a ∧ ¬Region s.regs.rdx (recordSize q) a ∧ ¬Region (ret s) 1 a
  outside : ∀ i ∈ offsets, base + word i ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 | 23 | 27 | 34 | 40 | 59 => some (s.regs.rsi,8)
    | 1 | 36 => some (s.regs.rsi+8,8)
    | 2 => some (s.regs.rsi+16,8)
    | 4 => some (s.regs.r9,8)
    | 9 => some (s.regs.r9,1)
    | 30 | 55 => some (s.regs.rdi+s.regs.rcx*4,4)
    | 63 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 56 | 61 => some (s.regs.rdi+s.regs.r8*4,4)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 64)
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

end Libp2p.IdxDel.X86_64
