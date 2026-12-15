import Models.IdxDelX86_64Schedule
import Models.TopicGetScanX86_64Contract
import Models.StreamResetX86_64Contract
import Models.SeenDropTailX86_64
import Requirements.SeenDropTail
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.SeenDropTail.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) (a : Word) (v : Cell) := m.writeSize .d a (v.setWidth 64)
def read32 (m : Mem) (a : Word) : Cell := (m.readSize .d a).setWidth 32
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region s.regs.rcx 8 a ∨ IdxDel.X86_64.owned s q.del a
def writeWord (m : Mem) (a v : Word) := m.writeSize .q a v
def result (s : Cpu) (q : Request) := reference q write writeWord s.regs.rdi s.regs.rcx s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 6, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  entry : s.rip = base
  live : s.ms = none
  codeImage : ImageLoaded base s.mem
  code : CodeRights rights base
  body : IdxDel.X86_64.ImageLoaded (base+15) s.mem
  bodyCode : IdxDel.X86_64.CodeRights rights (base+15)
  extent : base.toNat + 15 + IdxDel.X86_64.image.length ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (base + word off) = true
  counter : s.mem.readSize .q s.regs.rcx = word q.used
  aligned : s.regs.rcx.toNat % 8 = 0
  fits : s.regs.rcx.toNat + 8 ≤ 2^64
  read : rights.read s.regs.rcx 8
  write : rights.write s.regs.rcx 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedStack : s.regs.rsp.toNat % 16 = 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : Separate q.del s.regs.rdi s.regs.rsi s.regs.rdx (fun a => ¬Region s.regs.rcx 8 a)
  bodyApart : ∀ j < IdxDel.X86_64.image.length, ¬Region s.regs.rcx 8 (base+15+word j)
  apart : ∀ a, owned s q a → ¬Region base 15 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  outside : ¬Region base (15+IdxDel.X86_64.image.length) (ret s)
  inner : q.used ≠ 0 → IdxDel.X86_64.Boundary rights (base+15) (s.setRip (base+15)) q.del

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rcx,8)
    | 3 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 5 => some (s.regs.rcx,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 6)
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

def prologue (b : Word) (s : Cpu) (q : Request) : List Observation :=
  ⟨b,3,some (s.regs.rcx,8),none⟩ :: ⟨b+3,3,none,none⟩ :: ⟨b+6,2,none,none⟩ ::
    if q.used = 0 then [⟨b+8,1,some (s.regs.rsp,8),none⟩] else
      [⟨b+9,3,none,none⟩,⟨b+12,3,none,some (s.regs.rcx,8)⟩]

def events (b : Word) (s : Cpu) (q : Request) :=
  prologue b s q ++ if q.used = 0 then [] else IdxDel.X86_64.events (b+15) s q.del

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  if q.used = 0 then Segment r b s (prologue b s q) t else
    ∃ u, Segment r b s (prologue b s q) u ∧
      IdxDel.X86_64.Segment r (b+15) u (IdxDel.X86_64.events (b+15) s q.del) t

end Libp2p.SeenDropTail.X86_64
