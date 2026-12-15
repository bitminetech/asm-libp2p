import Models.StreamResetX86_64Contract
import Models.ConnSendCloseX86_64
import Requirements.ConnSendClose
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ConnSendClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (s.regs.rdi+8) 8 a ∨ Region (s.regs.rsi+16) 8 a ∨
    (fits q ∧ (Region (dest s.regs.rsi q) 8 a ∨ Region ((dest s.regs.rsi q)+8) 8 a ∨ Region ((dest s.regs.rsi q)+16) 8 a))

def result (s : Cpu) (q : Request) := reference write s.regs.rdi s.regs.rsi q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 23, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 89 ≤ 2^64
  c76 : canonical (base+76) = true
  c82 : canonical (base+82) = true
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi s.regs.rdx q
  connSpan : s.regs.rdi.toNat + 1680 ≤ 2^64
  connAlign : s.regs.rdi.toNat % 8 = 0
  actionSpan : s.regs.rsi.toNat + q.extent ≤ 2^64
  actionAlign : s.regs.rsi.toNat % 8 = 0
  handleSpan : s.regs.rdx.toNat + 8 ≤ 2^64
  handleAlign : s.regs.rdx.toNat % 8 = 0
  buffers : ∀ a, Region s.regs.rdi 1680 a → ¬Region s.regs.rsi q.extent a
  borrowed : ∀ a, Region s.regs.rdx 8 a → ¬Region s.regs.rdi 1680 a ∧ ¬Region s.regs.rsi q.extent a
  flags : rights.read (s.regs.rdi+8) 8
  size : rights.read (s.regs.rsi) 8
  offset : rights.read (s.regs.rsi+8) 8
  count : rights.read (s.regs.rsi+16) 8
  handle : rights.read (s.regs.rdx) 8
  countW : fits q → rights.write (s.regs.rsi+16) 8
  sizeW : fits q → rights.write ((dest s.regs.rsi q)) 8
  kindW : fits q → rights.write ((dest s.regs.rsi q)+8) 8
  handleW : fits q → rights.write ((dest s.regs.rsi q)+16) 8
  flagsW : rights.write (s.regs.rdi+8) 8
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rdi+8,8)
    | 3 => some (s.regs.rsi,8)
    | 4 => some (s.regs.rsi+8,8)
    | 5 => some (s.regs.rsi+16,8)
    | 12 => some (s.regs.rdx,8)
    | 22 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 13 => some (s.regs.rsi+16,8)
    | 14 => some (s.regs.r9,8)
    | 15 => some (s.regs.r9+8,8)
    | 16 => some (s.regs.r9+16,8)
    | 20 => some (s.regs.rdi+8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 23)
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

def events (b : Word) (s : Cpu) (q : Request) : List Observation := route q
  [⟨b,4,some (s.regs.rdi+8,8),none⟩, ⟨b+4,6,none,none⟩, ⟨b+10,2,none,none⟩]
  [⟨b+12,3,some (s.regs.rsi,8),none⟩, ⟨b+15,4,some (s.regs.rsi+8,8),none⟩, ⟨b+19,4,some (s.regs.rsi+16,8),none⟩, ⟨b+23,3,none,none⟩, ⟨b+26,3,none,none⟩, ⟨b+29,4,none,none⟩, ⟨b+33,2,none,none⟩]
  [⟨b+35,3,none,none⟩, ⟨b+38,4,none,none⟩, ⟨b+42,3,some (s.regs.rdx,8),none⟩, ⟨b+45,4,none,some (s.regs.rsi+16,8)⟩, ⟨b+49,7,none,some ((dest s.regs.rsi q),8)⟩, ⟨b+56,8,none,some ((dest s.regs.rsi q)+8,8)⟩, ⟨b+64,4,none,some ((dest s.regs.rsi q)+16,8)⟩, ⟨b+68,6,none,none⟩, ⟨b+74,2,none,none⟩]
  [⟨b+76,6,none,none⟩]
  [⟨b+82,4,none,some (s.regs.rdi+8,8)⟩, ⟨b+86,2,none,none⟩, ⟨b+88,1,some (s.regs.rsp,8),none⟩]

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  Segment r b s (events b s q) t

end Libp2p.ConnSendClose.X86_64
