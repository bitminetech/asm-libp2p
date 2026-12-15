import Models.StreamResetX86_64Contract
import Models.StreamRemoteFinX86_64
import Requirements.StreamRemoteFin
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.StreamRemoteFin.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (s.regs.rdi+24) 8 a ∨ Region (s.regs.rsi+16) 8 a ∨
    (fits q ∧ (Region (dest s.regs.rsi q) 8 a ∨ Region ((dest s.regs.rsi q)+8) 8 a ∨ Region ((dest s.regs.rsi q)+16) 8 a))

def result (s : Cpu) (q : Request) := reference write s.regs.rdi s.regs.rsi q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 35, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 129 ≤ 2^64
  c24 : canonical (base+24) = true
  c30 : canonical (base+30) = true
  c52 : canonical (base+52) = true
  c116 : canonical (base+116) = true
  c120 : canonical (base+120) = true
  c123 : canonical (base+123) = true
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi s.regs.rdx q
  streamSpan : s.regs.rdi.toNat + 368 ≤ 2^64
  streamAlign : s.regs.rdi.toNat % 8 = 0
  actionSpan : s.regs.rsi.toNat + q.extent ≤ 2^64
  actionAlign : s.regs.rsi.toNat % 8 = 0
  handleSpan : s.regs.rdx.toNat + 8 ≤ 2^64
  handleAlign : s.regs.rdx.toNat % 8 = 0
  buffers : ∀ a, Region s.regs.rdi 368 a → ¬Region s.regs.rsi q.extent a
  borrowed : ∀ a, Region s.regs.rdx 8 a → ¬Region s.regs.rdi 368 a ∧ ¬Region s.regs.rsi q.extent a
  flags : rights.read (s.regs.rdi+24) 8
  kind : rights.read (s.regs.rdi+32) 8
  size : rights.read (s.regs.rsi) 8
  offset : rights.read (s.regs.rsi+8) 8
  count : rights.read (s.regs.rsi+16) 8
  handle : rights.read (s.regs.rdx) 8
  countW : fits q → rights.write (s.regs.rsi+16) 8
  sizeW : fits q → rights.write ((dest s.regs.rsi q)) 8
  kindW : fits q → rights.write ((dest s.regs.rsi q)+8) 8
  handleW : fits q → rights.write ((dest s.regs.rsi q)+16) 8
  flagsW : rights.write (s.regs.rdi+24) 8
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rdi+24,8)
    | 7 => some (s.regs.rdi+32,8)
    | 16 => some (s.regs.rsi,8)
    | 17 => some (s.regs.rsi+8,8)
    | 18 => some (s.regs.rsi+16,8)
    | 25 => some (s.regs.rdx,8)
    | 32 | 34 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 26 => some (s.regs.rsi+16,8)
    | 27 => some (s.regs.r9,8)
    | 28 => some (s.regs.r9+8,8)
    | 29 => some (s.regs.r9+16,8)
    | 30 => some (s.regs.rdi+24,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 35)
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
  [⟨b,4,some (s.regs.rdi+24,8),none⟩, ⟨b+4,6,none,none⟩, ⟨b+10,2,none,none⟩]
  [⟨b+12,4,none,none⟩, ⟨b+16,6,none,none⟩, ⟨b+22,2,none,none⟩]
  [⟨b+24,6,none,none⟩]
  [⟨b+30,4,some (s.regs.rdi+32,8),none⟩, ⟨b+34,4,none,none⟩, ⟨b+38,2,none,none⟩]
  [⟨b+40,4,none,none⟩, ⟨b+44,2,none,none⟩]
  [⟨b+46,4,none,none⟩, ⟨b+50,2,none,none⟩]
  [⟨b+52,6,none,none⟩, ⟨b+58,2,none,none⟩]
  [⟨b+60,3,some (s.regs.rsi,8),none⟩, ⟨b+63,4,some (s.regs.rsi+8,8),none⟩, ⟨b+67,4,some (s.regs.rsi+16,8),none⟩, ⟨b+71,3,none,none⟩, ⟨b+74,3,none,none⟩, ⟨b+77,4,none,none⟩, ⟨b+81,2,none,none⟩]
  [⟨b+83,3,none,none⟩, ⟨b+86,4,none,none⟩, ⟨b+90,3,some (s.regs.rdx,8),none⟩, ⟨b+93,4,none,some (s.regs.rsi+16,8)⟩, ⟨b+97,7,none,some ((dest s.regs.rsi q),8)⟩, ⟨b+104,8,none,some ((dest s.regs.rsi q)+8,8)⟩, ⟨b+112,4,none,some ((dest s.regs.rsi q)+16,8)⟩]
  [⟨b+116,4,none,some (s.regs.rdi+24,8)⟩]
  [⟨b+120,2,none,none⟩, ⟨b+122,1,some (s.regs.rsp,8),none⟩]
  [⟨b+123,5,none,none⟩, ⟨b+128,1,some (s.regs.rsp,8),none⟩]

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  Segment r b s (events b s q) t

end Libp2p.StreamRemoteFin.X86_64
