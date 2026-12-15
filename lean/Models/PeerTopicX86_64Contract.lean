import Models.StreamResetX86_64Contract
import Models.PeerTopicX86_64
import Requirements.PeerTopic
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.PeerTopic.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def headerWords (s : Cpu) (q : Request) : List Word :=
  [s.regs.rdi+16, (dest s.regs.rdi q), (dest s.regs.rdi q)+8, (dest s.regs.rdi q)+16, (dest s.regs.rdi q)+24, tail s.regs.rdi q, (dest s.regs.rdi q)+32]

def owned (s : Cpu) (q : Request) (a : Word) :=
  fits q ∧ ((∃ x ∈ headerWords s q, Region x 8 a) ∨
    ∃ i < q.n, a = dest s.regs.rdi q+40+word i)

def result (s : Cpu) (q : Request) := reference Mem.write write s.regs.rdi q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 37, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 128 ≤ 2^64
  c99 : canonical (base+99) = true
  c119 : canonical (base+119) = true
  c122 : canonical (base+122) = true
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi s.regs.rdx q
  actionSpan : s.regs.rdi.toNat + q.extent ≤ 2^64
  actionAlign : s.regs.rdi.toNat % 8 = 0
  topicSpan : s.regs.rsi.toNat + 456 ≤ 2^64
  topicAlign : s.regs.rsi.toNat % 8 = 0
  requestSpan : s.regs.rdx.toNat + 16 ≤ 2^64
  requestAlign : s.regs.rdx.toNat % 8 = 0
  payload : ∀ i < q.n, s.mem.read (s.regs.rsi+32+word i) = q.payload i
  buffers : ∀ x, Region s.regs.rdi q.extent x → ¬Region s.regs.rsi 456 x ∧ ¬Region s.regs.rdx 16 x
  borrowed : ∀ x, owned s q x → ¬Region s.regs.rsi 456 x ∧ ¬Region s.regs.rdx 16 x
  name : rights.read (s.regs.rsi+16) 8
  offset : rights.read (s.regs.rdi+8) 8
  count : rights.read (s.regs.rdi+16) 8
  extent : rights.read (s.regs.rdi) 8
  handle : rights.read (s.regs.rdx) 8
  flag : rights.read (s.regs.rdx+8) 8
  countW : fits q → rights.write (s.regs.rdi+16) 8
  sizeW : fits q → rights.write ((dest s.regs.rdi q)) 8
  kindW : fits q → rights.write ((dest s.regs.rdi q)+8) 8
  handleW : fits q → rights.write ((dest s.regs.rdi q)+16) 8
  flagW : fits q → rights.write ((dest s.regs.rdi q)+24) 8
  padW : fits q → rights.write (tail s.regs.rdi q) 8
  lengthW : fits q → rights.write ((dest s.regs.rdi q)+32) 8
  source : ∀ i < q.n, rights.read (s.regs.rsi+32+word i) 1
  destByte : fits q → ∀ i < q.n, rights.write (dest s.regs.rdi q+40+word i) 1
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rsi+16,8)
    | 4 => some (s.regs.rdi+8,8)
    | 5 => some (s.regs.rdi+16,8)
    | 7 => some (s.regs.rdi,8)
    | 12 => some (s.regs.rdx,8)
    | 13 => some (s.regs.rdx+8,8)
    | 29 => some (s.regs.rsi+s.regs.rax,1)
    | 34 | 36 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 15 => some (s.regs.rdi+16,8)
    | 16 => some (s.regs.r9,8)
    | 18 => some (s.regs.r9+8,8)
    | 19 => some (s.regs.r9+16,8)
    | 20 => some (s.regs.r9+24,8)
    | 22 => some (s.regs.r9+s.regs.rax+(-8),8)
    | 23 => some (s.regs.r9+32,8)
    | 30 => some (s.regs.r9+s.regs.rax,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 37)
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

def body (b : Word) (s : Cpu) (q : Request) (i : Nat) : Nat → List Observation
  | 0 => [⟨b+99,3,none,none⟩, ⟨b+102,2,none,none⟩, ⟨b+119,2,none,none⟩, ⟨b+121,1,some (s.regs.rsp,8),none⟩]
  | n+1 => [⟨b+99,3,none,none⟩, ⟨b+102,2,none,none⟩, ⟨b+104,5,some (s.regs.rsi+32+word i,1),none⟩, ⟨b+109,4,none,some (dest s.regs.rdi q+40+word i,1)⟩, ⟨b+113,4,none,none⟩, ⟨b+117,2,none,none⟩] ++
    body b s q (i+1) n

def events (b : Word) (s : Cpu) (q : Request) : List Observation :=
  if fits q then [⟨b,4,some (s.regs.rsi+16,8),none⟩, ⟨b+4,3,none,none⟩, ⟨b+7,4,none,none⟩, ⟨b+11,4,none,none⟩, ⟨b+15,4,some (s.regs.rdi+8,8),none⟩, ⟨b+19,4,some (s.regs.rdi+16,8),none⟩, ⟨b+23,3,none,none⟩, ⟨b+26,3,some (s.regs.rdi,8),none⟩, ⟨b+29,3,none,none⟩, ⟨b+32,3,none,none⟩, ⟨b+35,2,none,none⟩, ⟨b+37,3,none,none⟩, ⟨b+40,3,some (s.regs.rdx,8),none⟩, ⟨b+43,4,some (s.regs.rdx+8,8),none⟩, ⟨b+47,3,none,none⟩, ⟨b+50,4,none,some (s.regs.rdi+16,8)⟩, ⟨b+54,3,none,some ((dest s.regs.rdi q),8)⟩, ⟨b+57,6,none,none⟩, ⟨b+63,4,none,some ((dest s.regs.rdi q)+8,8)⟩, ⟨b+67,4,none,some ((dest s.regs.rdi q)+16,8)⟩, ⟨b+71,4,none,some ((dest s.regs.rdi q)+24,8)⟩, ⟨b+75,2,none,none⟩, ⟨b+77,5,none,some (tail s.regs.rdi q,8)⟩, ⟨b+82,4,none,some ((dest s.regs.rdi q)+32,8)⟩, ⟨b+86,4,none,none⟩, ⟨b+90,4,none,none⟩, ⟨b+94,5,none,none⟩] ++ body b s q 0 q.n
  else [⟨b,4,some (s.regs.rsi+16,8),none⟩, ⟨b+4,3,none,none⟩, ⟨b+7,4,none,none⟩, ⟨b+11,4,none,none⟩, ⟨b+15,4,some (s.regs.rdi+8,8),none⟩, ⟨b+19,4,some (s.regs.rdi+16,8),none⟩, ⟨b+23,3,none,none⟩, ⟨b+26,3,some (s.regs.rdi,8),none⟩, ⟨b+29,3,none,none⟩, ⟨b+32,3,none,none⟩, ⟨b+35,2,none,none⟩, ⟨b+122,5,none,none⟩, ⟨b+127,1,some (s.regs.rsp,8),none⟩]

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  Segment r b s (events b s q) t

end Libp2p.PeerTopic.X86_64
