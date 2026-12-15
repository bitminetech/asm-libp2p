import Models.StreamResetX86_64Contract
import Models.QuicConfigX86_64
import Requirements.QuicConfig
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.QuicConfig.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def owned (s : Cpu) (_q : Request) (a : Word) := Region s.regs.rsi 192 a

def result (s : Cpu) (q : Request) := reference write s.regs.rsi q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 46, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 261 ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi q
  cfgSpan : s.regs.rdi.toNat + 776 ≤ 2^64
  cfgAlign : s.regs.rdi.toNat % 8 = 0
  outSpan : s.regs.rsi.toNat + 192 ≤ 2^64
  outAlign : s.regs.rsi.toNat % 8 = 0
  buffers : ∀ a, Region s.regs.rdi 776 a → ¬owned s q a
  readable : ∀ i : Nat, i % 8 = 0 → i < 776 → rights.read (s.regs.rdi+word i) 8
  writable : ∀ j : Nat, j < 24 → rights.write (s.regs.rsi+word (8*j)) 8
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 2 => some (s.regs.rdi+8,8)
    | 4 => some (s.regs.rdi+16,8)
    | 6 => some (s.regs.rdi+24,8)
    | 8 => some (s.regs.rdi+32,8)
    | 10 => some (s.regs.rdi+40,8)
    | 12 => some (s.regs.rdi+88,8)
    | 14 => some (s.regs.rdi+96,8)
    | 16 => some (s.regs.rdi+712,8)
    | 18 => some (s.regs.rdi+720,8)
    | 20 => some (s.regs.rdi+184,8)
    | 22 => some (s.regs.rdi+728,8)
    | 24 => some (s.regs.rdi+736,8)
    | 26 => some (s.regs.rdi+744,8)
    | 28 => some (s.regs.rdi+752,8)
    | 30 => some (s.regs.rdi+768,8)
    | 33 => some (s.regs.rdi+704,8)
    | 37 => some (s.regs.rdi+760,8)
    | 45 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 0 => some (s.regs.rsi+0,8)
    | 1 => some (s.regs.rsi+8,8)
    | 3 => some (s.regs.rsi+16,8)
    | 5 => some (s.regs.rsi+24,8)
    | 7 => some (s.regs.rsi+32,8)
    | 9 => some (s.regs.rsi+40,8)
    | 11 => some (s.regs.rsi+48,8)
    | 13 => some (s.regs.rsi+56,8)
    | 15 => some (s.regs.rsi+64,8)
    | 17 => some (s.regs.rsi+72,8)
    | 19 => some (s.regs.rsi+80,8)
    | 21 => some (s.regs.rsi+88,8)
    | 23 => some (s.regs.rsi+96,8)
    | 25 => some (s.regs.rsi+104,8)
    | 27 => some (s.regs.rsi+112,8)
    | 29 => some (s.regs.rsi+120,8)
    | 32 => some (s.regs.rsi+128,8)
    | 36 => some (s.regs.rsi+136,8)
    | 38 => some (s.regs.rsi+144,8)
    | 39 => some (s.regs.rsi+152,8)
    | 40 => some (s.regs.rsi+160,8)
    | 41 => some (s.regs.rsi+168,8)
    | 42 => some (s.regs.rsi+176,8)
    | 43 => some (s.regs.rsi+184,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 46)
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

def events (b : Word) (s : Cpu) : List Observation :=
  [⟨b,7,none,some (s.regs.rsi+0,8)⟩,
   ⟨b+7,8,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+15,4,some (s.regs.rdi+8,8),none⟩,
   ⟨b+19,4,none,some (s.regs.rsi+16,8)⟩,
   ⟨b+23,4,some (s.regs.rdi+16,8),none⟩,
   ⟨b+27,4,none,some (s.regs.rsi+24,8)⟩,
   ⟨b+31,4,some (s.regs.rdi+24,8),none⟩,
   ⟨b+35,4,none,some (s.regs.rsi+32,8)⟩,
   ⟨b+39,4,some (s.regs.rdi+32,8),none⟩,
   ⟨b+43,4,none,some (s.regs.rsi+40,8)⟩,
   ⟨b+47,4,some (s.regs.rdi+40,8),none⟩,
   ⟨b+51,4,none,some (s.regs.rsi+48,8)⟩,
   ⟨b+55,4,some (s.regs.rdi+88,8),none⟩,
   ⟨b+59,4,none,some (s.regs.rsi+56,8)⟩,
   ⟨b+63,4,some (s.regs.rdi+96,8),none⟩,
   ⟨b+67,4,none,some (s.regs.rsi+64,8)⟩,
   ⟨b+71,7,some (s.regs.rdi+712,8),none⟩,
   ⟨b+78,4,none,some (s.regs.rsi+72,8)⟩,
   ⟨b+82,7,some (s.regs.rdi+720,8),none⟩,
   ⟨b+89,4,none,some (s.regs.rsi+80,8)⟩,
   ⟨b+93,7,some (s.regs.rdi+184,8),none⟩,
   ⟨b+100,4,none,some (s.regs.rsi+88,8)⟩,
   ⟨b+104,7,some (s.regs.rdi+728,8),none⟩,
   ⟨b+111,4,none,some (s.regs.rsi+96,8)⟩,
   ⟨b+115,7,some (s.regs.rdi+736,8),none⟩,
   ⟨b+122,4,none,some (s.regs.rsi+104,8)⟩,
   ⟨b+126,7,some (s.regs.rdi+744,8),none⟩,
   ⟨b+133,4,none,some (s.regs.rsi+112,8)⟩,
   ⟨b+137,7,some (s.regs.rdi+752,8),none⟩,
   ⟨b+144,4,none,some (s.regs.rsi+120,8)⟩,
   ⟨b+148,7,some (s.regs.rdi+768,8),none⟩,
   ⟨b+155,6,none,none⟩,
   ⟨b+161,7,none,some (s.regs.rsi+128,8)⟩,
   ⟨b+168,7,some (s.regs.rdi+704,8),none⟩,
   ⟨b+175,3,none,none⟩,
   ⟨b+178,4,none,none⟩,
   ⟨b+182,7,none,some (s.regs.rsi+136,8)⟩,
   ⟨b+189,7,some (s.regs.rdi+760,8),none⟩,
   ⟨b+196,7,none,some (s.regs.rsi+144,8)⟩,
   ⟨b+203,11,none,some (s.regs.rsi+152,8)⟩,
   ⟨b+214,11,none,some (s.regs.rsi+160,8)⟩,
   ⟨b+225,11,none,some (s.regs.rsi+168,8)⟩,
   ⟨b+236,11,none,some (s.regs.rsi+176,8)⟩,
   ⟨b+247,11,none,some (s.regs.rsi+184,8)⟩,
   ⟨b+258,2,none,none⟩,
   ⟨b+260,1,some (s.regs.rsp,8),none⟩]

def Run (r : Rights) (b : Word) (s t : Cpu) (_q : Request) :=
  Segment r b s (events b s) t

end Libp2p.QuicConfig.X86_64
