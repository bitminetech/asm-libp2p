import Models.StreamResetX86_64Contract
import Models.HeapAllocX86_64
import Requirements.HeapAlloc
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.HeapAlloc.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev out (s : Cpu) := s.regs.rdx
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (out s) 8 a ∨ ∃ i, Slot q i ∧ Region (ptr s+word i) 8 a

def result (s : Cpu) (q : Request) :=
  expected write (ptr s) (out s) q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 62, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 242 ≤ 2^64
  c21 : canonical (base+21) = true
  c58 : canonical (base+58) = true
  c61 : canonical (base+61) = true
  c95 : canonical (base+95) = true
  c145 : canonical (base+145) = true
  c209 : canonical (base+209) = true
  c232 : canonical (base+232) = true
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  argSpan : (arg s).toNat + 8 ≤ 2^64
  outSpan : (out s).toNat + 8 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  request : ∀ a, Region (arg s) 8 a → ¬owned s q a
  output : ∀ i, Slot q i → ∀ a, Region (ptr s+word i) 8 a → ¬Region (out s) 8 a
  readArg : rights.read (arg s) 8
  writeOut : rights.write (out s) 8
  slotRights : ∀ i, Slot q i → rights.read (ptr s+word i) 8 ∧ rights.write (ptr s+word i) 8
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rsi,8)
    | 4 | 18 => some (s.regs.rdi+1472,8)
    | 15 => some (s.regs.r9,8)
    | 24 => some (s.regs.rdi+1464,8)
    | 30 => some (s.regs.r11+8,8)
    | 54 => some (s.regs.rdi+1976,8)
    | 58 | 61 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 28 | 59 => some (s.regs.rdx,8)
    | 31 | 44 => some (s.regs.r9,8)
    | 36 | 51 => some (s.regs.rax+16,8)
    | 49 => some (s.regs.rax,8)
    | 50 => some (s.regs.rax+8,8)
    | 53 => some (s.regs.r11,8)
    | 56 => some (s.regs.rdi+1976,8)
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

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none


def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

def record (b : Word) (s : Cpu) (q : Request) : Action → List Observation
  | .start =>
      [⟨b,3,some ((arg s),8),none⟩,
      ⟨b+3,5,none,none⟩,
      ⟨b+8,6,none,none⟩,
      ⟨b+14,7,none,none⟩]
  | .grow _ =>
      [⟨b+21,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+28,6,none,none⟩,
      ⟨b+34,3,none,none⟩,
      ⟨b+37,4,none,none⟩,
      ⟨b+41,3,none,none⟩,
      ⟨b+44,2,none,none⟩,
      ⟨b+46,3,none,none⟩,
      ⟨b+49,3,none,none⟩,
      ⟨b+52,4,none,none⟩,
      ⟨b+56,2,none,none⟩]
  | .ready _ =>
      [⟨b+21,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+28,6,none,none⟩,
      ⟨b+34,3,none,none⟩,
      ⟨b+37,4,none,none⟩,
      ⟨b+41,3,none,none⟩,
      ⟨b+44,2,none,none⟩,
      ⟨b+58,3,none,none⟩]
  | .tooLarge =>
      [⟨b+21,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+28,6,none,none⟩,
      ⟨b+232,7,none,some ((out s),8)⟩,
      ⟨b+239,2,none,none⟩,
      ⟨b+241,1,some (s.regs.rsp,8),none⟩]
  | .advance k =>
      [⟨b+61,3,some ((ptr s)+word (head k),8),none⟩,
      ⟨b+64,4,none,none⟩,
      ⟨b+68,2,none,none⟩,
      ⟨b+70,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+77,6,none,none⟩,
      ⟨b+83,3,none,none⟩,
      ⟨b+86,3,none,none⟩,
      ⟨b+89,4,none,none⟩,
      ⟨b+93,2,none,none⟩]
  | .exhausted k =>
      [⟨b+61,3,some ((ptr s)+word (head k),8),none⟩,
      ⟨b+64,4,none,none⟩,
      ⟨b+68,2,none,none⟩,
      ⟨b+70,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+77,6,none,none⟩,
      ⟨b+232,7,none,some ((out s),8)⟩,
      ⟨b+239,2,none,none⟩,
      ⟨b+241,1,some (s.regs.rsp,8),none⟩]
  | .take k pos =>
      [⟨b+61,3,some ((ptr s)+word (head k),8),none⟩,
      ⟨b+64,4,none,none⟩,
      ⟨b+68,2,none,none⟩,
      ⟨b+95,7,some ((ptr s)+1464,8),none⟩,
      ⟨b+102,3,none,none⟩,
      ⟨b+105,3,none,none⟩,
      ⟨b+108,4,none,none⟩,
      ⟨b+112,3,none,some ((out s),8)⟩,
      ⟨b+115,3,none,none⟩,
      ⟨b+118,4,some ((ptr s)+word (q.start+pos+8),8),none⟩,
      ⟨b+122,3,none,some ((ptr s)+word (head k),8)⟩,
      ⟨b+125,4,none,none⟩,
      ⟨b+129,2,none,none⟩] ++
      (q.next pos).elim [] (fun y => [⟨b+131,3,none,none⟩,
      ⟨b+134,3,none,none⟩,
      ⟨b+137,8,none,some ((ptr s)+word (q.start+y+16),8)⟩])
  | .split k pos =>
      [⟨b+145,3,none,none⟩,
      ⟨b+148,2,none,none⟩,
      ⟨b+150,3,none,none⟩,
      ⟨b+153,3,none,none⟩,
      ⟨b+156,4,none,none⟩,
      ⟨b+160,3,none,none⟩,
      ⟨b+163,3,none,none⟩,
      ⟨b+166,3,none,some ((ptr s)+word (head k),8)⟩,
      ⟨b+169,3,none,none⟩,
      ⟨b+172,3,none,none⟩,
      ⟨b+175,10,none,none⟩,
      ⟨b+185,3,none,none⟩,
      ⟨b+188,3,none,some ((ptr s)+word (q.start+pos+2^k),8)⟩,
      ⟨b+191,8,none,some ((ptr s)+word (q.start+pos+2^k+8),8)⟩,
      ⟨b+199,8,none,some ((ptr s)+word (q.start+pos+2^k+16),8)⟩,
      ⟨b+207,2,none,none⟩]
  | .finish _ pos =>
      [⟨b+145,3,none,none⟩,
      ⟨b+148,2,none,none⟩,
      ⟨b+209,3,none,some ((ptr s)+word (q.start+pos),8)⟩,
      ⟨b+212,7,some ((ptr s)+1976,8),none⟩,
      ⟨b+219,3,none,none⟩,
      ⟨b+222,7,none,some ((ptr s)+1976,8)⟩,
      ⟨b+229,2,none,none⟩,
      ⟨b+231,1,some (s.regs.rsp,8),none⟩]
def events (b : Word) (s : Cpu) (q : Request) := (plan q).flatMap (record b s q)
def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Segment r b s (events b s q) t


def Inside (s : Cpu) (q : Request) (o : Observation) : Prop :=
  (∀ a n, o.read = some (a,n) → n = 8 ∧ (a = arg s ∨ a = s.regs.rsp ∨ ∃ i, Slot q i ∧ a = ptr s + word i)) ∧
  (∀ a n, o.write = some (a,n) → n = 8 ∧ (a = out s ∨ ∃ i, Slot q i ∧ a = ptr s + word i))

def Safe (s : Cpu) (q : Request) (es : List Observation) : Prop := ∀ o ∈ es, Inside s q o

end Libp2p.HeapAlloc.X86_64
