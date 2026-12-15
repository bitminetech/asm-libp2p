import Models.StreamResetX86_64Contract
import Models.GSAllocX86_64
import Requirements.GSAlloc
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GSAlloc.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev out (s : Cpu) := s.regs.rsi
abbrev arg (s : Cpu) := out s+8
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (out s) 8 a ∨ ∃ i, Slot q i ∧ Region (ptr s+word i) 8 a

def result (s : Cpu) (q : Request) :=
  expected write (ptr s) (out s) q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 67, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 270 ≤ 2^64
  c25 : canonical (base+25) = true
  c62 : canonical (base+62) = true
  c65 : canonical (base+65) = true
  c99 : canonical (base+99) = true
  c149 : canonical (base+149) = true
  c173 : canonical (base+173) = true
  c237 : canonical (base+237) = true
  c260 : canonical (base+260) = true
  fields : Inputs (read s.mem) (ptr s) (arg s) q
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  argSpan : (arg s).toNat + 8 ≤ 2^64
  outSpan : (out s).toNat + 16 ≤ 2^64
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
    | 1 => some (s.regs.rsi+8,8)
    | 38 => some (s.regs.rdx+8,8)
    | 5 | 19 => some (s.regs.rdi+1472,8)
    | 16 => some (s.regs.r9,8)
    | 25 => some (s.regs.rdi+1464,8)
    | 31 => some (s.regs.r11+8,8)
    | 59 => some (s.regs.rdi+1976,8)
    | 63 | 66 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 39 => some (s.regs.r11+16,8)
    | 40 => some (s.regs.r11+24,8)
    | 41 => some (s.regs.r11+32,8)
    | 29 | 64 => some (s.regs.rdx,8)
    | 32 | 49 => some (s.regs.r9,8)
    | 37 | 56 => some (s.regs.rax+16,8)
    | 54 => some (s.regs.rax,8)
    | 55 => some (s.regs.rax+8,8)
    | 58 => some (s.regs.r11,8)
    | 61 => some (s.regs.rdi+1976,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 67)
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
      [⟨b,3,none,none⟩,
      ⟨b+3,4,some ((arg s),8),none⟩,
      ⟨b+7,5,none,none⟩,
      ⟨b+12,6,none,none⟩,
      ⟨b+18,7,none,none⟩]
  | .grow _ =>
      [⟨b+25,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+32,6,none,none⟩,
      ⟨b+38,3,none,none⟩,
      ⟨b+41,4,none,none⟩,
      ⟨b+45,3,none,none⟩,
      ⟨b+48,2,none,none⟩,
      ⟨b+50,3,none,none⟩,
      ⟨b+53,3,none,none⟩,
      ⟨b+56,4,none,none⟩,
      ⟨b+60,2,none,none⟩]
  | .ready _ =>
      [⟨b+25,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+32,6,none,none⟩,
      ⟨b+38,3,none,none⟩,
      ⟨b+41,4,none,none⟩,
      ⟨b+45,3,none,none⟩,
      ⟨b+48,2,none,none⟩,
      ⟨b+62,3,none,none⟩]
  | .tooLarge =>
      [⟨b+25,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+32,6,none,none⟩,
      ⟨b+260,7,none,some ((out s),8)⟩,
      ⟨b+267,2,none,none⟩,
      ⟨b+269,1,some (s.regs.rsp,8),none⟩]
  | .advance k =>
      [⟨b+65,3,some ((ptr s)+word (head k),8),none⟩,
      ⟨b+68,4,none,none⟩,
      ⟨b+72,2,none,none⟩,
      ⟨b+74,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+81,6,none,none⟩,
      ⟨b+87,3,none,none⟩,
      ⟨b+90,3,none,none⟩,
      ⟨b+93,4,none,none⟩,
      ⟨b+97,2,none,none⟩]
  | .exhausted k =>
      [⟨b+65,3,some ((ptr s)+word (head k),8),none⟩,
      ⟨b+68,4,none,none⟩,
      ⟨b+72,2,none,none⟩,
      ⟨b+74,7,some ((ptr s)+1472,8),none⟩,
      ⟨b+81,6,none,none⟩,
      ⟨b+260,7,none,some ((out s),8)⟩,
      ⟨b+267,2,none,none⟩,
      ⟨b+269,1,some (s.regs.rsp,8),none⟩]
  | .take k pos =>
      [⟨b+65,3,some ((ptr s)+word (head k),8),none⟩,
      ⟨b+68,4,none,none⟩,
      ⟨b+72,2,none,none⟩,
      ⟨b+99,7,some ((ptr s)+1464,8),none⟩,
      ⟨b+106,3,none,none⟩,
      ⟨b+109,3,none,none⟩,
      ⟨b+112,4,none,none⟩,
      ⟨b+116,3,none,some ((out s),8)⟩,
      ⟨b+119,3,none,none⟩,
      ⟨b+122,4,some ((ptr s)+word (q.start+pos+8),8),none⟩,
      ⟨b+126,3,none,some ((ptr s)+word (head k),8)⟩,
      ⟨b+129,4,none,none⟩,
      ⟨b+133,2,none,none⟩] ++
      (q.next pos).elim [] (fun y => [⟨b+135,3,none,none⟩,
      ⟨b+138,3,none,none⟩,
      ⟨b+141,8,none,some ((ptr s)+word (q.start+y+16),8)⟩])
  | .split k pos =>
      [⟨b+173,3,none,none⟩,
      ⟨b+176,2,none,none⟩,
      ⟨b+178,3,none,none⟩,
      ⟨b+181,3,none,none⟩,
      ⟨b+184,4,none,none⟩,
      ⟨b+188,3,none,none⟩,
      ⟨b+191,3,none,none⟩,
      ⟨b+194,3,none,some ((ptr s)+word (head k),8)⟩,
      ⟨b+197,3,none,none⟩,
      ⟨b+200,3,none,none⟩,
      ⟨b+203,10,none,none⟩,
      ⟨b+213,3,none,none⟩,
      ⟨b+216,3,none,some ((ptr s)+word (q.start+pos+2^k),8)⟩,
      ⟨b+219,8,none,some ((ptr s)+word (q.start+pos+2^k+8),8)⟩,
      ⟨b+227,8,none,some ((ptr s)+word (q.start+pos+2^k+16),8)⟩,
      ⟨b+235,2,none,none⟩]
  | .finish _ pos =>
      [⟨b+173,3,none,none⟩,
      ⟨b+176,2,none,none⟩,
      ⟨b+237,3,none,some ((ptr s)+word (q.start+pos),8)⟩,
      ⟨b+240,7,some ((ptr s)+1976,8),none⟩,
      ⟨b+247,3,none,none⟩,
      ⟨b+250,7,none,some ((ptr s)+1976,8)⟩,
      ⟨b+257,2,none,none⟩,
      ⟨b+259,1,some (s.regs.rsp,8),none⟩]
  | .init pos =>
      [⟨b+149,4,some ((arg s),8),none⟩,
      ⟨b+153,8,none,some ((ptr s)+word (q.start+pos+16),8)⟩,
      ⟨b+161,4,none,some ((ptr s)+word (q.start+pos+24),8)⟩,
      ⟨b+165,8,none,some ((ptr s)+word (q.start+pos+32),8)⟩]
def events (b : Word) (s : Cpu) (q : Request) := (plan q).flatMap (record b s q)
def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Segment r b s (events b s q) t


def Inside (s : Cpu) (q : Request) (o : Observation) : Prop :=
  (∀ a n, o.read = some (a,n) → n = 8 ∧ (a = arg s ∨ a = s.regs.rsp ∨ ∃ i, Slot q i ∧ a = ptr s + word i)) ∧
  (∀ a n, o.write = some (a,n) → n = 8 ∧ (a = out s ∨ ∃ i, Slot q i ∧ a = ptr s + word i))

def Safe (s : Cpu) (q : Request) (es : List Observation) : Prop := ∀ o ∈ es, Inside s q o

end Libp2p.GSAlloc.X86_64
