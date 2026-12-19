import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.MeshRemoveX86_64
import Requirements.MeshRemove
import Requirements.ScoreMeshLeaveX86_64Equal
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.MeshRemove.X86_64
open X86
def bytesAt (p : Word) (n : Nat) (a : Word) := ∃ j : Fin n, a = p + BitVec.ofNat 64 j.val
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q

abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def frame (s : Cpu) := s.regs.rsp-32
def localBytes (s : Cpu) := bytesAt (frame s) 32
def count (s : Cpu) := arg s+288
def failure (s : Cpu) := ptr s+40
def edits (s : Cpu) (a : Word) :=
  bytesAt (failure s) 8 a ∨ bytesAt (ptr s) 8 a ∨ bytesAt (count s) 8 a
def owned (s : Cpu) (a : Word) := localBytes s a ∨ edits s a
def spills (b : Word) (s : Cpu) :=
  write (write (write s.mem (frame s+8) (ptr s)) (frame s+16) (arg s)) (frame s) (b+18)
def result (b : Word) (s : Cpu) (q : Request) :=
  update .x86_64 q write (ptr s) (arg s) (spills b s)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 14, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  childImage : ScoreMeshLeave.X86_64.ImageLoaded (base+13056) s.mem
  childCode : ScoreMeshLeave.X86_64.CodeRights rights (base+13056)
  upper : base.toNat + 13155 ≤ 2^64
  target : canonical (base+13056) = true
  resumePC : canonical (base+18) = true
  exitPC : canonical (base+13152) = true
  valid : valid q
  countRead : rights.read (count s) 8
  countWrite : rights.write (count s) 8
  memberWrite : rights.write (ptr s) 8
  buffers : Buffers s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx q
  scoring : rights.read (s.regs.rcx) 8
  used : rights.read (s.regs.rsi) 8
  flags : rights.read (s.regs.rsi+8) 8
  member : rights.read (s.regs.rdi) 8
  now : rights.read (s.regs.rdx) 8
  graft : rights.read (s.regs.rdi+8) 8
  activation : rights.read (s.regs.rsi+408) 8
  deliveries : rights.read (s.regs.rdi+32) 8
  threshold : rights.read (s.regs.rsi+392) 8
  failure : rights.read (s.regs.rdi+40) 8
  writeFailure : rights.write (s.regs.rdi+40) 8
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stackExtent : 32 ≤ s.regs.rsp.toNat
  stack : ∀ i, i+8 ≤ 32 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  apart : ∀ a, localBytes s a → ¬bytesAt (ptr s) 64 a ∧ ¬bytesAt (arg s) 456 a ∧
    ¬bytesAt s.regs.rdx 8 a ∧ ¬bytesAt s.regs.rcx 8 a
  disjoint : ∀ a, bytesAt (count s) 8 a → ¬bytesAt (ptr s) 64 a
  separate : ∀ a, owned s a → ¬Region base 60 a ∧ ¬Region (base+13056) 99 a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  outside : ¬Region (base+13056) 99 (ret s)
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 => some (s.regs.rsp,8)
    | 5 => some (s.regs.rsp+8,8)
    | 6 => some (s.regs.rdx,8)
    | 9 => some (s.regs.rcx+288,8)
    | 13 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp-8,8)
    | 8 => some (s.regs.rdx,8)
    | 11 => some (s.regs.rcx+288,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 14)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def Footprint (s t : Cpu) : Prop :=
  ∀ a, ¬owned s a → t.mem.read a = s.mem.read a

abbrev saved := ScoreMeshLeave.X86_64.saved
abbrev ABI := ScoreMeshLeave.X86_64.ABI

def before (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,4,none,some (frame s+8,8)⟩,
   ⟨b+8,5,none,some (frame s+16,8)⟩,⟨b+13,5,none,some (frame s,8)⟩]

def inner (b : Word) (s : Cpu) (q : Request) :=
  ScoreMeshLeave.X86_64.events (b+13056) {s with regs := {s.regs with rsp := frame s}} q.departure

def after (b : Word) (s : Cpu) : List Observation :=
  [⟨b+18,4,some (frame s+8,8),none⟩,⟨b+22,5,some (frame s+16,8),none⟩,
   ⟨b+27,3,some (ptr s,8),none⟩,⟨b+30,4,none,none⟩,⟨b+34,3,none,some (ptr s,8)⟩,
   ⟨b+37,7,some (count s,8),none⟩,⟨b+44,4,none,none⟩,⟨b+48,7,none,some (count s,8)⟩,
   ⟨b+55,4,none,none⟩,⟨b+59,1,some (s.regs.rsp,8),none⟩]

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s ++ inner b s q ++ after b s

end Libp2p.MeshRemove.X86_64
