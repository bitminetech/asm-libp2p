import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.ScoreInvalidX86_64
import Requirements.ScoreInvalid
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ScoreInvalid.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def owned (s : Cpu) (q : Request) (p : Word) :=
  active q ∧ BehaviourPenalty.X86_64.InWord p (cell s.regs.rdi q)

def result (s : Cpu) (q : Request) := reference .x86_64 write s.regs.rdi q s.mem

def Ready (base : Word) (s t : Cpu) (q : Request) :=
  t.mem = s.mem ∧ t.rip = base+92 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rdi = cell s.regs.rdi q ∧ t.regs.rsi = s.regs.rsi + 16 ∧ Kept s t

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
  upper : base.toNat + 143 ≤ 2^64
  c53 : canonical (base+53) = true
  c56 : canonical (base+56) = true
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  stateSpan : s.regs.rdi.toNat + q.size ≤ 2^64
  stateAlign : s.regs.rdi.toNat % 8 = 0
  requestSpan : s.regs.rsi.toNat + 24 ≤ 2^64
  requestAlign : s.regs.rsi.toNat % 8 = 0
  buffers : ∀ x, Region s.regs.rdi q.size x → ¬Region s.regs.rsi 24 x
  topic : rights.read (s.regs.rsi+8) 8
  scoring : rights.read (s.regs.rdi+920) 8
  startField : rights.read (s.regs.rdi+1344) 8
  used : rights.read (topicSlot s.regs.rdi q) 8
  flags : rights.read (topicSlot s.regs.rdi q+8) 8
  peer : rights.read (s.regs.rsi) 8
  count : rights.read (s.regs.rdi+1352) 8
  matrix : rights.read (s.regs.rdi+1360) 8
  bodyImage : BehaviourPenalty.X86_64.ImageLoaded (base+92) s.mem
  update : active q → ∀ t, Ready base s t q → BehaviourPenalty.X86_64.Entry (base+92) t
  updateRights : active q → rights.read (s.regs.rsi+16) 8 ∧
    rights.read (cell s.regs.rdi q) 8 ∧ rights.write (cell s.regs.rdi q) 8
  updateCode : ∀ i : Fin 51, rights.execute (base+92+word i.val) 1
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base 143 a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rsi+8,8)
    | 1 => some (s.regs.rdi+920,8)
    | 5 => some (s.regs.rdi+1344,8)
    | 7 => some (s.regs.rcx,8)
    | 10 => some (s.regs.rcx+8,8)
    | 14 => some (s.regs.rsp,8)
    | 15 => some (s.regs.rdi+1352,8)
    | 16 => some (s.regs.rsi,8)
    | 19 => some (s.regs.rdi+1360,8)
    | _ => none
  let write : Option (Val × Nat) := none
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

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none

def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

def visits (b : Word) (s : Cpu) (q : Request) : List Observation := route q
  [⟨b,4,some (s.regs.rsi+8,8),none⟩, ⟨b+4,7,some (s.regs.rdi+920,8),none⟩, ⟨b+11,3,none,none⟩, ⟨b+14,2,none,none⟩]
  [⟨b+16,7,none,none⟩, ⟨b+23,7,some (s.regs.rdi+1344,8),none⟩, ⟨b+30,3,none,none⟩, ⟨b+33,3,some (topicSlot s.regs.rdi q,8),none⟩, ⟨b+36,3,none,none⟩, ⟨b+39,2,none,none⟩]
  [⟨b+41,4,some (topicSlot s.regs.rdi q+8,8),none⟩, ⟨b+45,6,none,none⟩, ⟨b+51,2,none,none⟩]
  [⟨b+53,2,none,none⟩, ⟨b+55,1,some (s.regs.rsp,8),none⟩]
  [⟨b+56,7,some (s.regs.rdi+1352,8),none⟩, ⟨b+63,4,some (s.regs.rsi,8),none⟩, ⟨b+67,3,none,none⟩, ⟨b+70,4,none,none⟩, ⟨b+74,7,some (s.regs.rdi+1360,8),none⟩, ⟨b+81,3,none,none⟩, ⟨b+84,4,none,none⟩, ⟨b+88,4,none,none⟩]

def PrefixResult (b : Word) (s t : Cpu) (q : Request) :=
  if active q then Ready b s t q else
    Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = s.mem

end Libp2p.ScoreInvalid.X86_64
