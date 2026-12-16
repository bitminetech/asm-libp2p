import Requirements.BehaviourPenaltyX86_64Equal
import Models.StreamResetX86_64Contract
import Models.ScoreDeliveryX86_64
import Requirements.ScoreDelivery
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ScoreDelivery.X86_64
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
  active q ∧ ((q.first ≠ 0 ∧ Region (cell s.regs.rdi q+24) 8 p) ∨
    (inMesh q ∧ Region (cell s.regs.rdi q+32) 8 p))

def result (s : Cpu) (q : Request) := reference .x86_64 write s.regs.rdi q s.mem

def Ready (base : Word) (s t : Cpu) (q : Request) :=
  t.mem = s.mem ∧ t.rip = base+84 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rdi = cell s.regs.rdi q ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rcx = topicSlot s.regs.rdi q ∧ Kept s t

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 55, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + 214 ≤ 2^64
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
  first : rights.read (s.regs.rsi+16) 8
  member : rights.read (cell s.regs.rdi q) 8
  firstCounter : rights.read (cell s.regs.rdi q+24) 8
  firstLimit : rights.read (topicSlot s.regs.rdi q+368) 8
  meshCounter : rights.read (cell s.regs.rdi q+32) 8
  meshLimit : rights.read (topicSlot s.regs.rdi q+400) 8
  firstWrite : rights.write (cell s.regs.rdi q+24) 8
  meshWrite : rights.write (cell s.regs.rdi q+32) 8
  inside : ∀ a, owned s q a → Region s.regs.rdi q.size a
  apart : ∀ a, Region (cell s.regs.rdi q+24) 8 a →
    ¬Region (cell s.regs.rdi q) 8 a ∧ ¬Region (cell s.regs.rdi q+32) 8 a ∧
    ¬Region (topicSlot s.regs.rdi q+400) 8 a
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  c139 : canonical (base+139) = true
  c145 : canonical (base+145) = true
  c149 : canonical (base+149) = true
  c154 : canonical (base+154) = true
  c196 : canonical (base+196) = true
  c202 : canonical (base+202) = true
  c206 : canonical (base+206) = true
  c211 : canonical (base+211) = true
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base 214 a ∧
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
    | 23 => some (s.regs.rsi+16,8)
    | 26 => some (s.regs.rdi+24,8)
    | 28 => some (s.regs.rcx+368,8)
    | 38 => some (s.regs.rdi,8)
    | 41 => some (s.regs.rdi+32,8)
    | 43 => some (s.regs.rcx+400,8)
    | 54 => some (s.regs.rsp,8)
    | _ => none
  let write : Option (Val × Nat) := match i with
    | 37 => some (s.regs.rdi+24,8)
    | 52 => some (s.regs.rdi+32,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 55)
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
  [⟨b+56,7,some (s.regs.rdi+1352,8),none⟩, ⟨b+63,4,some (s.regs.rsi,8),none⟩, ⟨b+67,3,none,none⟩, ⟨b+70,4,none,none⟩, ⟨b+74,7,some (s.regs.rdi+1360,8),none⟩, ⟨b+81,3,none,none⟩]




def raiseBits (f : BitVec 32) (e : Exceptions) := f ||| BehaviourPenalty.X86_64.stickyBits e
def saved (s : Cpu) := (s.regs.rbx,s.regs.rbp,s.regs.r12,s.regs.r13,s.regs.r14,s.regs.r15,
  s.fsBase,s.gsBase,(((s.xmm.set .x0 0#128).set .x2 0#128).set .x3 0#128),s.mmx)
def ABI (s t : Cpu) := t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ saved t = saved s

def firstBlock (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+108,5,some (cell s.regs.rdi q+24,8),none⟩, ⟨b+113,4,none,none⟩, ⟨b+117,8,some (topicSlot s.regs.rdi q+368,8),none⟩, ⟨b+125,4,none,none⟩, ⟨b+129,2,none,none⟩] ++
  (match SoftFloat.fcmp SoftFloat.binary64 (increase .x86_64 q.firstCount).1 q.firstCap with
   | .unord => [⟨b+139,4,none,none⟩, ⟨b+143,2,none,none⟩]
   | .eq => [⟨b+131,2,none,none⟩, ⟨b+133,4,none,none⟩, ⟨b+137,2,none,none⟩]
   | _ => [⟨b+131,2,none,none⟩, ⟨b+145,4,none,none⟩]) ++ [⟨b+149,5,none,some (cell s.regs.rdi q+24,8)⟩]

def meshBlock (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+165,5,some (cell s.regs.rdi q+32,8),none⟩, ⟨b+170,4,none,none⟩, ⟨b+174,8,some (topicSlot s.regs.rdi q+400,8),none⟩, ⟨b+182,4,none,none⟩, ⟨b+186,2,none,none⟩] ++
  (match SoftFloat.fcmp SoftFloat.binary64 (increase .x86_64 q.meshCount).1 q.meshCap with
   | .unord => [⟨b+196,4,none,none⟩, ⟨b+200,2,none,none⟩]
   | .eq => [⟨b+188,2,none,none⟩, ⟨b+190,4,none,none⟩, ⟨b+194,2,none,none⟩]
   | _ => [⟨b+188,2,none,none⟩, ⟨b+202,4,none,none⟩]) ++ [⟨b+206,5,none,some (cell s.regs.rdi q+32,8)⟩]

def firstTrace (b : Word) (s : Cpu) : List Observation := [⟨b+84,10,none,none⟩, ⟨b+94,5,none,none⟩, ⟨b+99,4,some (s.regs.rsi+16,8),none⟩, ⟨b+103,3,none,none⟩, ⟨b+106,2,none,none⟩]
def meshTrace (b : Word) (s : Cpu) (q : Request) : List Observation := [⟨b+154,3,some (cell s.regs.rdi q,8),none⟩, ⟨b+157,6,none,none⟩, ⟨b+163,2,none,none⟩]
def returnTrace (b : Word) (s : Cpu) : List Observation := [⟨b+211,2,none,none⟩, ⟨b+213,1,some (s.regs.rsp,8),none⟩]

def events (b : Word) (s : Cpu) (q : Request) :=
  visits b s q ++ if active q then
    firstTrace b s ++ (if q.first = 0 then [] else firstBlock b s q) ++
      meshTrace b s q ++ (if inMesh q then meshBlock b s q else []) ++ returnTrace b s else []

end Libp2p.ScoreDelivery.X86_64
