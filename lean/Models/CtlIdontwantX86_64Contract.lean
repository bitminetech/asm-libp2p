import Models.CtlIdontwantX86_64
import Requirements.CtlIdontwant
import Requirements.PeerReleaseX86_64Equal

set_option maxRecDepth 40000
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 133, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


abbrev ring (s : Cpu) := s.regs.rdx
def putByte (m : Mem) (p : Word) (x : Byte) := m.write p x

def result (s : Cpu) (q : Request) := reference write putByte (arg s) (ring s) q s.mem
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (arg s) 64 a ∨ Region (ring s) (48*q.slots.toNat) a

structure Reader (rights : Rights) (base : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  fields : Inputs s.mem.read (read s.mem) (ptr s) (arg s) q
  targets : ∀ i ∈ offsets, canonical (base+word i) = true
  count : rights.read (arg s+8) 8
  body : ∀ i, i < q.input.length → rights.read (source q (ptr s)+word i) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (q : Request) : Prop extends Reader rights base s q where
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  codeExtent : base.toNat + image.length ≤ 2^64
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + word off ≠ ret s
  retR : rights.read s.regs.rsp 8
  requestSpan : (ptr s).toNat + (q.offset+q.input.length) ≤ 2^64
  requestAlign : (ptr s).toNat % 8 = 0
  recordSpan : (arg s).toNat + 64 ≤ 2^64
  recordAlign : (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (ptr s) (q.offset+q.input.length) a ∧ ¬Region s.regs.rsp 8 a
  ringSpan : (ring s).toNat + 48*q.slots.toNat ≤ 2^64
  ringAlign : (ring s).toNat % 8 = 0
  distinct : ∀ a, Region (arg s) 64 a → ¬Region (ring s) (48*q.slots.toNat) a
  headBound : q.slots ≠ 0 → q.head < q.slots
  slotsIn : read s.mem (arg s+16) = q.slots
  maxMessagesIn : read s.mem (arg s+24) = q.maxMessages
  budgetIn : read s.mem (arg s+32) = q.budget
  heartbeatIn : read s.mem (arg s+40) = q.heartbeat
  headIn : read s.mem (arg s+48) = q.head
  countIn : read s.mem (arg s+56) = q.count
  headerR : ∀ k : Nat, k < 8 → rights.read (arg s + word (8*k)) 8
  headerW : ∀ k : Nat, k = 4 ∨ k = 6 ∨ k = 7 → rights.write (arg s + word (8*k)) 8
  slotTime : ∀ h, h < q.slots → rights.write (CtlIdontwant.entry (ring s) h) 8
  slotSize : ∀ h, h < q.slots → rights.write (CtlIdontwant.entry (ring s) h+8) 8
  slotData : ∀ h, h < q.slots → ∀ j : Nat, j < 32 → rights.write (CtlIdontwant.entry (ring s) h+16+word j) 1

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 | 109 => some (s.regs.rsi+16,8)
    | 4 => some (s.regs.rsi+56,8)
    | 5 => some (s.regs.rsi+24,8)
    | 10 | 98 | 125 => some (s.regs.rsi+32,8)
    | 13 => some (s.regs.rsi,8)
    | 15 | 32 | 128 => some (s.regs.rsi+8,8)
    | 24 | 65 => some (s.regs.rdi+s.regs.rdx,1)
    | 105 => some (s.regs.rsi+48,8)
    | 114 => some (s.regs.rsi+40,8)
    | 118 => some (s.regs.rdi+s.regs.rcx,1)
    | 132 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 9 => some (s.regs.rsi+56,8)
    | 100 => some (s.regs.rsi+32,8)
    | 113 => some (s.regs.rsi+48,8)
    | 115 => some (s.regs.r10,8)
    | 116 => some (s.regs.r10+8,8)
    | 119 => some (s.regs.r10,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 133)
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

def path : Block → List (Fin 133)
  | .noInput => [18,19,89,90,91,92,93]
  | .enter => [18,19,20,21]
  | .short => [22,23,87,88,90,91,92,93]
  | .advance => [22,23,24,25,26,27,28,29,30,31,32,33,34,35,36]
  | .terminal => [22,23,24,25,26,27,28,29,30,31,32,33,34]
  | .tenth => [22,23,24,25,26,27,37,38]
  | .overflow => [22,23,24,25,26,27,37,38,87,88,90,91,92,93]
  | .zero => [39,40,41,42,87,88,90,91,92,93]
  | .wireZero => [39,40,41,42,43,44,45,46,47,20,21]
  | .wireBytes => [39,40,41,42,43,44,45,46,47,48,49,20,21]
  | .wideShort => [39,40,41,42,43,44,45,46,47,48,49,50,51,59,60,61,87,88,90,91,92,93]
  | .wide => [39,40,41,42,43,44,45,46,47,48,49,50,51,59,60,61,62,63,64]
  | .narrowShort => [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,87,88,90,91,92,93]
  | .narrow => [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,63,64]
  | .unknown => [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,87,88,90,91,92,93]
  | .fixedMore => [65,66,67,68,69,70,71]
  | .fixedLast => [65,66,67,68,69,70,71,72,83,84,85,86]
  | .integer => [39,40,73,74,75,76,83,84,85,86]
  | .oversize => [39,40,73,74,75,76,77,78,79,87,88,90,91,92,93]
  | .slice => [39,40,73,74,75,76,77,78,79,80,81,82,85,86]

def event (b : Word) (s : Cpu) (q : Request) (n : Nat) (i : Fin 133) : Observation :=
  let read := match i.val with
    | 32 => some (arg s+8,8)
    | 24 | 65 => some (source q (ptr s)+word n,1)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,none⟩

def blockTrace (b : Word) (s : Cpu) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.pos)

end Libp2p.CtlIdontwant.X86_64
