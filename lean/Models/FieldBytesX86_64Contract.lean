import Models.FieldBytesX86_64
import Requirements.FieldBytes
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.FieldBytes.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 99, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def result (s : Cpu) (q : Request) := layout write s.mem (arg s) (reference q)
def owned (s : Cpu) (_q : Request) (a : Word) := Region (arg s) 16 a

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  codeExtent : base.toNat + image.length ≤ 2^64
  fields : Inputs s.mem.read (read s.mem) (ptr s) (arg s) q
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + word off ≠ ret s
  targets : ∀ i ∈ offsets, canonical (base+word i) = true
  retR : rights.read s.regs.rsp 8
  requestSpan : (ptr s).toNat + (q.offset+q.input.length) ≤ 2^64
  requestAlign : (ptr s).toNat % 8 = 0
  recordSpan : (arg s).toNat + 24 ≤ 2^64
  recordAlign : (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (ptr s) (q.offset+q.input.length) a ∧ ¬Region s.regs.rsp 8 a
  wanted : read s.mem (arg s+16) = q.wanted
  selector : rights.read (arg s+16) 8
  offset : rights.read (arg s) 8
  count : rights.read (arg s+8) 8
  body : ∀ i, i < q.input.length → rights.read (source q (ptr s)+word i) 1
  write0 : rights.write (arg s) 8
  write1 : rights.write (arg s+8) 8

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rsi,8)
    | 2 => some (s.regs.rsi+8,8)
    | 11 | 51 => some (s.regs.rdi+s.regs.rdx,1)
    | 87 => some (s.regs.rsi+16,8)
    | 90 => some (s.regs.rsi+8,8)
    | 98 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 95 => some (s.regs.rsi,8)
    | 96 => some (s.regs.rsi+8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 99)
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

def startPath : List (Fin 99) := [0,1,2,3,4]
def endPath : List (Fin 99) := [95,96,97,98]
def path : Block → List (Fin 99)
  | .noInput => [5,6,75,76,77,78,79]
  | .enter => [5,6,7,8]
  | .short => [9,10,73,74,76,77,78,79]
  | .advance => [9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | .terminal => [9,10,11,12,13,14,15,16,17,18,19,20]
  | .tenth => [9,10,11,12,13,14,23,24]
  | .overflow => [9,10,11,12,13,14,23,24,73,74,76,77,78,79]
  | .zero => [25,26,27,28,73,74,76,77,78,79]
  | .wireZero => [25,26,27,28,29,30,31,32,33,7,8]
  | .wireBytes => [25,26,27,28,29,30,31,32,33,34,35,7,8]
  | .wideShort => [25,26,27,28,29,30,31,32,33,34,35,36,37,45,46,47,73,74,76,77,78,79]
  | .wide => [25,26,27,28,29,30,31,32,33,34,35,36,37,45,46,47,48,49,50]
  | .narrowShort => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,73,74,76,77,78,79]
  | .narrow => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,49,50]
  | .unknown => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,73,74,76,77,78,79]
  | .fixedMore => [51,52,53,54,55,56,57]
  | .fixedLast => [51,52,53,54,55,56,57,58,69,70,71,72]
  | .integer => [25,26,59,60,61,62,69,70,71,72]
  | .oversize => [25,26,59,60,61,62,63,64,65,73,74,76,77,78,79]
  | .slice => [25,26,59,60,61,62,63,64,65,66,67,68,71,72]


def decidePath : Decision → List (Fin 99)
  | .absent => [80,81,93,94]
  | .skipScalar => [80,81,82,83,84,85,90,91,92,7,8]
  | .skipBytes => [80,81,82,83,84,85,86,87,88,89,90,91,92,7,8]
  | .hit => [80,81,82,83,84,85,86,87,88,89]

def event (b : Word) (s : Cpu) (q : Request) (n : Nat) (i : Fin 99) : Observation :=
  let read := match i.val with
    | 0 => some (arg s,8)
    | 2 => some (arg s+8,8)
    | 11 | 51 => some (source q (ptr s)+word n,1)
    | 87 => some (arg s+16,8)
    | 90 => some (arg s+8,8)
    | 98 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 95 => some (arg s,8)
    | 96 => some (arg s+8,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def blockTrace (b : Word) (s : Cpu) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.pos)
def roundTrace (b : Word) (s : Cpu) (q : Request) (r : Round) :=
  r.labels.flatMap (blockTrace b s q) ++ (decidePath r.decision).map (event b s q 0)
def events (b : Word) (s : Cpu) (q : Request) (xs : List Round) :=
  startPath.map (event b s q 0) ++ xs.flatMap (roundTrace b s q) ++ endPath.map (event b s q 0)

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ xs, Schedule q xs ∧ Segment r b s (events b s q xs) t ∧ t.rip = ret s

end Libp2p.FieldBytes.X86_64
