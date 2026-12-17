import Requirements.BehaviourPenaltyX86_64Equal
import Models.CtlExtensionsX86_64
import Requirements.CtlExtensions
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.CtlExtensions.X86_64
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
  ∀ i : Fin 105, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def result (s : Cpu) (q : Request) := reference .x86_64 write (arg s) q s.mem
def owned (s : Cpu) (_q : Request) (a : Word) := Region (arg s) 40 a

def Ready (base : Word) (s t : Cpu) (_q : Request) :=
  t.mem = s.mem ∧ t.rip = base+427 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
  t.regs.rdi = s.regs.rsi + 32 ∧ t.regs.rsi = s.regs.rsi + 24 ∧ Kept s t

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
  recordSpan : (arg s).toNat + 40 ≤ 2^64
  recordAlign : (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (ptr s) (q.offset+q.input.length) a ∧ ¬Region s.regs.rsp 8 a
  bodyImage : BehaviourPenalty.X86_64.ImageLoaded (base+427) s.mem
  update : repeated q → ∀ t, Ready base s t q → BehaviourPenalty.X86_64.Entry (base+427) t
  updateRights : repeated q → rights.read (s.regs.rsi+24) 8 ∧
    rights.read (s.regs.rsi + 32) 8 ∧ rights.write (s.regs.rsi + 32) 8
  updateCode : ∀ i : Fin 51, rights.execute (base+427+word i.val) 1
  unit : read s.mem (arg s+24) = 1
  counter : read s.mem (arg s+32) = q.counter
  flags : read s.mem (arg s+16) = q.flags
  selector : rights.read (arg s+16) 8
  offset : rights.read (arg s) 8
  count : rights.read (arg s+8) 8
  body : ∀ i, i < q.input.length → rights.read (source q (ptr s)+word i) 1
  writeFlags : rights.write (arg s+16) 8

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 | 94 => some (s.regs.rsi+16,8)
    | 5 => some (s.regs.rsi,8)
    | 7 | 24 | 91 => some (s.regs.rsi+8,8)
    | 16 | 57 => some (s.regs.rdi+s.regs.rdx,1)
    | 101 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 99 => some (s.regs.rsi+16,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)


inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 105)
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

def startPath : List (Fin 105) := [0,1,2,3,4,5,6,7,8,9]
def penaltyPath : List (Fin 105) := [0,1,2,3,102,103,104]
def endPath (v : Word) : List (Fin 105) :=
  [94,95,96] ++ (if v = 0 then [] else [97]) ++ [98,99,100,101]
def path : Block → List (Fin 105)
  | .noInput => [10,11,81,82,83,84,85]
  | .enter => [10,11,12,13]
  | .short => [14,15,79,80,82,83,84,85]
  | .advance => [14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]
  | .terminal => [14,15,16,17,18,19,20,21,22,23,24,25,26]
  | .tenth => [14,15,16,17,18,19,29,30]
  | .overflow => [14,15,16,17,18,19,29,30,79,80,82,83,84,85]
  | .zero => [31,32,33,34,79,80,82,83,84,85]
  | .wireZero => [31,32,33,34,35,36,37,38,39,12,13]
  | .wireBytes => [31,32,33,34,35,36,37,38,39,40,41,12,13]
  | .wideShort => [31,32,33,34,35,36,37,38,39,40,41,42,43,51,52,53,79,80,82,83,84,85]
  | .wide => [31,32,33,34,35,36,37,38,39,40,41,42,43,51,52,53,54,55,56]
  | .narrowShort => [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,79,80,82,83,84,85]
  | .narrow => [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,55,56]
  | .unknown => [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,79,80,82,83,84,85]
  | .fixedMore => [57,58,59,60,61,62,63]
  | .fixedLast => [57,58,59,60,61,62,63,64,75,76,77,78]
  | .integer => [31,32,65,66,67,68,75,76,77,78]
  | .oversize => [31,32,65,66,67,68,69,70,71,79,80,82,83,84,85]
  | .slice => [31,32,65,66,67,68,69,70,71,72,73,74,77,78]

def decidePath : Decision → List (Fin 105)
  | .absent => [86,87]
  | .skip => [86,87,88,89,91,92,93,12,13]
  | .remember => [86,87,88,89,90,91,92,93,12,13]

def event (b : Word) (s : Cpu) (q : Request) (n : Nat) (i : Fin 105) : Observation :=
  let read := match i.val with
    | 0 | 94 => some (arg s+16,8)
    | 5 => some (arg s,8)
    | 7 | 24 | 91 => some (arg s+8,8)
    | 16 | 57 => some (source q (ptr s)+word n,1)
    | 101 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 99 => some (arg s+16,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def blockTrace (b : Word) (s : Cpu) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.pos)
def roundTrace (b : Word) (s : Cpu) (q : Request) (r : Round) :=
  r.labels.flatMap (blockTrace b s q) ++ (decidePath r.decision).map (event b s q 0)
def events (b : Word) (s : Cpu) (q : Request) (xs : List Round) :=
  startPath.map (event b s q 0) ++ xs.flatMap (roundTrace b s q) ++ (endPath (lastValue q)).map (event b s q 0)

def ScanRun (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ xs, Schedule q xs ∧ Segment r b s (events b s q xs) t ∧ t.rip = ret s

end Libp2p.CtlExtensions.X86_64
