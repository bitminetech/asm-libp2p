import Models.MsTakeX86_64
import Requirements.MsTake
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.MsTake.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
abbrev actions (s : Cpu) := s.regs.rdx
abbrev put := Mem.write
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 62, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def data (s : Cpu) (q : Request) := fill put write s.mem (ptr s) q
def result (s : Cpu) (q : Request) := layout put write s.mem (ptr s) (actions s) q (reference q)
def owned (s : Cpu) (q : Request) (a : Word) :=
  Region (ptr s) (24+q.capacity) a ∨ Region (actions s) 40 a

structure Boundary (rights : Rights) (base : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  codeExtent : base.toNat + image.length ≤ 2^64
  fields : Inputs s.mem.read (read s.mem) (ptr s) (arg s) (actions s) q
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + word off ≠ ret s
  targets : ∀ i ∈ offsets, canonical (base+word i) = true
  retR : rights.read s.regs.rsp 8
  stateSpan : (ptr s).toNat + (24+q.capacity) ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  requestSpan : (arg s).toNat + (q.offset+q.incoming.length) ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  actionSpan : (actions s).toNat + 40 ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  buffers : ∀ a, Region (ptr s) (24+q.capacity) a → ¬Region (actions s) 40 a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (arg s) (q.offset+q.incoming.length) a ∧ ¬Region s.regs.rsp 8 a
  length : rights.read (ptr s+8) 8
  capacity : rights.read (actions s) 8
  offset : rights.read (actions s+8) 8
  count : rights.read (actions s+16) 8
  body : ∀ i, i < q.incoming.length → rights.read (source q (arg s)+word i) 1
  saved : ∀ i, i < q.capacity → rights.read (buffer (ptr s)+word i) 1
  copy : ∀ i, i < q.capacity → rights.write (buffer (ptr s)+word i) 1
  publish : rights.write (ptr s+8) 8
  width : rights.write (ptr s+16) 8
  taken : rights.write (actions s+24) 8
  outcome : rights.write (actions s+32) 8

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rdx+8,8)
    | 2 => some (s.regs.rdi+8,8)
    | 8 => some (s.regs.rsi+s.regs.r8,1)
    | 18 => some (s.regs.rdi+s.regs.r10+24,1)
    | 50 => some (s.regs.rdi+s.regs.r9+23,1)
    | 4 => some (s.regs.rdx+16,8)
    | 6 => some (s.regs.rdx,8)
    | 42 => some (s.regs.rdx,8)
    | 61 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 9 => some (s.regs.rdi+s.regs.r9+24,1)
    | 12 => some (s.regs.rdi+8,8)
    | 49 => some (s.regs.rdi+16,8)
    | 58 => some (s.regs.rdx+24,8)
    | 59 => some (s.regs.rdx+32,8)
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

def startPath : List (Fin 62) := [0,1,2,3]
def endPath : List (Fin 62) := [58,59,60,61]
def path : Block → List (Fin 62)
  | .empty => [4,5,55,56]
  | .full => [4,5,6,7,57]
  | .push => [4,5,6,7,8,9,10,11,12,13,14,15]
  | .short => [16,17]
  | .advance => [16,17,18,19,20,21,22,23,24,25,26,27,28]
  | .terminal => [16,17,18,19,20,21,22,23,29,30,31]
  | .tenth => [16,17,18,19,20,21,32,33]
  | .incomplete => [16,17,18,19,20,21,32,33,34,35,36,37,38]
  | .badTenth => [16,17,18,19,20,21,32,33,34,35,36,57]
  | .overflow => [16,17,18,19,20,21,32,33,34,35,36,37,38,39,57]
  | .zero => [40,41,57]
  | .tooLong => [40,41,42,43,44,45,57]
  | .waitMore => [40,41,42,43,44,45,46,47,48]
  | .newline => [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54]
  | .wrongEnd => [40,41,42,43,44,45,46,47,48,49,50,51,52,57]

def event (b : Word) (s : Cpu) (q : Request) (n index : Nat) (i : Fin 62) : Observation :=
  let read := match i.val with
    | 0 => some (actions s+8,8)
    | 2 => some (ptr s+8,8)
    | 8 => some (source q (arg s)+word n,1)
    | 18 => some (buffer (ptr s)+word index,1)
    | 50 => some (buffer (ptr s)+word (size q n-1),1)
    | 4 => some (actions s+16,8)
    | 6 => some (actions s,8)
    | 42 => some (actions s,8)
    | 61 => some (s.regs.rsp,8)
    | _ => none
  let write := match i.val with
    | 9 => some (buffer (ptr s)+word (size q n),1)
    | 12 => some (ptr s+8,8)
    | 49 => some (ptr s+16,8)
    | 58 => some (actions s+24,8)
    | 59 => some (actions s+32,8)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def blockTrace (b : Word) (s : Cpu) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.taken l.index)
def events (b : Word) (s : Cpu) (q : Request) (xs : List Label) :=
  startPath.map (event b s q 0 0) ++ xs.flatMap (blockTrace b s q) ++ endPath.map (event b s q 0 0)

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ xs, Schedule q xs ∧ Segment r b s (events b s q xs) t ∧ t.rip = ret s

end Libp2p.MsTake.X86_64
