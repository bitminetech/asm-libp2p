import Models.SeenFindX86_64
import Requirements.IdxFindX86_64Equal

namespace Libp2p.SeenFind.X86_64
open X86
open IdxFind (Request DataAt cell record proposal SameLayout)
open IdxFind.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Region Observation Within)

def frame (s : Cpu) := s.regs.rsp - 32#64
def link (s : Cpu) := s.mem.readSize .q s.regs.rsp

def spills (b : Val) (s : Cpu) :=
  let p := frame s
  ((s.mem.writeSize .q (p+8) s.regs.rsi).writeSize .q (p+16) s.regs.rdx).writeSize .q p (b+18)

def expected (b : Val) (s : Cpu) (q : Request) :=
  let out := s.regs.rdx
  ((spills b s).writeSize .q out (IdxFind.reference q)).writeSize .q out (reference q)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 15, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid .seen q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  branches : IdxFind.X86_64.Branches (base - 112)
  upper : base.toNat + image.length ≤ 2^64
  query : s.regs.rsi.toNat + 80 ≤ 2^64
  job : s.regs.rdi.toNat + q.extent ≤ 2^64
  output : s.regs.rdx.toNat + 8 ≤ 2^64
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  alignedQuery : s.regs.rsi.toNat % 8 = 0
  alignedJob : s.regs.rdi.toNat % 8 = 0
  alignedOutput : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  data : DataAt (s.mem.readSize .q) (fun a => (s.mem.readSize .d a).setWidth 32) s.mem.read s.regs.rdi s.regs.rsi q
  header : ∀ j < 6, rights.read (s.regs.rsi + BitVec.ofNat 64 (j * 8)) 8
  slot : ∀ i, rights.read (cell s.regs.rdi q i) 4
  input : ∀ j < q.count, rights.read (proposal s.regs.rsi q + BitVec.ofNat 64 j) 1
  row : ∀ i < q.entries.length, let p := record s.regs.rdi q i
    rights.read p 8 ∧ ∀ j < 32, rights.read (p + 8 + BitVec.ofNat 64 j) 1
  readReturn : rights.read s.regs.rsp 8
  write : rights.write s.regs.rdx 8
  canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ s.mem.readSize .q s.regs.rsp
  separate : ∀ a, Region s.regs.rdx 8 a →
    ¬Region base image.length a ∧ ¬Region (base - 112) IdxFind.X86_64.image.length a ∧ ¬Region s.regs.rsi 80 a ∧
      ¬Region s.regs.rdi q.extent a ∧ ¬Region s.regs.rsp 8 a

  leaf : IdxFind.X86_64.ImageLoaded (base - 112) s.mem
  execLeaf : IdxFind.X86_64.CodeRights rights (base - 112)
  lower : 112 ≤ base.toNat
  target : canonical (base - 112) = true
  resumePC : canonical (base + 18) = true
  externalLeaf : ∀ off ∈ IdxFind.X86_64.offsets, base - 112 + BitVec.ofNat 64 off ≠ link s
  space : 32 ≤ s.regs.rsp.toNat
  resultReadable : rights.read s.regs.rdx 8
  stack : ∀ i < 3, let a := frame s + BitVec.ofNat 64 (8*i)
    rights.read a 8 ∧ rights.write a 8
  privateStack : ∀ a, Region (frame s) 32 a →
    ¬Region base image.length a ∧ ¬Region (base - 112) IdxFind.X86_64.image.length a ∧
    ¬Region s.regs.rdi q.extent a ∧ ¬Region s.regs.rsi 80 a ∧
    ¬Region s.regs.rdx 8 a ∧ ¬Region s.regs.rsp 8 a

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 4 | 14 => some (s.regs.rsp, 8)
    | 5 => some (s.regs.rsp+8, 8)
    | 6 => some (s.regs.rdx, 8)
    | 7 => some (s.regs.rsi+24, 8)
    | 9 => some (s.regs.rsi+16, 8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp, 8)
    | 2 => some (s.regs.rsp+8, 8)
    | 3 => some (s.regs.rsp-8, 8)
    | 12 => some (s.regs.rdx, 8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 15)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def before (b sp : Val) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,4,none,some (sp+8,8)⟩,⟨b+8,5,none,some (sp+16,8)⟩,
   ⟨b+13,5,none,some (sp,8)⟩]

def afterCall (b sp query out ret : Val) : List Observation :=
  [⟨b+18,4,some (sp+8,8),none⟩,⟨b+22,5,some (sp+16,8),none⟩,
   ⟨b+27,3,some (out,8),none⟩,⟨b+30,4,some (query+24,8),none⟩,
   ⟨b+34,4,none,none⟩,⟨b+38,4,some (query+16,8),none⟩,
   ⟨b+42,4,none,none⟩,⟨b+46,4,none,none⟩,⟨b+50,3,none,some (out,8)⟩,
   ⟨b+53,4,none,none⟩,⟨b+57,1,some (ret,8),none⟩]

def inner (b : Val) (s : Cpu) (q : Request) :=
  IdxFind.X86_64.publicTrace (b-112) s.regs.rdi s.regs.rsi s.regs.rdx (frame s) q

def events (b : Val) (s : Cpu) (q : Request) :=
  before b (frame s) ++ inner b s q ++ afterCall b (frame s) s.regs.rsi s.regs.rdx s.regs.rsp

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) : Prop :=
  ∃ u v, Segment r b s (before b (frame s)) u ∧
    IdxFind.X86_64.Boundary r (b-112) u q ∧ link u = b+18 ∧
    IdxFind.X86_64.FirstReturn r (b-112) (b+18) u (inner b s q) v ∧
    v.rip = b+18 ∧ Segment r b v (afterCall b (frame s) s.regs.rsi s.regs.rdx s.regs.rsp) t

def Frame (s t : Cpu) : Prop :=
  t.rip = link s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Preserved s t

def Footprint (s t : Cpu) : Prop :=
  ∀ a, ¬Region (frame s) 32 a → ¬Region s.regs.rdx 8 a → t.mem.read a = s.mem.read a

end Libp2p.SeenFind.X86_64
