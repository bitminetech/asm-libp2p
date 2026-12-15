import Models.ConnOutX86_64
import Requirements.MsPutX86_64Equal
import Requirements.NoiseOutX86_64Equal

namespace Libp2p.ConnOut.X86_64
open X86
open MsPut.X86_64 (Rights store)
open VarintPut.X86_64 (Observation Region)

def frame (s : Cpu) := s.regs.rsp - 168#64
def slot (s : Cpu) := frame s - 8
def link (s : Cpu) := s.mem.readSize .q s.regs.rsp
def spill (s : Cpu) := s.mem.writeSize .q (frame s) s.regs.rdi
def saved (b : Val) (s : Cpu) := (spill s).writeSize .q (slot s) (b+24)
def stage (b : Val) (s : Cpu) (q : Request) :=
  MsPut.referenceLayout Mem.write store (frame s+16) q.message (saved b s)
def pending (b : Val) (s : Cpu) (q : Request) := (stage b s q).writeSize .q (slot s) (b+43)
def booked (b : Val) (s : Cpu) (q : Request) :=
  book store s.regs.rdi q (pending b s q) (some (frame s+8))
def expected (b : Val) (s : Cpu) (q : Request) :=
  reference store Mem.write s.regs.rdi q (pending b s q) (some (frame s+8))

def stackByte (s : Cpu) (a : Val) := Region (frame s) 168 a ∨ Region (slot s) 8 a
def connByte (s : Cpu) := Region s.regs.rdi 1680
def updates (s : Cpu) (q : Request) (a : Val) :=
  fits q ∧ (Region (s.regs.rdi+152) 8 a ∨ (q.transport = false ∧ Region (s.regs.rdi+1624) 8 a) ∨
    Region (dest s.regs.rdi q) q.message.total a)
def changed (s : Cpu) (q : Request) (a : Val) := stackByte s a ∨ updates s q a
def Protected (b : Val) (s : Cpu) (q : Request) (a : Val) :=
  ¬Region b image.length a ∧ ¬Region (b-1648) MsPut.X86_64.image.length a ∧
  ¬Region (b-15328) NoiseOut.X86_64.image.length a ∧ ¬Region s.regs.rdx 16 a ∧
  ¬Region s.regs.rsi q.message.span a ∧ ¬Region s.regs.rsp 8 a

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 26, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (r : Rights) (b : Val) (s : Cpu) (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded b s.mem
  ms : MsPut.X86_64.ImageLoaded (b-1648) s.mem
  noise : NoiseOut.X86_64.ImageLoaded (b-15328) s.mem
  entry : s.rip = b
  live : s.ms = none
  code : CodeRights r b
  encoder : MsPut.X86_64.CodeRights r (b-1648)
  branches : MsPut.X86_64.Branches (b-1648)
  reservation : ∀ i < NoiseOut.X86_64.image.length, r.execute (b-15328+BitVec.ofNat 64 i) 1
  lower : 15328 ≤ b.toNat
  upper : b.toNat + image.length ≤ 2^64
  canon : ∀ a, Region b image.length a ∨ Region (b-1648) MsPut.X86_64.image.length a ∨
    Region (b-15328) NoiseOut.X86_64.image.length a ∨ stackByte s a ∨ connByte s a ∨
    Region s.regs.rsp 8 a ∨ Region s.regs.rdx 16 a ∨ Region s.regs.rsi q.message.span a →
    canonical a = true
  data : Inputs (s.mem.readSize .q) s.mem.read s.regs.rdi s.regs.rsi s.regs.rdx q
  connSpan : s.regs.rdi.toNat + 1680 ≤ 2^64
  connAlign : s.regs.rdi.toNat % 8 = 0
  sourceSpan : s.regs.rsi.toNat + q.message.span ≤ 2^64
  sourceAlign : s.regs.rsi.toNat % 8 = 0
  sliceSpan : s.regs.rdx.toNat + 16 ≤ 2^64
  sliceAlign : s.regs.rdx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  space : 176 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 < 2^64
  rw : ∀ a n, (∀ j < n, stackByte s (address a j) ∨ connByte s (address a j)) →
    r.read a n ∧ r.write a n
  header : r.read s.regs.rdx 8 ∧ r.read (s.regs.rdx+8) 8
  body : ∀ i < q.message.count, r.read (address (MsPut.source s.regs.rsi q.message) i) 1
  separate : ∀ a, stackByte s a ∨ connByte s a → Protected b s q a
  privateStack : ∀ a, stackByte s a → ¬connByte s a
  readReturn : r.read s.regs.rsp 8
  canonicalRet : canonical (link s) = true
  externalReturn : ∀ a, Region b image.length a ∨ Region (b-1648) MsPut.X86_64.image.length a ∨
    Region (b-15328) NoiseOut.X86_64.image.length a → a ≠ link s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 | 11 => some (s.regs.rsp,8)
    | 12 => some (s.regs.rsp+8,8)
    | 16 => some (s.regs.rsp+16,8)
    | 20 => some (s.regs.rsi+s.regs.rdx,1)
    | 25 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 4 | 8 => some (s.regs.rsp-8,8)
    | 21 => some (s.regs.r9+s.regs.rdx,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 26)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def initial (b : Val) (s : Cpu) : List Observation :=
  [⟨b,7,none,none⟩,⟨b+7,4,none,some (frame s,8)⟩,⟨b+11,3,none,none⟩,
    ⟨b+14,5,none,none⟩,⟨b+19,5,none,some (slot s,8)⟩]

def between (b : Val) (s : Cpu) : List Observation :=
  [⟨b+24,4,some (frame s,8),none⟩,⟨b+28,5,none,none⟩,⟨b+33,5,none,none⟩,
    ⟨b+38,5,none,some (slot s,8)⟩]

def branchTrace (b : Val) : List Observation := [⟨b+43,3,none,none⟩,⟨b+46,2,none,none⟩]

def prepare (b : Val) (s : Cpu) : List Observation :=
  [⟨b+48,4,some (frame s,8),none⟩,⟨b+52,5,some (frame s+8,8),none⟩,⟨b+57,7,none,none⟩,
   ⟨b+64,3,none,none⟩,⟨b+67,5,none,none⟩,⟨b+72,5,some (frame s+16,8),none⟩,⟨b+77,5,none,none⟩]

def copying (b src dst : Val) (i : Nat) : Nat → List Observation
  | 0 => [⟨b+82,3,none,none⟩,⟨b+85,2,none,none⟩]
  | n+1 => [⟨b+82,3,none,none⟩,⟨b+85,2,none,none⟩,⟨b+87,5,some (address src i,1),none⟩,
      ⟨b+92,4,none,some (address dst i,1)⟩,⟨b+96,4,none,none⟩,⟨b+100,2,none,none⟩] ++
      copying b src dst (i+1) n

def restore (b : Val) (s : Cpu) : List Observation :=
  [⟨b+102,7,none,none⟩,⟨b+109,1,some (s.regs.rsp,8),none⟩]

def afterCall (b : Val) (s : Cpu) (q : Request) : List Observation :=
  branchTrace b ++ (if fits q then prepare b s ++ copying b (frame s+24)
    (dest s.regs.rdi q) 0 q.message.total else []) ++ restore b s

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) : Prop :=
  ∃ a u c v, Segment r b s (initial b s) a ∧ MsPut.X86_64.Boundary r (b-1648) a q.message ∧
    MsPut.X86_64.Run r (b-1648) a u q.message ∧ Segment r b u (between b s) c ∧
    NoiseOut.X86_64.Entry (b-15328) c ∧ NoiseOut.X86_64.Run (b-15328) c v ∧
    Segment r b v (afterCall b s q) t

def Kept (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
  t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = link s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none

def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬ changed s q a → t.mem.read a = s.mem.read a

end Libp2p.ConnOut.X86_64
