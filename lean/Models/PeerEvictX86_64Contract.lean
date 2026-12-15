import Models.PeerEvictX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.PeerEvict.X86_64
open X86
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Region Observation Within)

def frame (s : Cpu) := s.regs.rsp - 16#64
def link (s : Cpu) := s.mem.readSize .q s.regs.rsp

def marked (s : Cpu) (q : Request) :=
  s.mem.writeSize .q s.regs.rcx (result q)

def spills (b : Val) (s : Cpu) (q : Request) :=
  (marked s q).writeSize .q (frame s) (b+105)

def expected (b : Val) (s : Cpu) (q : Request) :=
  reference (fun m a v => Mem.writeSize m .d a (v.setWidth 64)) (fun m => Mem.writeSize m .q)
    s.regs.rsi s.regs.rdx q (if selected q = none then marked s q else spills b s q)

def localBytes (s : Cpu) (a : Val) :=
  Region (frame s) 16 a ∨ Region s.regs.rcx 8 a

def slot (s : Cpu) (q : Request) (i : Nat) (a : Val) :=
  Region (peer s.regs.rdx i) 184 a ∨ Region (topicRow s.regs.rsi q i) q.row.span a

def changed (s : Cpu) (q : Request) (a : Val) :=
  localBytes s a ∨ ∃ i, selected q = some i ∧
    (Region (peer s.regs.rdx i + 4) 4 a ∨ Region (topicRow s.regs.rsi q i) q.row.span a)

def Protected (base : Val) (s : Cpu) (a : Val) :=
  ¬Region base image.length a ∧ ¬Region (base+192) PeerRelease.X86_64.image.length a ∧
  ¬Region s.regs.rdi 16 a ∧ ¬Region s.regs.rsp 8 a

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 29, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  loop : canonical (base + 21) = true
  dispatch : canonical (base + 69) = true
  upper : base.toNat + 192 + PeerRelease.X86_64.image.length ≤ 2^64
  fields : Fields (s.mem.readSize .q) s.regs.rdi q
  table : Table (fun a => (s.mem.readSize .d a).setWidth 32) (s.mem.readSize .q) s.regs.rdx q
  header : ∀ j < 2, rights.read (s.regs.rdi + BitVec.ofNat 64 (j * 8)) 8
  reads : ∀ i < q.count, let p := peer s.regs.rdx i
    rights.read (p+4) 4 ∧ rights.read (p+152) 8
  write : rights.write s.regs.rcx 8
  requestSpan : s.regs.rdi.toNat + 16 ≤ 2^64
  requestAlignment : s.regs.rdi.toNat % 8 = 0
  tableSpan : s.regs.rdx.toNat + q.count * 184 ≤ 2^64
  rowsSpan : s.regs.rsi.toNat + q.count * q.row.span ≤ 2^64
  outputSpan : s.regs.rcx.toNat + 8 ≤ 2^64
  outputAlignment : s.regs.rcx.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  space : 16 ≤ s.regs.rsp.toNat
  stack : rights.read (frame s) 8 ∧ rights.write (frame s) 8
  separate : ∀ a, localBytes s a → Protected base s a
  privateStack : ∀ a, Region (frame s) 16 a → ¬Region s.regs.rcx 8 a
  slotApart : ∀ i < q.count, ∀ a, slot s q i a → Protected base s a ∧ ¬ localBytes s a
  distinct : ∀ i < q.count, ∀ j < q.count, ∀ a, Region (peer s.regs.rdx i) 184 a →
    ¬Region (topicRow s.regs.rsi q j) q.row.span a
  peerSpan : ∀ i < q.count, let p := peer s.regs.rdx i
    p.toNat + 184 ≤ 2^64 ∧ p.toNat % 8 = 0 ∧ rights.write (p+4) 4
  rowSpan : ∀ i < q.count, let r := topicRow s.regs.rsi q i
    r.toNat + q.row.span ≤ 2^64 ∧ r.toNat % 8 = 0 ∧
    ∀ j < q.row.count, rights.write (PeerRelease.cell r j) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (link s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ link s
  leaf : PeerRelease.X86_64.ImageLoaded (base + 192) s.mem
  execLeaf : PeerRelease.X86_64.CodeRights rights (base + 192)
  branches : PeerRelease.X86_64.Branches (base + 192)
  target : canonical (base + 192) = true
  resumePC : canonical (base + 105) = true
  externalLeaf : ∀ off ∈ PeerRelease.X86_64.offsets, base + 192 + BitVec.ofNat 64 off ≠ link s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rdi+8,8)
    | 9 => some (s.regs.r11+4,4)
    | 11 => some (s.regs.r11+152,8)
    | 23 => some (s.regs.rdi,8)
    | 28 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 17 => some (s.regs.rcx,8)
    | 25 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 29)
      (pc : s.rip = b + BitVec.ofNat 64 offsets[i.val]!)
      (live : s.ms = none)
      (fetched : fetch b s = some instructions[i.val]!)
      (grant : permits r (observationAt s i.val))
      (exec : ∀ j : Fin instructions[i.val]!.len, r.execute (s.rip + BitVec.ofNat 64 j.val) 1)
      (rest : Segment r b (step instructions[i.val]! s) es t) :
      Segment r b s (observationAt s i.val :: es) t

def initial (b : Val) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,4,some (s.regs.rdi+8,8),none⟩,⟨b+8,6,none,none⟩,⟨b+14,7,none,none⟩]

def visit (b : Val) (s : Cpu) (q : Request) (i : Nat) : List Observation :=
  let p := peer s.regs.rdx i
  [⟨b+21,4,none,none⟩,⟨b+25,2,none,none⟩,⟨b+27,4,none,none⟩,⟨b+31,7,none,none⟩,⟨b+38,3,none,none⟩,⟨b+41,5,some (p+4,4),none⟩,⟨b+46,2,none,none⟩] ++
    if retained q i then
      [⟨b+48,7,some (p+152,8),none⟩,⟨b+55,3,none,none⟩,⟨b+58,2,none,none⟩] ++
        if (q.entry i).expires ≤ expiry q (winner q (i+1)) then [⟨b+60,3,none,none⟩,⟨b+63,4,none,none⟩,⟨b+67,2,none,none⟩] else []
    else []

def scan (b : Val) (s : Cpu) (q : Request) : Nat → List Observation
  | 0 => []
  | i+1 => visit b s q i ++ scan b s q i

def dispatch (b : Val) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+21,4,none,none⟩,⟨b+25,2,none,none⟩] ++ [⟨b+69,3,none,some (s.regs.rcx,8)⟩,⟨b+72,4,none,none⟩,⟨b+76,2,none,none⟩] ++
  if selected q = none then [] else [⟨b+78,4,none,none⟩,⟨b+82,7,none,none⟩,⟨b+89,3,none,none⟩,⟨b+92,4,some (s.regs.rdi,8),none⟩,⟨b+96,4,none,none⟩,⟨b+100,5,none,some (frame s,8)⟩]

def before (b : Val) (s : Cpu) (q : Request) :=
  initial b s ++ scan b s q q.count ++ dispatch b s q

def afterCall (b : Val) (s : Cpu) : List Observation := [⟨b+105,2,none,none⟩,⟨b+107,4,none,none⟩,⟨b+111,1,some (s.regs.rsp,8),none⟩]

def leafTrace (b : Val) (s : Cpu) (q : Request) (i : Nat) :=
  PeerRelease.X86_64.publicTrace (b+192) s.regs.rdi (topicRow s.regs.rsi q i) (peer s.regs.rdx i)
    (frame s) q.row

def middle (b : Val) (s : Cpu) (q : Request) :=
  ((selected q).map (leafTrace b s q)).getD []

def events (b : Val) (s : Cpu) (q : Request) :=
  before b s q ++ middle b s q ++ afterCall b s

def Invoke (r : Rights) (b : Val) (s u v : Cpu) (q : Request) : Prop :=
  (selected q = none ∧ v = u) ∨
  ∃ i, selected q = some i ∧ PeerRelease.X86_64.Boundary r (b+192) u q.row ∧
    u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = topicRow s.regs.rsi q i ∧
    u.regs.rdx = peer s.regs.rdx i ∧ link u = b+105 ∧
    PeerRelease.X86_64.FirstReturn r (b+192) (b+105) u (middle b s q) v

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) : Prop :=
  ∃ u v, Segment r b s (before b s q) u ∧ Invoke r b s u v q ∧ v.rip = b+105 ∧
    Segment r b v (afterCall b s) t

def Frame (s t : Cpu) : Prop :=
  t.rip = link s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Preserved s t

def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬changed s q a → t.mem.read a = s.mem.read a

end Libp2p.PeerEvict.X86_64
