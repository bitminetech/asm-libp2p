import Requirements.HeapFree
import Models.StreamResetX86_64
import Requirements.StreamReset
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.StreamReset.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 32
def slot (s : Cpu) := s.regs.rsp - 24
def localBytes (s : Cpu) := Region (frame s) 32
def stateBytes (s : Cpu) (q : Request) := Region s.regs.rdi q.heap.extent
def owned (s : Cpu) (q : Request) (a : Val) := localBytes s a ∨ stateBytes s q a
def initialFrame (s : Cpu) := write s.mem (slot s+8) s.regs.rdi
def spills (s : Cpu) (q : Request) := write (initialFrame s) (slot s+16) (record s.regs.rdi q)
def marshal (b : Val) (s : Cpu) (m : Mem) (off : Val) := write (write m (slot s) off) (frame s) (b+50)
def result (b : Val) (s : Cpu) (q : Request) :=
  reference write (marshal b s) s.regs.rdi q q.nodes (spills s q)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 25, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  callee : HeapFree.X86_64.ImageLoaded (base-36400) s.mem
  leafCode : HeapFree.X86_64.CodeRights rights (base-36400)
  lower : 36400 ≤ base.toNat
  canonicalLeaf : canonical (base-36400) = true
  canonicalNext : canonical (base+50) = true
  loopTarget : canonical (base+20) = true
  exitTarget : canonical (base+62) = true
  c77 : canonical (base-36400+77#64) = true
  c127 : canonical (base-36400+127#64) = true
  c130 : canonical (base-36400+130#64) = true
  c141 : canonical (base-36400+141#64) = true
  c161 : canonical (base-36400+161#64) = true
  c195 : canonical (base-36400+195#64) = true
  c198 : canonical (base-36400+198#64) = true
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  input : rights.read s.regs.rsi 8
  requestSpan : s.regs.rsi.toNat + 8 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  grants : ∀ i, HeapFree.Slot q.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  stateSpan : s.regs.rdi.toNat + q.heap.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  space : 32 ≤ s.regs.rsp.toNat
  stack : ∀ a, a = frame s ∨ a = slot s ∨ a = slot s + 8 ∨ a = slot s + 16 → rights.read a 8 ∧ rights.write a 8
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (base-36400) HeapFree.X86_64.image.length a ∧ ¬Region s.regs.rsi 8 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 2 => some (s.regs.rsi,8)
    | 5 => some (s.regs.rcx+88,8)
    | 8 => some (s.regs.rdi+s.regs.rdx,8)
    | 13 => some (s.regs.rsp+8,8)
    | 14 => some (s.regs.rsp+16,8)
    | 19 => some (s.regs.rcx+24,8)
    | 24 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp+8,8)
    | 4 => some (s.regs.rsp+16,8)
    | 9 => some (s.regs.rcx+88,8)
    | 10 => some (s.regs.rsp,8)
    | 12 => some (s.regs.rsp-8,8)
    | 16 => some (s.regs.rcx+96,8)
    | 18 => some (s.regs.rcx+104,8)
    | 22 => some (s.regs.rcx+24,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 25)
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

def entry (b : Val) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,5,none,some (slot s+8,8)⟩,⟨b+9,3,some (s.regs.rsi,8),none⟩,
   ⟨b+12,3,none,none⟩,⟨b+15,5,none,some (slot s+16,8)⟩]
def before (b : Val) (s : Cpu) (q : Request) (h : Node) : List Observation :=
  let a := record s.regs.rdi q
  [⟨b+20,4,some (a+88,8),none⟩,⟨b+24,4,none,none⟩,⟨b+28,2,none,none⟩,
   ⟨b+30,4,some (s.regs.rdi+h.offset,8),none⟩,⟨b+34,4,none,some (a+88,8)⟩,
   ⟨b+38,4,none,some (slot s,8)⟩,⟨b+42,3,none,none⟩,⟨b+45,5,none,some (frame s,8)⟩]
def resume (b : Val) (s : Cpu) : List Observation :=
  [⟨b+50,5,some (slot s+8,8),none⟩,⟨b+55,5,some (slot s+16,8),none⟩,⟨b+60,2,none,none⟩]
def exitPath (b : Val) (s : Cpu) (q : Request) : List Observation :=
  let a := record s.regs.rdi q
  [⟨b+20,4,some (a+88,8),none⟩,⟨b+24,4,none,none⟩,⟨b+28,2,none,none⟩,
   ⟨b+62,4,none,some (a+96,8)⟩,⟨b+66,2,none,none⟩,⟨b+68,4,none,some (a+104,8)⟩,
   ⟨b+72,4,some (a+24,8),none⟩,⟨b+76,4,none,none⟩,⟨b+80,7,none,none⟩,
   ⟨b+87,4,none,some (a+24,8)⟩,⟨b+91,4,none,none⟩,⟨b+95,1,some (s.regs.rsp,8),none⟩]
def middle (b : Val) (s : Cpu) (h : Node) :=
  HeapFree.X86_64.path (b-36400) s.regs.rdi (slot s) (frame s) h

def visits (b : Val) (s : Cpu) (q : Request) : List Node → List Observation
  | [] => exitPath b s q
  | h::xs => before b s q h ++ middle b s h ++ resume b s ++ visits b s q xs

def events (b : Val) (s : Cpu) (q : Request) := entry b s ++ visits b s q q.nodes

def Loop (r : Rights) (b : Val) (s : Cpu) (q : Request) : List Node → Cpu → Cpu → Prop
  | [], m, t => Segment r b m (exitPath b s q) t
  | h::xs, m, t => ∃ u v w, Segment r b m (before b s q h) u ∧
    HeapFree.X86_64.Boundary r (b-36400) u h ∧
    u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = slot s ∧ u.regs.rsp = frame s ∧ ret u = b+50 ∧
    HeapFree.X86_64.Segment r (b-36400) u (middle b s h) v ∧
    Segment r b v (resume b s) w ∧ Loop r b s q xs w t

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u, Segment r b s (entry b s) u ∧ Loop r b s q q.nodes u t

end Libp2p.StreamReset.X86_64
