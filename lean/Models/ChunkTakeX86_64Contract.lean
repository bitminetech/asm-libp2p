import Requirements.HeapFree
import Models.ChunkTakeX86_64
import Requirements.ChunkTake
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.ChunkTake.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 16
def slot (s : Cpu) := s.regs.rsp - 8
def localBytes (s : Cpu) := Region (frame s) 16
def stateBytes (s : Cpu) (q : Request) := Region s.regs.rdi q.heap.extent
def transport (s : Cpu) (q : Request) := Region (dest s.regs.rdx q) (count q).toNat
def owned (s : Cpu) (q : Request) (a : Val) := localBytes s a ∨ stateBytes s q a ∨ Region (s.regs.rsi+8) 8 a ∨ transport s q a
def copied (s : Cpu) (q : Request) :=
  copy s.mem.read Mem.write (source s.regs.rdi q) (dest s.regs.rdx q) s.mem (count q).toNat
def updated (s : Cpu) (q : Request) :=
  advance write s.regs.rdi s.regs.rsi q (copied s q)
def removed (s : Cpu) (q : Request) := detach write s.regs.rdi q (updated s q)
def saved (b : Val) (s : Cpu) (q : Request) := write (removed s q) (frame s) (b+137)
def result (b : Val) (s : Cpu) (q : Request) :=
  reference s.mem.read Mem.write write (fun m => write m (frame s) (b+137)) s.regs.rdi s.regs.rsi s.regs.rdx q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 44, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  callee : HeapFree.X86_64.ImageLoaded (base-42752) s.mem
  leafCode : HeapFree.X86_64.CodeRights rights (base-42752)
  lower : 42752 ≤ base.toNat
  canonicalLeaf : canonical (base-42752) = true
  canonicalNext : canonical (base+137) = true
  c77 : canonical (base-42752+77#64) = true
  c127 : canonical (base-42752+127#64) = true
  c130 : canonical (base-42752+130#64) = true
  c141 : canonical (base-42752+141#64) = true
  c161 : canonical (base-42752+161#64) = true
  c195 : canonical (base-42752+195#64) = true
  c198 : canonical (base-42752+198#64) = true
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  c33 : canonical (base+33) = true
  c50 : canonical (base+50) = true
  c73 : canonical (base+73) = true
  c115 : canonical (base+115) = true
  c132 : canonical (base+132) = true
  sourceRead : ∀ j < (count q).toNat, rights.read (source s.regs.rdi q+word j) 1
  dstWrite : ∀ j < (count q).toNat, rights.write (dest s.regs.rdx q+word j) 1
  slotRead : rights.read (s.regs.rsi+16) 8
  shiftRead : rights.read (s.regs.rsi+24) 8
  limitRead : rights.read (s.regs.rsi+8) 8
  reportWrite : rights.write (s.regs.rsi+8) 8
  input : rights.read s.regs.rsi 8
  grants : ∀ i, HeapFree.Slot q.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 32 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  stateSpan : s.regs.rdi.toNat + q.heap.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  space : 16 ≤ s.regs.rsp.toNat
  stack : ∀ a, a = frame s ∨ a = slot s → rights.read a 8 ∧ rights.write a 8
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬Region (s.regs.rsi+8) 8 a
  outAlign : s.regs.rdx.toNat % 8 = 0
  outSpan : s.regs.rdx.toNat + q.shift + (count q).toNat ≤ 2^64
  sourceSpan : ∀ j < (count q).toNat, stateBytes s q (source s.regs.rdi q+word j)
  apart : ∀ a, transport s q a → ¬stateBytes s q a ∧ ¬localBytes s a ∧ ¬Region (s.regs.rsi+8) 8 a
  otherFields : ∀ a, owned s q a → ¬Region (s.regs.rsi+16) 8 a ∧ ¬Region (s.regs.rsi+24) 8 a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (base-42752) HeapFree.X86_64.image.length a ∧ ¬Region s.regs.rsi 8 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi,8)
    | 3 | 28 => some (s.regs.rcx+8,8)
    | 4 => some (s.regs.rcx+16,8)
    | 6 => some (s.regs.rsi+8,8)
    | 10 => some (s.regs.rsi+24,8)
    | 17 => some (s.regs.r8,1)
    | 23 => some (s.regs.rsi+16,8)
    | 25 => some (s.regs.r8+104,8)
    | 36 => some (s.regs.rcx,8)
    | 43 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 18 => some (s.regs.rdx,1)
    | 29 => some (s.regs.rsi+8,8)
    | 30 => some (s.regs.rcx+16,8)
    | 31 => some (s.regs.r8+104,8)
    | 37 => some (s.regs.r8+88,8)
    | 40 => some (s.regs.r8+96,8)
    | 41 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 44)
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

def initial (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,3,some (s.regs.rsi,8),none⟩,
   ⟨b+7,3,none,none⟩,
   ⟨b+10,4,some (chunk s.regs.rdi q+8,8),none⟩,
   ⟨b+14,4,some (chunk s.regs.rdi q+16,8),none⟩,
   ⟨b+18,3,none,none⟩,
   ⟨b+21,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+25,3,none,none⟩,
   ⟨b+28,2,none,none⟩]

def clamp (b : Word) : List Observation :=
  [⟨b+30,3,none,none⟩]

def prepareCopy (b : Word) (s : Cpu) : List Observation :=
  [⟨b+33,4,some (s.regs.rsi+24,8),none⟩,
   ⟨b+37,3,none,none⟩,
   ⟨b+40,4,none,none⟩,
   ⟨b+44,3,none,none⟩,
   ⟨b+47,3,none,none⟩]

def copyStep (b : Word) (src dst : Word) : List Observation :=
  [⟨b+50,3,none,none⟩,
   ⟨b+53,2,none,none⟩,
   ⟨b+55,4,some (src,1),none⟩,
   ⟨b+59,3,none,some (dst,1)⟩,
   ⟨b+62,3,none,none⟩,
   ⟨b+65,3,none,none⟩,
   ⟨b+68,3,none,none⟩,
   ⟨b+71,2,none,none⟩]

def book (b : Word) : List Observation :=
  [⟨b+50,3,none,none⟩,
   ⟨b+53,2,none,none⟩]

def commitHead (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+73,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+77,3,none,none⟩,
   ⟨b+80,4,some (stream s.regs.rdi q+104,8),none⟩,
   ⟨b+84,3,none,none⟩,
   ⟨b+87,3,none,none⟩,
   ⟨b+90,4,some (chunk s.regs.rdi q+8,8),none⟩,
   ⟨b+94,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+98,4,none,some (chunk s.regs.rdi q+16,8)⟩,
   ⟨b+102,4,none,some (stream s.regs.rdi q+104,8)⟩,
   ⟨b+106,3,none,none⟩,
   ⟨b+109,2,none,none⟩]

def partialHead (b : Word) : List Observation :=
  [⟨b+111,2,none,none⟩,
   ⟨b+113,2,none,none⟩]

def removeHead (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+115,3,some (chunk s.regs.rdi q,8),none⟩,
   ⟨b+118,4,none,some (stream s.regs.rdi q+88,8)⟩,
   ⟨b+122,4,none,none⟩,
   ⟨b+126,2,none,none⟩]

def clearTail (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+128,4,none,some (stream s.regs.rdi q+96,8)⟩]

def releasePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+132,5,none,some (frame s,8)⟩]

def afterCall (b : Word) (s : Cpu) : List Observation :=
  [⟨b+137,4,none,none⟩,
   ⟨b+141,1,some (s.regs.rsp,8),none⟩]

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s q ++ (if remaining q < q.limit then [] else clamp b) ++ prepareCopy b s ++
  payloadTrace (copyStep b) (source s.regs.rdi q) (dest s.regs.rdx q) (count q).toNat ++ book b ++
  commitHead b s q ++ (if ¬complete q then partialHead b else
    removeHead b s q ++ (if q.next = -1 then clearTail b s q else []) ++ releasePhase b s)

def middle (b : Val) (s : Cpu) (q : Request) :=
  HeapFree.X86_64.path (b-42752) s.regs.rdi s.regs.rsi (frame s) q.heap

def events (b : Val) (s : Cpu) (q : Request) :=
  before b s q ++ (if ¬complete q then [] else middle b s q) ++ afterCall b s

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u v, Segment r b s (before b s q) u ∧
    (if ¬complete q then v = u else
    HeapFree.X86_64.Boundary r (b-42752) u q.heap ∧
    u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = s.regs.rsi ∧ u.regs.rsp = frame s ∧ ret u = b+137 ∧
    HeapFree.X86_64.Segment r (b-42752) u (middle b s q) v) ∧
    Segment r b v (afterCall b s) t

end Libp2p.ChunkTake.X86_64
