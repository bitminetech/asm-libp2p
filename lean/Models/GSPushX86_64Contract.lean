import Requirements.HeapFree
import Models.GSPushX86_64
import Requirements.GSPush
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GSPush.X86_64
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
def owned (s : Cpu) (q : Request) (a : Val) := localBytes s a ∨ stateBytes s q a ∨ Region (s.regs.rsi+8) 8 a
def declined (s : Cpu) := write s.mem (s.regs.rsi+8) 0
def saved (b : Val) (s : Cpu) := write (declined s) (frame s) (b+152)
def result (b : Val) (s : Cpu) (q : Request) :=
  reference write (fun m => write m (frame s) (b+152)) s.regs.rdi s.regs.rsi q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 41, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  callee : HeapFree.X86_64.ImageLoaded (base-53008) s.mem
  leafCode : HeapFree.X86_64.CodeRights rights (base-53008)
  lower : 53008 ≤ base.toNat
  canonicalLeaf : canonical (base-53008) = true
  canonicalNext : canonical (base+152) = true
  c77 : canonical (base-53008+77#64) = true
  c127 : canonical (base-53008+127#64) = true
  c130 : canonical (base-53008+130#64) = true
  c141 : canonical (base-53008+141#64) = true
  c161 : canonical (base-53008+161#64) = true
  c195 : canonical (base-53008+195#64) = true
  c198 : canonical (base-53008+198#64) = true
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  c139 : canonical (base+139) = true
  c112 : canonical (base+112) = true
  c116 : canonical (base+116) = true
  peerRead : rights.read (s.regs.rsi+8) 8
  peerWrite : rights.write (s.regs.rsi+8) 8
  input : rights.read s.regs.rsi 8
  grants : ∀ i, HeapFree.Slot q.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 16 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  stateSpan : s.regs.rdi.toNat + q.heap.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  space : 16 ≤ s.regs.rsp.toNat
  stack : ∀ a, a = frame s ∨ a = slot s → rights.read a 8 ∧ rights.write a 8
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬Region (s.regs.rsi+8) 8 a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (base-53008) HeapFree.X86_64.image.length a ∧ ¬Region s.regs.rsi 8 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi+8,8)
    | 3 => some (s.regs.rax,8)
    | 7 => some (s.regs.rax+72,8)
    | 10 => some (s.regs.rax+80,8)
    | 13 => some (s.regs.rdi+1312,8)
    | 17 => some (s.regs.rax+104,8)
    | 18 => some (s.regs.rdi+720,8)
    | 21 => some (s.regs.rsi,8)
    | 23 => some (s.regs.r8+8,8)
    | 25 => some (s.regs.rax+96,8)
    | 40 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 31 => some (s.regs.r9,8)
    | 32 => some (s.regs.rax+96,8)
    | 33 => some (s.regs.rax+104,8)
    | 34 | 37 => some (s.regs.rsi+8,8)
    | 38 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 41)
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

def tagPhase (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+8,3,none,none⟩,
   ⟨b+11,3,some (record s.regs.rdi q,8),none⟩,
   ⟨b+14,4,none,none⟩,
   ⟨b+18,4,none,none⟩,
   ⟨b+22,2,none,none⟩]

def flagsPhase (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+24,4,some (record s.regs.rdi q+72,8),none⟩,
   ⟨b+28,7,none,none⟩,
   ⟨b+35,2,none,none⟩]

def peerPhase (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+37,4,some (record s.regs.rdi q+80,8),none⟩,
   ⟨b+41,4,none,none⟩,
   ⟨b+45,2,none,none⟩]

def sizePhase (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+47,7,some (s.regs.rdi+1312,8),none⟩,
   ⟨b+54,7,none,none⟩,
   ⟨b+61,3,none,none⟩,
   ⟨b+64,3,none,none⟩,
   ⟨b+67,4,some (stream s.regs.rdi q+104,8),none⟩,
   ⟨b+71,7,some (s.regs.rdi+720,8),none⟩,
   ⟨b+78,3,none,none⟩,
   ⟨b+81,2,none,none⟩]

def chunkPhase (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+83,3,some (s.regs.rsi,8),none⟩,
   ⟨b+86,4,none,none⟩,
   ⟨b+90,4,some (chunk s.regs.rdi q+8,8),none⟩,
   ⟨b+94,3,none,none⟩,
   ⟨b+97,4,some (stream s.regs.rdi q+96,8),none⟩,
   ⟨b+101,4,none,none⟩,
   ⟨b+105,2,none,none⟩]

def emptyPhase (b : Word) : List Observation :=
  [⟨b+112,4,none,none⟩]

def fullPhase (b : Word) : List Observation :=
  [⟨b+107,3,none,none⟩,
   ⟨b+110,2,none,none⟩]

def attachPhase (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+116,3,none,some (link s.regs.rdi q,8)⟩,
   ⟨b+119,4,none,some (stream s.regs.rdi q+96,8)⟩,
   ⟨b+123,4,none,some (stream s.regs.rdi q+104,8)⟩,
   ⟨b+127,8,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+135,2,none,none⟩,
   ⟨b+137,2,none,none⟩]

def releasePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+139,8,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+147,5,none,some ((frame s),8)⟩]

def afterCall (b : Word) (s : Cpu) : List Observation :=
  [⟨b+152,4,none,none⟩,
   ⟨b+156,1,some (s.regs.rsp,8),none⟩]


def gates (b : Word) (s : Cpu) (q : Request) :=
  tagPhase b s q ++
  if q.tag >>> 32 ≠ 1 then [] else
    flagsPhase b s q ++
    if q.flags &&& 2#64 = 0 then [] else
      peerPhase b s q ++ if q.outbound = -1 then [] else sizePhase b s q

def appendTrace (b : Word) (s : Cpu) (q : Request) :=
  chunkPhase b s q ++ (if q.tail = -1 then emptyPhase b else fullPhase b) ++ attachPhase b s q

def before (b : Word) (s : Cpu) (q : Request) :=
  gates b s q ++ if accept q then appendTrace b s q else releasePhase b s

def middle (b : Val) (s : Cpu) (q : Request) :=
  HeapFree.X86_64.path (b-53008) s.regs.rdi s.regs.rsi (frame s) q.heap

def events (b : Val) (s : Cpu) (q : Request) :=
  before b s q ++ (if accept q then [] else middle b s q) ++ afterCall b s

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u v, Segment r b s (before b s q) u ∧
    (if accept q then v = u else
    HeapFree.X86_64.Boundary r (b-53008) u q.heap ∧
    u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = s.regs.rsi ∧ u.regs.rsp = frame s ∧ ret u = b+152 ∧
    HeapFree.X86_64.Segment r (b-53008) u (middle b s q) v) ∧
    Segment r b v (afterCall b s) t

end Libp2p.GSPush.X86_64
