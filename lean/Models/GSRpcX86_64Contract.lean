import Requirements.HeapFree
import Models.GSRpcX86_64
import Requirements.GSRpc
import Models.GSAllocX86_64Contract
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GSRpc.X86_64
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
def requestBytes (s : Cpu) := Region s.regs.rsi 40
def owned (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ requestBytes s a

def spills (s : Cpu) := write (write s.mem (slot s) s.regs.rdi) (slot s+8) s.regs.rsi
def saved (b : Val) (s : Cpu) (q : Request) :=
  write (prepare write s.regs.rsi q (spills s)) (frame s) (b+66)
def allocated (b : Val) (s : Cpu) (q : Request) :=
  GSAlloc.expected write s.regs.rdi s.regs.rsi q.heap (saved b s q)
def result (b : Val) (s : Cpu) (q : Request) :=
  reference write Mem.write (fun m => write m (frame s) (b+66)) s.regs.rdi s.regs.rsi q (spills s)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 57, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  callee : GSAlloc.X86_64.ImageLoaded (base-2368) s.mem
  leafCode : GSAlloc.X86_64.CodeRights rights (base-2368)
  lower : 2368 ≤ base.toNat
  canonicalLeaf : canonical (base-2368) = true
  canonicalNext : canonical (base+66) = true
  leaf25 : canonical (base-2368+25) = true
  leaf62 : canonical (base-2368+62) = true
  leaf65 : canonical (base-2368+65) = true
  leaf99 : canonical (base-2368+99) = true
  leaf149 : canonical (base-2368+149) = true
  leaf173 : canonical (base-2368+173) = true
  leaf237 : canonical (base-2368+237) = true
  leaf260 : canonical (base-2368+260) = true
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  c24 : canonical (base+24) = true
  c44 : canonical (base+44) = true
  c191 : canonical (base+191) = true
  c124 : canonical (base+124) = true
  c94 : canonical (base+94) = true
  c182 : canonical (base+182) = true
  c152 : canonical (base+152) = true
  request : ∀ i, i % 8 = 0 → i+8 ≤ 40 → rights.read (s.regs.rsi+word i) 8 ∧ rights.write (s.regs.rsi+word i) 8
  headerWrite : chunk q ≠ 0 → ∀ i < (header q).length, rights.write (start s.regs.rdi q+word i) 1
  grants : ∀ i, GSAlloc.Slot q.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 40 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  stateSpan : s.regs.rdi.toNat + q.heap.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  space : 32 ≤ s.regs.rsp.toNat
  stack : ∀ a, a = frame s ∨ a = slot s ∨ a = slot s+8 → rights.read a 8 ∧ rights.write a 8
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬requestBytes s a
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region (base-2368) GSAlloc.X86_64.image.length a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 | 41 => some (s.regs.rsi+16,8)
    | 18 => some (s.regs.rsp+8,8)
    | 19 => some (s.regs.rsi,8)
    | 22 | 56 => some (s.regs.rsp,8)
    | 25 => some (s.regs.rsi+32,8)
    | 36 => some (s.regs.rsi+24,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 10 => some (s.regs.rsi+32,8)
    | 16 | 53 => some (s.regs.rsi+8,8)
    | 17 => some (s.regs.rsp-8,8)
    | 30 | 34 | 39 | 46 | 50 => some (s.regs.rdx,1)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 57)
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

def initial (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,none,some (slot s,8)⟩,
   ⟨b+8,5,none,some (slot s+8,8)⟩,
   ⟨b+13,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+17,3,none,none⟩,
   ⟨b+20,4,none,none⟩]

def innerRound (b : Word) : List Observation :=
  [⟨b+24,4,none,none⟩,
   ⟨b+28,4,none,none⟩,
   ⟨b+32,3,none,none⟩,
   ⟨b+35,2,none,none⟩]

def saveBody (b : Word) (s : Cpu) : List Observation :=
  [⟨b+37,4,none,some (s.regs.rsi+32,8)⟩,
   ⟨b+41,3,none,none⟩]

def outerRound (b : Word) : List Observation :=
  [⟨b+44,4,none,none⟩,
   ⟨b+48,4,none,none⟩,
   ⟨b+52,3,none,none⟩,
   ⟨b+55,2,none,none⟩]

def reserve (b : Word) (s : Cpu) : List Observation :=
  [⟨b+57,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+61,5,none,some (frame s,8)⟩]

def checkChunk (b : Word) (s : Cpu) : List Observation :=
  [⟨b+66,5,some (slot s+8,8),none⟩,
   ⟨b+71,3,some (s.regs.rsi,8),none⟩,
   ⟨b+74,3,none,none⟩,
   ⟨b+77,2,none,none⟩]

def prepareWrite (b : Word) (s : Cpu) : List Observation :=
  [⟨b+79,4,some (slot s,8),none⟩,
   ⟨b+83,4,none,none⟩,
   ⟨b+87,3,none,none⟩,
   ⟨b+90,4,some (s.regs.rsi+32,8),none⟩]

def outerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+94,7,none,none⟩,
   ⟨b+101,2,none,none⟩,
   ⟨b+103,3,none,none⟩,
   ⟨b+106,6,none,none⟩,
   ⟨b+112,2,none,some (a,1)⟩,
   ⟨b+114,4,none,none⟩,
   ⟨b+118,4,none,none⟩,
   ⟨b+122,2,none,none⟩]

def outerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+94,7,none,none⟩,
   ⟨b+101,2,none,none⟩,
   ⟨b+124,2,none,some (a,1)⟩,
   ⟨b+126,4,none,none⟩]

def innerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+152,7,none,none⟩,
   ⟨b+159,2,none,none⟩,
   ⟨b+161,3,none,none⟩,
   ⟨b+164,6,none,none⟩,
   ⟨b+170,2,none,some (a,1)⟩,
   ⟨b+172,4,none,none⟩,
   ⟨b+176,4,none,none⟩,
   ⟨b+180,2,none,none⟩]

def innerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+152,7,none,none⟩,
   ⟨b+159,2,none,none⟩,
   ⟨b+182,2,none,some (a,1)⟩,
   ⟨b+184,4,none,none⟩]

def writeKey (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+130,4,some (s.regs.rsi+24,8),none⟩,
   ⟨b+134,4,none,none⟩,
   ⟨b+138,4,none,none⟩,
   ⟨b+142,2,none,some (a,1)⟩,
   ⟨b+144,4,none,none⟩,
   ⟨b+148,4,some (s.regs.rsi+16,8),none⟩]

def finishBytes (b : Word) : List Observation :=
  [⟨b+188,3,none,none⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+191,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+195,2,none,none⟩,
   ⟨b+197,4,none,none⟩,
   ⟨b+201,1,some (s.regs.rsp,8),none⟩]

def origin (s : Cpu) (q : Request) := start s.regs.rdi q
def keyAt (s : Cpu) (q : Request) := origin s q + word (code (body q)).length

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s ++ steps (innerRound b) (innerRound b) (code q.length).length ++ saveBody b s ++
  steps (outerRound b) (outerRound b) (code (body q)).length ++ reserve b s

def writePhase (b : Word) (s : Cpu) (q : Request) :=
  prepareWrite b s ++ writes (outerMore b) (outerLast b) (origin s q) (code (body q)).length ++
    writeKey b s (keyAt s q) ++ writes (innerMore b) (innerLast b) (keyAt s q+1) (code q.length).length ++
    finishBytes b

def afterCall (b : Word) (s : Cpu) (q : Request) :=
  checkChunk b s ++ (if chunk q = 0 then [] else writePhase b s q) ++ exitPhase b s

def nested (s : Cpu) := s.setReg .q .rsp (frame s)
def middle (b : Val) (s : Cpu) (q : Request) := GSAlloc.X86_64.events (b-2368) (nested s) q.heap

def events (b : Val) (s : Cpu) (q : Request) := before b s q ++ middle b s q ++ afterCall b s q

def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) :=
  ∃ u v, Segment r b s (before b s q) u ∧
    GSAlloc.X86_64.Boundary r (b-2368) u q.heap ∧
    u.regs.rdi = s.regs.rdi ∧ u.regs.rsi = s.regs.rsi ∧ u.regs.rsp = frame s ∧ ret u = b+66 ∧
    GSAlloc.X86_64.Segment r (b-2368) u (middle b s q) v ∧ Segment r b v (afterCall b s q) t

end Libp2p.GSRpc.X86_64
