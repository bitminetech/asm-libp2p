import Requirements.HeapFree
import Models.HeapFreeX86_64
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.HeapFree.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def result (s : Cpu) (q : Request) := expected write s.regs.rdi q s.mem

def owned (s : Cpu) (q : Request) (a : Val) :=
  ∃ i, Slot q i ∧ Region (s.regs.rdi + word i) 8 a

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 51, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  c77 : canonical (base+77#64) = true
  c127 : canonical (base+127#64) = true
  c130 : canonical (base+130#64) = true
  c141 : canonical (base+141#64) = true
  c161 : canonical (base+161#64) = true
  c195 : canonical (base+195#64) = true
  c198 : canonical (base+198#64) = true
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  input : rights.read s.regs.rsi 8
  grants : ∀ i, Slot q i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 8 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  stateSpan : s.regs.rdi.toNat + q.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  separate : ∀ a, owned s q a → ¬Region base image.length a ∧
    ¬Region s.regs.rsi 8 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 0 => some (s.regs.rsi,8)
    | 3 => some (s.regs.rdi + 1464,8)
    | 7 => some (s.regs.rsi + s.regs.rdx,8)
    | 10 => some (s.regs.rdi + 1976,8)
    | 14 => some (s.regs.rdi + 1472,8)
    | 19 => some (s.regs.rsi + s.regs.r11,8)
    | 24 => some (s.regs.rsi + s.regs.r11 + 8,8)
    | 25 => some (s.regs.rsi + s.regs.r11 + 16,8)
    | 40 => some (s.regs.r8,8)
    | 50 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 10 => some (s.regs.rdi + 1976,8)
    | 23 => some (s.regs.rsi + s.regs.r11,8)
    | 28 => some (s.regs.rsi + s.regs.rcx + 8,8)
    | 30 => some (s.regs.r8,8)
    | 33 => some (s.regs.rsi + s.regs.rax + 16,8)
    | 41 => some (s.regs.rsi + s.regs.rdx,8)
    | 42 => some (s.regs.rsi + s.regs.rdx + 8,8)
    | 44 => some (s.regs.rsi + s.regs.rdx + 16,8)
    | 47 => some (s.regs.rsi + s.regs.rax + 16,8)
    | 48 => some (s.regs.r8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 51)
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

def allowed (s : Cpu) (q : Request) (a : Val) := ∃ i, Slot q i ∧ a = s.regs.rdi + word i
def inside (s : Cpu) (q : Request) (o : Observation) :=
  (∀ a n, o.read = some (a,n) → n = 8 ∧ (a = s.regs.rsi ∨ a = s.regs.rsp ∨ allowed s q a)) ∧
  (∀ a n, o.write = some (a,n) → n = 8 ∧ allowed s q a)

def Safe (s : Cpu) (q : Request) (es : List Observation) := ∀ o ∈ es, inside s q o

def beginFree (b : Val) (input : Val) : List Observation :=
  [⟨b+0,3,some (input,8),none⟩,⟨b+3,3,none,none⟩,⟨b+6,6,none,none⟩]

def prepare (b : Val) (p : Val) (q : Request) (k : Block) : List Observation :=
  [⟨b+12,7,some (p+word 1464,8),none⟩,⟨b+19,3,none,none⟩,⟨b+22,4,none,none⟩,
   ⟨b+26,3,none,none⟩,⟨b+29,4,some (p+word (q.start+k.pos),8),none⟩,⟨b+33,6,none,none⟩,
   ⟨b+39,3,none,none⟩,⟨b+42,7,some (p+word usage,8),some (p+word usage,8)⟩,⟨b+49,8,none,none⟩,
   ⟨b+57,10,none,none⟩,⟨b+67,3,none,none⟩,⟨b+70,7,some (p+word 1472,8),none⟩]

def top (b : Val) : List Observation :=
  [⟨b+77,3,none,none⟩,⟨b+80,2,none,none⟩]

def probe (b : Val) (p : Val) (q : Request) (k : Block) : List Observation :=
  [⟨b+82,3,none,none⟩,⟨b+85,3,none,none⟩,⟨b+88,4,some (p+word (q.start+k.buddy),8),none⟩,
   ⟨b+92,3,none,none⟩,⟨b+95,2,none,none⟩]

def leave (b : Val) (stack : Val) : List Observation :=
  [⟨b+198,5,none,none⟩,⟨b+203,1,some (stack,8),none⟩]


def detach (b p : Val) (q : Request) (k : Block) : List Observation :=
  [⟨b+97,3,none,none⟩,⟨b+100,4,none,some (p+word (q.start+k.buddy),8)⟩,⟨b+104,5,some (p+word (q.start+k.buddy+8),8),none⟩,
   ⟨b+109,5,some (p+word (q.start+k.buddy+16),8),none⟩,⟨b+114,4,none,none⟩,⟨b+118,2,none,none⟩] ++
  (match q.prev k.buddy with
   | none => [⟨b+127,3,none,some (p+word (head k.order),8)⟩]
   | some x => [⟨b+120,5,none,some (p+word (q.start+x+8),8)⟩,⟨b+125,2,none,none⟩]) ++
  [⟨b+130,4,none,none⟩,⟨b+134,2,none,none⟩] ++
  (match q.next k.buddy with
   | none => []
   | some y => [⟨b+136,5,none,some (p+word (q.start+y+16),8)⟩]) ++
  [⟨b+141,3,none,none⟩,⟨b+144,4,none,none⟩,⟨b+148,3,none,none⟩,
   ⟨b+151,4,none,none⟩,⟨b+155,4,none,none⟩,⟨b+159,2,none,none⟩]

def attach (b p : Val) (q : Request) (k : Block) : List Observation :=
  [⟨b+161,3,some (p+word (head k.order),8),none⟩,⟨b+164,4,none,some (p+word (q.start+k.pos),8)⟩,⟨b+168,5,none,some (p+word (q.start+k.pos+8),8)⟩,
   ⟨b+173,7,none,none⟩,⟨b+180,5,none,some (p+word (q.start+k.pos+16),8)⟩,⟨b+185,3,none,none⟩,
   ⟨b+188,2,none,none⟩] ++
  (match q.first k.order with
   | none => []
   | some y => [⟨b+190,5,none,some (p+word (q.start+y+16),8)⟩]) ++ [⟨b+195,3,none,some (p+word (head k.order),8)⟩]

def walk (b p : Val) (q : Request) : Chain → List Observation
  | .stop k => top b ++ (if k.order = q.top then [] else probe b p q k) ++ attach b p q k
  | .join k rest => top b ++ probe b p q k ++ detach b p q k ++ walk b p q rest

def path (b p input stack : Val) (q : Request) :=
  beginFree b input ++ (match q.block with
    | none => []
    | some k => prepare b p q k ++ walk b p q (chain q k)) ++ leave b stack

def events (b : Val) (s : Cpu) (q : Request) := path b s.regs.rdi s.regs.rsi s.regs.rsp q
def Run (r : Rights) (b : Val) (s t : Cpu) (q : Request) := Segment r b s (events b s q) t

end Libp2p.HeapFree.X86_64
