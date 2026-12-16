import Models.GSRpcX86_64Contract
import Models.GSPushX86_64Contract
import Requirements.HeapFree
import Models.GSSendSubX86_64
import Requirements.GSSendSub
import Models.GSAllocX86_64Contract
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GSSendSub.X86_64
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
def requestBytes (s : Cpu) := Region s.regs.rsi 80
def owned (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ requestBytes s a

def spills (s : Cpu) := write (write s.mem (slot s) s.regs.rdi) (slot s+8) s.regs.rsi
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 94, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def nested (s : Cpu) := s.setReg .q .rsp (frame s)
def reserve (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  let f := frame s
  let h := write m f (b+103)
  let m' := write (write h (f-24) s.regs.rdi) (f-24+8) s.regs.rsi
  GSRpc.reference write Mem.write (fun n => write n (f-32) (b+56720+66)) s.regs.rdi s.regs.rsi (rpc q) m'

def publish (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  GSPush.reference write (fun n => write n (frame s-16) (b-368+152))
    s.regs.rdi s.regs.rsi q.push (write m (frame s) (b+327))

def saved (s : Cpu) (q : Request) := prepare write s.regs.rsi q (spills s)
def submitted (b : Word) (s : Cpu) (q : Request) := write (saved s q) (frame s) (b+103)

def allocated (b : Word) (s : Cpu) (q : Request) := reserve b s q (saved s q)
def filled (b : Word) (s : Cpu) (q : Request) :=
  fill write Mem.write s.regs.rdi s.regs.rsi q (allocated b s q)
def offered (b : Word) (s : Cpu) (q : Request) :=
  write (filled b s q) (frame s) (b+327)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write Mem.write (reserve b s q) (publish b s q) s.regs.rdi s.regs.rsi q (spills s)

def innerBytes (s : Cpu) := Region (frame s-32) 32
def footprint (s : Cpu) (q : Request) (a : Word) := owned s q a ∨ innerBytes s a
structure ReserveLayout (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : GSRpc.X86_64.ImageLoaded (b+56720) s.mem
  code : GSRpc.X86_64.CodeRights rights (b+56720)
  callee : GSAlloc.X86_64.ImageLoaded ((b+56720)-2368) s.mem
  leafCode : GSAlloc.X86_64.CodeRights rights ((b+56720)-2368)
  lower : 2368 ≤ (b+56720).toNat
  canonicalLeaf : canonical ((b+56720)-2368) = true
  canonicalNext : canonical ((b+56720)+66) = true
  leaf25 : canonical ((b+56720)-2368+25) = true
  leaf62 : canonical ((b+56720)-2368+62) = true
  leaf65 : canonical ((b+56720)-2368+65) = true
  leaf99 : canonical ((b+56720)-2368+99) = true
  leaf149 : canonical ((b+56720)-2368+149) = true
  leaf173 : canonical ((b+56720)-2368+173) = true
  leaf237 : canonical ((b+56720)-2368+237) = true
  leaf260 : canonical ((b+56720)-2368+260) = true
  upper : (b+56720).toNat + GSRpc.X86_64.image.length ≤ 2^64
  c24 : canonical ((b+56720)+24) = true
  c61 : canonical ((b+56720)+44) = true
  c191 : canonical ((b+56720)+191) = true
  c124 : canonical ((b+56720)+124) = true
  c94 : canonical ((b+56720)+94) = true
  c182 : canonical ((b+56720)+182) = true
  c169 : canonical ((b+56720)+152) = true
  request : ∀ i, i % 8 = 0 → i+8 ≤ 40 → rights.read (s.regs.rsi+word i) 8 ∧ rights.write (s.regs.rsi+word i) 8
  headerWrite : GSRpc.chunk (rpc q) ≠ 0 → ∀ i < (GSRpc.header (rpc q)).length, rights.write (GSRpc.start s.regs.rdi (rpc q)+word i) 1
  grants : ∀ i, GSAlloc.Slot (rpc q).heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 40 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  stateSpan : s.regs.rdi.toNat + (rpc q).heap.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : (frame s).toNat % 16 = 8
  retSlot : (frame s).toNat + 8 ≤ 2^64
  space : 32 ≤ (frame s).toNat
  stack : ∀ a, a = GSRpc.X86_64.frame (nested s) ∨ a = GSRpc.X86_64.slot (nested s) ∨ a = GSRpc.X86_64.slot (nested s)+8 → rights.read a 8 ∧ rights.write a 8
  disjoint : ∀ a, GSRpc.X86_64.stateBytes (nested s) (rpc q) a → ¬GSRpc.X86_64.localBytes (nested s) a
  unaliased : ∀ a, GSRpc.X86_64.localBytes (nested s) a ∨ GSRpc.X86_64.stateBytes (nested s) (rpc q) a → ¬GSRpc.X86_64.requestBytes (nested s) a
  separate : ∀ a, GSRpc.X86_64.owned (nested s) (rpc q) a → ¬Region (b+56720) GSRpc.X86_64.image.length a ∧
    ¬Region ((b+56720)-2368) GSAlloc.X86_64.image.length a ∧ ¬Region (frame s) 8 a ∧ ¬Region ((b+103)) 1 a
  readReturn : rights.read (frame s) 8
  canonicalRet : canonical ((b+103)) = true
  externalReturn : ∀ off ∈ GSRpc.X86_64.offsets, (b+56720) + BitVec.ofNat 64 off ≠ (b+103)

structure PublishLayout (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : GSPush.X86_64.ImageLoaded (b-368) s.mem
  code : GSPush.X86_64.CodeRights rights (b-368)
  callee : HeapFree.X86_64.ImageLoaded ((b-368)-53008) s.mem
  leafCode : HeapFree.X86_64.CodeRights rights ((b-368)-53008)
  lower : 53008 ≤ (b-368).toNat
  canonicalLeaf : canonical ((b-368)-53008) = true
  canonicalNext : canonical ((b-368)+152) = true
  c94 : canonical ((b-368)-53008+77#64) = true
  c127 : canonical ((b-368)-53008+127#64) = true
  c130 : canonical ((b-368)-53008+130#64) = true
  c141 : canonical ((b-368)-53008+141#64) = true
  c178 : canonical ((b-368)-53008+161#64) = true
  c195 : canonical ((b-368)-53008+195#64) = true
  c198 : canonical ((b-368)-53008+198#64) = true
  upper : (b-368).toNat + GSPush.X86_64.image.length ≤ 2^64
  c139 : canonical ((b-368)+139) = true
  c112 : canonical ((b-368)+112) = true
  c116 : canonical ((b-368)+116) = true
  peerRead : rights.read (s.regs.rsi+8) 8
  peerWrite : rights.write (s.regs.rsi+8) 8
  input : rights.read s.regs.rsi 8
  grants : ∀ i, HeapFree.Slot q.push.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 16 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  stateSpan : s.regs.rdi.toNat + q.push.heap.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : (frame s).toNat % 16 = 8
  retSlot : (frame s).toNat + 8 ≤ 2^64
  space : 16 ≤ (frame s).toNat
  stack : ∀ a, a = GSPush.X86_64.frame (nested s) ∨ a = GSPush.X86_64.slot (nested s) → rights.read a 8 ∧ rights.write a 8
  disjoint : ∀ a, GSPush.X86_64.stateBytes (nested s) q.push a → ¬GSPush.X86_64.localBytes (nested s) a
  unaliased : ∀ a, GSPush.X86_64.localBytes (nested s) a ∨ GSPush.X86_64.stateBytes (nested s) q.push a → ¬Region (s.regs.rsi+8) 8 a
  separate : ∀ a, GSPush.X86_64.owned (nested s) q.push a → ¬Region (b-368) GSPush.X86_64.image.length a ∧
    ¬Region ((b-368)-53008) HeapFree.X86_64.image.length a ∧ ¬Region s.regs.rsi 8 a ∧ ¬Region (frame s) 8 a ∧ ¬Region ((b+327)) 1 a
  readReturn : rights.read (frame s) 8
  canonicalRet : canonical ((b+327)) = true
  externalReturn : ∀ off ∈ GSPush.X86_64.offsets, (b-368) + BitVec.ofNat 64 off ≠ (b+327)

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  request : ∀ i, i % 8 = 0 → i+8 ≤ 80 → rights.read (s.regs.rsi+word i) 8 ∧ rights.write (s.regs.rsi+word i) 8
  grants : ∀ i, GSAlloc.Slot q.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 80 ≤ 2^64
  requestAlignment : s.regs.rsi.toNat % 8 = 0
  stateSpan : s.regs.rdi.toNat + q.heap.extent ≤ 2^64
  stateAlignment : s.regs.rdi.toNat % 8 = 0
  alignedStack : s.regs.rsp.toNat % 16 = 8
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  space : 32 ≤ s.regs.rsp.toNat
  stack : ∀ a, a = frame s ∨ a = slot s ∨ a = slot s+8 → rights.read a 8 ∧ rights.write a 8
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  unaliased : ∀ a, localBytes s a ∨ stateBytes s q a → ¬requestBytes s a
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  externalReturn : ∀ off ∈ offsets, base + BitVec.ofNat 64 off ≠ ret s


  reserveLayout : ReserveLayout rights base s q
  publishLayout : PublishLayout rights base s q
  metadata : place q ≠ 0 →
    Metadata (read (offered base s q)) s.regs.rdi q.push
  inner : ∀ x, innerBytes s x → ¬localBytes s x ∧ ¬stateBytes s q x ∧ ¬requestBytes s x

  reservePC : canonical (base+56720) = true
  publishPC : canonical (base-368) = true
  exitPC : canonical (base+327) = true
  name : Name (s.mem.read) s.regs.rdi q
  topicRead : rights.read (topicSlot s.regs.rdi q+16) 8
  nameRead : ∀ i < q.name.length, rights.read (source s.regs.rdi q+word i) 1
  afterReserve : place q ≠ 0 →
    read (allocated base s q) (topicSlot s.regs.rdi q+16) = count q ∧
    Name ((allocated base s q).read) s.regs.rdi q
  c270 : canonical (base+270) = true
  c292 : canonical (base+292) = true
  c31 : canonical (base+31) = true
  c72 : canonical (base+72) = true
  c139 : canonical (base+139) = true
  c169 : canonical (base+169) = true
  c193 : canonical (base+193) = true
  c223 : canonical (base+223) = true
  c244 : canonical (base+244) = true
  c314 : canonical (base+314) = true
  payloadWrite : place q ≠ 0 → ∀ i < (payload q).length, rights.write (GSSendSub.address s.regs.rdi q+word i) 1
  separate : ∀ a, footprint s q a → ¬Region base image.length a ∧
    ¬Region (base+56720) GSRpc.X86_64.image.length a ∧
    ¬Region (base+56720-2368) GSAlloc.X86_64.image.length a ∧
    ¬Region (base-368) GSPush.X86_64.image.length a ∧
    ¬Region (base-368-53008) HeapFree.X86_64.image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a


def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 12 | 74 => some (s.regs.rsi+64,8)
    | 15 | 81 => some (s.regs.rsi+72,8)
    | 18 => some (s.regs.rsi+56,8)
    | 3 => some (s.regs.rsi+48,8)
    | 5 => some (s.regs.rdx+16,8)
    | 28 => some (s.regs.rsp+8,8)
    | 29 => some (s.regs.rsi+8,8)
    | 32 => some (s.regs.rsp,8)
    | 36 => some (s.regs.rsi+56,8)
    | 49 => some (s.regs.rsi+48,8)
    | 51 => some (s.regs.rcx+16,8)
    | 62 => some (s.regs.rsi+48,8)
    | 64 => some (s.regs.rcx+16,8)
    | 68 => some (s.regs.rcx,1)
    | 88 => some (s.regs.rsi+40,8)
    | 93 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 77 | 79 | 84 | 86 => some (s.regs.rdx,1)
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 24 => some (s.regs.rsi+16,8)
    | 26 => some (s.regs.rsi+24,8)
    | 27 => some (s.regs.rsp-8,8)
    | 34 => some (s.regs.rdx,1)
    | 41 => some (s.regs.rdx,1)
    | 45 => some (s.regs.rdx,1)
    | 47 => some (s.regs.rdx,1)
    | 56 => some (s.regs.rdx,1)
    | 60 => some (s.regs.rdx,1)
    | 69 => some (s.regs.rdx,1)
    | 89 => some (s.regs.rsi+8,8)
    | 90 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 94)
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
  ∀ a, ¬footprint s q a → t.mem.read a = s.mem.read a


end Libp2p.GSSendSub.X86_64
