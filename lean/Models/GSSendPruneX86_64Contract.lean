import Models.GSRpcX86_64Contract
import Models.GSPushX86_64Contract
import Requirements.HeapFree
import Models.GSSendPruneX86_64
import Requirements.GSSendPrune
import Models.GSAllocX86_64Contract
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GSSendPrune.X86_64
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
def requestBytes (s : Cpu) := Region s.regs.rsi 72
def owned (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ requestBytes s a

def spills (s : Cpu) := write (write s.mem (slot s) s.regs.rdi) (slot s+8) s.regs.rsi
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 94, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def nested (s : Cpu) := s.setReg .q .rsp (frame s)
def reserve (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  let f := frame s
  let h := write m f (b+107)
  let m' := write (write h (f-24) s.regs.rdi) (f-24+8) s.regs.rsi
  GSRpc.reference write Mem.write (fun n => write n (f-32) (b+55328+66)) s.regs.rdi s.regs.rsi (rpc q) m'

def publish (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  GSPush.reference write (fun n => write n (frame s-16) (b-1760+152))
    s.regs.rdi s.regs.rsi q.push (write m (frame s) (b+334))

def saved (s : Cpu) (q : Request) := prepare write s.regs.rsi q (spills s)
def submitted (b : Word) (s : Cpu) (q : Request) := write (saved s q) (frame s) (b+107)

def allocated (b : Word) (s : Cpu) (q : Request) := reserve b s q (saved s q)
def filled (b : Word) (s : Cpu) (q : Request) :=
  fill write Mem.write s.regs.rdi s.regs.rsi q (allocated b s q)
def offered (b : Word) (s : Cpu) (q : Request) :=
  write (filled b s q) (frame s) (b+334)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write Mem.write (reserve b s q) (publish b s q) s.regs.rdi s.regs.rsi q (spills s)

def innerBytes (s : Cpu) := Region (frame s-32) 32
def footprint (s : Cpu) (q : Request) (a : Word) := owned s q a ∨ innerBytes s a
structure ReserveLayout (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : GSRpc.X86_64.ImageLoaded (b+55328) s.mem
  code : GSRpc.X86_64.CodeRights rights (b+55328)
  callee : GSAlloc.X86_64.ImageLoaded ((b+55328)-2368) s.mem
  leafCode : GSAlloc.X86_64.CodeRights rights ((b+55328)-2368)
  lower : 2368 ≤ (b+55328).toNat
  canonicalLeaf : canonical ((b+55328)-2368) = true
  canonicalNext : canonical ((b+55328)+66) = true
  leaf25 : canonical ((b+55328)-2368+25) = true
  leaf62 : canonical ((b+55328)-2368+62) = true
  leaf65 : canonical ((b+55328)-2368+65) = true
  leaf99 : canonical ((b+55328)-2368+99) = true
  leaf149 : canonical ((b+55328)-2368+149) = true
  leaf173 : canonical ((b+55328)-2368+173) = true
  leaf237 : canonical ((b+55328)-2368+237) = true
  leaf260 : canonical ((b+55328)-2368+260) = true
  upper : (b+55328).toNat + GSRpc.X86_64.image.length ≤ 2^64
  c24 : canonical ((b+55328)+24) = true
  c65 : canonical ((b+55328)+44) = true
  c191 : canonical ((b+55328)+191) = true
  c124 : canonical ((b+55328)+124) = true
  c94 : canonical ((b+55328)+94) = true
  c182 : canonical ((b+55328)+182) = true
  c173 : canonical ((b+55328)+152) = true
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
  separate : ∀ a, GSRpc.X86_64.owned (nested s) (rpc q) a → ¬Region (b+55328) GSRpc.X86_64.image.length a ∧
    ¬Region ((b+55328)-2368) GSAlloc.X86_64.image.length a ∧ ¬Region (frame s) 8 a ∧ ¬Region ((b+107)) 1 a
  readReturn : rights.read (frame s) 8
  canonicalRet : canonical ((b+107)) = true
  externalReturn : ∀ off ∈ GSRpc.X86_64.offsets, (b+55328) + BitVec.ofNat 64 off ≠ (b+107)

structure PublishLayout (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : GSPush.X86_64.ImageLoaded (b-1760) s.mem
  code : GSPush.X86_64.CodeRights rights (b-1760)
  callee : HeapFree.X86_64.ImageLoaded ((b-1760)-53008) s.mem
  leafCode : HeapFree.X86_64.CodeRights rights ((b-1760)-53008)
  lower : 53008 ≤ (b-1760).toNat
  canonicalLeaf : canonical ((b-1760)-53008) = true
  canonicalNext : canonical ((b-1760)+152) = true
  c98 : canonical ((b-1760)-53008+77#64) = true
  c127 : canonical ((b-1760)-53008+127#64) = true
  c130 : canonical ((b-1760)-53008+130#64) = true
  c141 : canonical ((b-1760)-53008+141#64) = true
  c182 : canonical ((b-1760)-53008+161#64) = true
  c195 : canonical ((b-1760)-53008+195#64) = true
  c198 : canonical ((b-1760)-53008+198#64) = true
  upper : (b-1760).toNat + GSPush.X86_64.image.length ≤ 2^64
  c139 : canonical ((b-1760)+139) = true
  c112 : canonical ((b-1760)+112) = true
  c116 : canonical ((b-1760)+116) = true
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
  separate : ∀ a, GSPush.X86_64.owned (nested s) q.push a → ¬Region (b-1760) GSPush.X86_64.image.length a ∧
    ¬Region ((b-1760)-53008) HeapFree.X86_64.image.length a ∧ ¬Region s.regs.rsi 8 a ∧ ¬Region (frame s) 8 a ∧ ¬Region ((b+334)) 1 a
  readReturn : rights.read (frame s) 8
  canonicalRet : canonical ((b+334)) = true
  externalReturn : ∀ off ∈ GSPush.X86_64.offsets, (b-1760) + BitVec.ofNat 64 off ≠ (b+334)

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  request : ∀ i, i % 8 = 0 → i+8 ≤ 72 → rights.read (s.regs.rsi+word i) 8 ∧ rights.write (s.regs.rsi+word i) 8
  grants : ∀ i, GSAlloc.Slot q.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 72 ≤ 2^64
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

  reservePC : canonical (base+55328) = true
  publishPC : canonical (base-1760) = true
  exitPC : canonical (base+334) = true
  name : Name (s.mem.read) s.regs.rdi q
  topicRead : rights.read (topicSlot s.regs.rdi q+16) 8
  nameRead : ∀ i < q.name.length, rights.read (source s.regs.rdi q+word i) 1
  afterReserve : place q ≠ 0 →
    read (allocated base s q) (topicSlot s.regs.rdi q+16) = count q ∧
    Name ((allocated base s q).read) s.regs.rdi q
  c52 : canonical (base+52) = true
  c274 : canonical (base+274) = true
  c285 : canonical (base+285) = true
  c315 : canonical (base+315) = true
  c31 : canonical (base+31) = true
  c76 : canonical (base+76) = true
  c143 : canonical (base+143) = true
  c173 : canonical (base+173) = true
  c197 : canonical (base+197) = true
  c227 : canonical (base+227) = true
  c248 : canonical (base+248) = true
  c321 : canonical (base+321) = true
  payloadWrite : place q ≠ 0 → ∀ i < (payload q).length, rights.write (GSSendPrune.address s.regs.rdi q+word i) 1
  separate : ∀ a, footprint s q a → ¬Region base image.length a ∧
    ¬Region (base+55328) GSRpc.X86_64.image.length a ∧
    ¬Region (base+55328-2368) GSAlloc.X86_64.image.length a ∧
    ¬Region (base-1760) GSPush.X86_64.image.length a ∧
    ¬Region (base-1760-53008) HeapFree.X86_64.image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a


def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 12 | 77 => some (s.regs.rsi+64,8)
    | 3 => some (s.regs.rsi+48,8)
    | 5 => some (s.regs.rdx+16,8)
    | 29 => some (s.regs.rsp+8,8)
    | 30 => some (s.regs.rsi+8,8)
    | 33 => some (s.regs.rsp,8)
    | 37 => some (s.regs.rsi+56,8)
    | 50 => some (s.regs.rsi+48,8)
    | 52 => some (s.regs.rcx+16,8)
    | 63 => some (s.regs.rsi+48,8)
    | 65 => some (s.regs.rcx+16,8)
    | 69 => some (s.regs.rcx,1)
    | 88 => some (s.regs.rsi+40,8)
    | 93 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 75 | 82 | 86 => some (s.regs.rdx,1)
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 18 => some (s.regs.rsi+56,8)
    | 25 => some (s.regs.rsi+16,8)
    | 27 => some (s.regs.rsi+24,8)
    | 28 => some (s.regs.rsp-8,8)
    | 35 => some (s.regs.rdx,1)
    | 42 => some (s.regs.rdx,1)
    | 46 => some (s.regs.rdx,1)
    | 48 => some (s.regs.rdx,1)
    | 57 => some (s.regs.rdx,1)
    | 61 => some (s.regs.rdx,1)
    | 70 => some (s.regs.rdx,1)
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


end Libp2p.GSSendPrune.X86_64
