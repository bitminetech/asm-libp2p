import Models.GSRpcX86_64Contract
import Models.GSPushX86_64Contract
import Requirements.HeapFree
import Models.GSSendExtX86_64
import Requirements.GSSendExt
import Models.GSAllocX86_64Contract
import Requirements.PeerReleaseX86_64Equal

namespace Libp2p.GSSendExt.X86_64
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
def requestBytes (s : Cpu) := Region s.regs.rsi 48
def owned (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a ∨ requestBytes s a

def spills (s : Cpu) := write (write s.mem (slot s) s.regs.rdi) (slot s+8) s.regs.rsi
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 27, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def nested (s : Cpu) := s.setReg .q .rsp (frame s)
def reserve (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  let f := frame s
  let h := write m f (b+48)
  let m' := write (write h (f-24) s.regs.rdi) (f-24+8) s.regs.rsi
  GSRpc.reference write Mem.write (fun n => write n (f-32) (b+9008+66)) s.regs.rdi s.regs.rsi (rpc q) m'

def publish (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  GSPush.reference write (fun n => write n (frame s-16) (b-48080+152))
    s.regs.rdi s.regs.rsi q.push (write m (frame s) (b+97))

def saved (s : Cpu) := prepare write s.regs.rsi (spills s)
def submitted (b : Word) (s : Cpu) := write (saved s) (frame s) (b+48)

def allocated (b : Word) (s : Cpu) (q : Request) := reserve b s q (saved s)
def filled (b : Word) (s : Cpu) (q : Request) :=
  fill write Mem.write s.regs.rdi s.regs.rsi q (allocated b s q)
def offered (b : Word) (s : Cpu) (q : Request) :=
  write (filled b s q) (frame s) (b+97)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write Mem.write (reserve b s q) (publish b s q) s.regs.rdi s.regs.rsi q (spills s)

def innerBytes (s : Cpu) := Region (frame s-32) 32
def footprint (s : Cpu) (q : Request) (a : Word) := owned s q a ∨ innerBytes s a
structure ReserveLayout (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : GSRpc.X86_64.ImageLoaded (b+9008) s.mem
  code : GSRpc.X86_64.CodeRights rights (b+9008)
  callee : GSAlloc.X86_64.ImageLoaded ((b+9008)-2368) s.mem
  leafCode : GSAlloc.X86_64.CodeRights rights ((b+9008)-2368)
  lower : 2368 ≤ (b+9008).toNat
  canonicalLeaf : canonical ((b+9008)-2368) = true
  canonicalNext : canonical ((b+9008)+66) = true
  leaf25 : canonical ((b+9008)-2368+25) = true
  leaf62 : canonical ((b+9008)-2368+62) = true
  leaf65 : canonical ((b+9008)-2368+65) = true
  leaf99 : canonical ((b+9008)-2368+99) = true
  leaf149 : canonical ((b+9008)-2368+149) = true
  leaf173 : canonical ((b+9008)-2368+173) = true
  leaf237 : canonical ((b+9008)-2368+237) = true
  leaf260 : canonical ((b+9008)-2368+260) = true
  upper : (b+9008).toNat + GSRpc.X86_64.image.length ≤ 2^64
  c24 : canonical ((b+9008)+24) = true
  c44 : canonical ((b+9008)+44) = true
  c191 : canonical ((b+9008)+191) = true
  c124 : canonical ((b+9008)+124) = true
  c94 : canonical ((b+9008)+94) = true
  c182 : canonical ((b+9008)+182) = true
  c152 : canonical ((b+9008)+152) = true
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
  separate : ∀ a, GSRpc.X86_64.owned (nested s) (rpc q) a → ¬Region (b+9008) GSRpc.X86_64.image.length a ∧
    ¬Region ((b+9008)-2368) GSAlloc.X86_64.image.length a ∧ ¬Region (frame s) 8 a ∧ ¬Region ((b+48)) 1 a
  readReturn : rights.read (frame s) 8
  canonicalRet : canonical ((b+48)) = true
  externalReturn : ∀ off ∈ GSRpc.X86_64.offsets, (b+9008) + BitVec.ofNat 64 off ≠ (b+48)

structure PublishLayout (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : GSPush.X86_64.ImageLoaded (b-48080) s.mem
  code : GSPush.X86_64.CodeRights rights (b-48080)
  callee : HeapFree.X86_64.ImageLoaded ((b-48080)-53008) s.mem
  leafCode : HeapFree.X86_64.CodeRights rights ((b-48080)-53008)
  lower : 53008 ≤ (b-48080).toNat
  canonicalLeaf : canonical ((b-48080)-53008) = true
  canonicalNext : canonical ((b-48080)+152) = true
  c77 : canonical ((b-48080)-53008+77#64) = true
  c127 : canonical ((b-48080)-53008+127#64) = true
  c130 : canonical ((b-48080)-53008+130#64) = true
  c141 : canonical ((b-48080)-53008+141#64) = true
  c161 : canonical ((b-48080)-53008+161#64) = true
  c195 : canonical ((b-48080)-53008+195#64) = true
  c198 : canonical ((b-48080)-53008+198#64) = true
  upper : (b-48080).toNat + GSPush.X86_64.image.length ≤ 2^64
  c139 : canonical ((b-48080)+139) = true
  c112 : canonical ((b-48080)+112) = true
  c116 : canonical ((b-48080)+116) = true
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
  separate : ∀ a, GSPush.X86_64.owned (nested s) q.push a → ¬Region (b-48080) GSPush.X86_64.image.length a ∧
    ¬Region ((b-48080)-53008) HeapFree.X86_64.image.length a ∧ ¬Region s.regs.rsi 8 a ∧ ¬Region (frame s) 8 a ∧ ¬Region ((b+97)) 1 a
  readReturn : rights.read (frame s) 8
  canonicalRet : canonical ((b+97)) = true
  externalReturn : ∀ off ∈ GSPush.X86_64.offsets, (b-48080) + BitVec.ofNat 64 off ≠ (b+97)

structure Boundary (rights : Rights) (base : Val) (s : Cpu)
    (q : Request) : Prop where
  valid : Valid q
  codeImage : ImageLoaded base s.mem
  entry : s.rip = base
  live : s.ms = none
  code : CodeRights rights base
  upper : base.toNat + image.length ≤ 2^64
  fields : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  request : ∀ i, i % 8 = 0 → i+8 ≤ 48 → rights.read (s.regs.rsi+word i) 8 ∧ rights.write (s.regs.rsi+word i) 8
  grants : ∀ i, GSAlloc.Slot q.heap i → rights.read (s.regs.rdi+word i) 8 ∧ rights.write (s.regs.rdi+word i) 8
  requestSpan : s.regs.rsi.toNat + 48 ≤ 2^64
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
  metadata : q.enabled ≠ 0 → place q ≠ 0 →
    Metadata (read (offered base s q)) s.regs.rdi q.push
  inner : ∀ x, innerBytes s x → ¬localBytes s x ∧ ¬stateBytes s q x ∧ ¬requestBytes s x

  reservePC : canonical (base+9008) = true
  publishPC : canonical (base-48080) = true
  exitPC : canonical (base+97) = true
  payloadWrite : place q ≠ 0 → ∀ i < 4, rights.write (GSSendExt.address s.regs.rdi q+word i) 1
  separate : ∀ a, footprint s q a → ¬Region base image.length a ∧
    ¬Region (base+9008) GSRpc.X86_64.image.length a ∧
    ¬Region (base+9008-2368) GSAlloc.X86_64.image.length a ∧
    ¬Region (base-48080) GSPush.X86_64.image.length a ∧
    ¬Region (base-48080-53008) HeapFree.X86_64.image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a


def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rdi+1216,8)
    | 11 => some (s.regs.rsp+8,8)
    | 12 => some (s.regs.rsi+8,8)
    | 15 | 26 => some (s.regs.rsp,8)
    | 21 => some (s.regs.rsi+40,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 7 => some (s.regs.rsi+16,8)
    | 9 => some (s.regs.rsi+24,8)
    | 10 | 23 => some (s.regs.rsp-8,8)
    | 17 => some (s.regs.rdx,1)
    | 18 => some (s.regs.rdx+1,1)
    | 19 => some (s.regs.rdx+2,1)
    | 20 => some (s.regs.rdx+3,1)
    | 22 => some (s.regs.rsi+8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 27)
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

def initial (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,none,some (slot s,8)⟩,
   ⟨b+8,5,none,some (slot s+8,8)⟩,
   ⟨b+13,7,some (s.regs.rdi+1216,8),none⟩,
   ⟨b+20,3,none,none⟩,
   ⟨b+23,2,none,none⟩]

def reservePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+25,5,none,none⟩,
   ⟨b+30,4,none,some (s.regs.rsi+16,8)⟩,
   ⟨b+34,5,none,none⟩,
   ⟨b+39,4,none,some (s.regs.rsi+24,8)⟩,
   ⟨b+43,5,none,some (frame s,8)⟩]

def checkPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+48,5,some (slot s+8,8),none⟩,
   ⟨b+53,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+57,3,none,none⟩,
   ⟨b+60,2,none,none⟩]

def fillPhase (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+62,4,some (slot s,8),none⟩,
   ⟨b+66,3,none,none⟩,
   ⟨b+69,3,none,some (a+0,1)⟩,
   ⟨b+72,4,none,some (a+1,1)⟩,
   ⟨b+76,4,none,some (a+2,1)⟩,
   ⟨b+80,4,none,some (a+3,1)⟩,
   ⟨b+84,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+88,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+92,5,none,some (frame s,8)⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+97,2,none,none⟩,
   ⟨b+99,4,none,none⟩,
   ⟨b+103,1,some (s.regs.rsp,8),none⟩]


end Libp2p.GSSendExt.X86_64
