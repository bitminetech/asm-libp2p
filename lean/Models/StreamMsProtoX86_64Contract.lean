import Requirements.MsProtoPutX86_64Equal
import Requirements.StreamQueueX86_64Equal
import Models.StreamMsProtoX86_64
import Requirements.StreamMsProto
namespace Libp2p.StreamMsProto.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
abbrev src (s : Cpu) := s.regs.rdx
abbrev ptr (s : Cpu) := s.regs.rdi
abbrev arg (s : Cpu) := s.regs.rsi
def encodeRights (r : Rights) : MsProtoPut.X86_64.Rights := ⟨r.read,r.write,r.execute⟩
def frame (s : Cpu) := s.regs.rsp - 216#64
def slot (s : Cpu) := frame s - 8#64
def writeWord (m : Mem) (a v : Word) := m.writeSize .q a v
def pair (s : Cpu) (q : Request) :=
  (s.mem.writeSize .q (frame s+32) (ptr s)).writeSize .q (frame s+40) (word q.stream)
def slice (s : Cpu) (q : Request) :=
  ((pair s q).writeSize .q (frame s+48) (word q.bytes.length)).writeSize .q (frame s+56) 0
def spill (b : Word) (s : Cpu) (q : Request) := (slice s q).writeSize .q (slot s) (b+63)
def encoded (b : Word) (s : Cpu) (q : Request) :=
  MsProtoPut.referenceLayout Mem.write writeWord (frame s+64) q.slice (spill b s q)
def header (b : Word) (s : Cpu) (q : Request) :=
  ((encoded b s q).writeSize .q (frame s+48) 0).writeSize .q (frame s+56) (word q.frame.length)
def packed (b : Word) (s : Cpu) (q : Request) :=
  (header b s q).writeSize .q (frame s+64) (word q.stream)
def prepared (b : Word) (s : Cpu) (q : Request) :=
  (packed b s q).writeSize .q (slot s) (b+112)
def queueState (b : Word) (s : Cpu) (q : Request) :=
  {s with regs := {s.regs with rsp := slot s, rsi := frame s+48, rdx := frame s+72}, mem := prepared b s q}
def result (b : Word) (s : Cpu) (q : Request) :=
  StreamQueue.X86_64.result (b+72896) (queueState b s q) q.queue
def localBytes (s : Cpu) := Region (slot s) 224
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 24, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

def owned (s : Cpu) (q : Request) (x : Word) :=
  localBytes s x ∨ Region (slot s-64) 64 x ∨ StreamQueue.Writes (ptr s) (frame s+48) q.queue x

def EncodeArgs (b : Word) (s t : Cpu) (q : Request) :=
  t.rip = b-9792 ∧ t.ms = none ∧ t.regs.rsp = slot s ∧ ret t = b+63 ∧
  ptr t = frame s+48 ∧ arg t = ptr s+word q.entry+8 ∧ src t = frame s+64 ∧
  t.mem = spill b s q ∧ t.mem.readSize .q (frame s+48) = word q.bytes.length ∧
  t.mem.readSize .q (frame s+56) = 0
def QueueArgs (b : Word) (s t : Cpu) (q : Request) :=
  t.rip = b+72896 ∧ t.ms = none ∧ t.regs.rsp = slot s ∧ ret t = b+112 ∧
  ptr t = ptr s ∧ arg t = frame s+48 ∧ src t = frame s+72 ∧ t.mem = prepared b s q ∧
  t.mem.readSize .q (frame s+48) = 0 ∧ t.mem.readSize .q (frame s+56) = word q.frame.length ∧
  t.mem.readSize .q (frame s+64) = word q.stream ∧
  ∀ i (hi : i < q.frame.length), t.mem.read (frame s+72+word i) = q.frame[i]

structure Boundary (r : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  codeImage : ImageLoaded b s.mem
  code : CodeRights r b
  extent : b.toNat + 72896 + 148 ≤ 2^64
  lower : 9792 ≤ b.toNat
  entry : s.rip = b
  live : s.ms = none
  valid : Valid q
  data : Inputs (s.mem.readSize .q) (ptr s) (arg s) q
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  space : 288 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ j < 28, r.read (slot s+word (j*8)) 8 ∧ r.write (slot s+word (j*8)) 8
  encode : ∀ t, EncodeArgs b s t q → MsProtoPut.X86_64.Boundary (encodeRights r) (b-9792) t q.slice
  queue : ∀ t, QueueArgs b s t q → StreamQueue.X86_64.Boundary r (b+72896) t q.queue
  outside : ¬Region b 120 (ret s)
  readReturn : r.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  encodePC : canonical (b-9792) = true
  queuePC : canonical (b+72896) = true
  apart : ∀ x, owned s q x → ¬Region s.regs.rsp 8 x ∧ ¬Region b 120 x ∧ ¬Region (ret s) 1 x
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  requestSpan : (arg s).toNat + 16 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0
  requestApart : StreamQueue.Clear (localBytes s) (arg s) 16
  entryApart : StreamQueue.Clear (localBytes s) (ptr s+word q.entry) 136
  requestR : r.read (arg s) 8
  entryR : r.read (arg s+8) 8
  countR : r.read (ptr s+word q.entry) 8

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 | 6 => some (s.regs.rsi,8)
    | 4 => some (s.regs.rsi+8,8)
    | 13 => some (s.regs.rsp+32,8)
    | 14 => some (s.regs.rsp+40,8)
    | 15 => some (s.regs.rsp+64,8)
    | 23 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 2 => some (s.regs.rsp+32,8)
    | 3 => some (s.regs.rsp+40,8)
    | 7 | 16 => some (s.regs.rsp+48,8)
    | 8 | 17 => some (s.regs.rsp+56,8)
    | 18 => some (s.regs.rsp+64,8)
    | 12 | 21 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 24)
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

end Libp2p.StreamMsProto.X86_64
