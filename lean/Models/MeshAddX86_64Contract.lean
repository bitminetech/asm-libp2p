import Requirements.GSSendGraftX86_64Equal
import Models.MeshAddX86_64
import Requirements.MeshAdd

namespace Libp2p.MeshAdd.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 16
def nested (s : Cpu) := s.setReg .q .rsp (frame s)
def edits (s : Cpu) (q : Request) := GSSendGraft.X86_64.footprint (nested s) q.graft
def owned (s : Cpu) (q : Request) (a : Word) := Region (frame s) 8 a ∨ edits s q a
def joined (s : Cpu) (q : Request) := joinMesh write s.regs.rdi s.regs.rsi q s.mem
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+122)
def send (b : Word) (s : Cpu) (q : GSSendGraft.Request) (m : Mem) :=
  GSSendGraft.X86_64.result (b-11104) {nested s with mem := save b s m} q
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write (send b s) s.regs.rdi s.regs.rsi q s.mem

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 28, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def fields (s : Cpu) (q : Request) (a : Word) :=
  a = s.regs.rsi ∨
  a = s.regs.rsi+8 ∨
  a = s.regs.rsi+16 ∨
  a = s.regs.rdi+1352 ∨
  a = s.regs.rdi+1360 ∨
  a = s.regs.rdi+1328 ∨
  a = s.regs.rdi+1344 ∨
  a = cell s.regs.rdi q ∨
  a = topicSlot s.regs.rdi q+288
def changes (s : Cpu) (q : Request) (a : Word) :=
  a = cell s.regs.rdi q ∨
  a = cell s.regs.rdi q+8 ∨
  a = topicSlot s.regs.rdi q+288 ∨
  a = s.regs.rsi+40 ∨
  a = s.regs.rsi+48
structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : 11104 ≤ b.toNat ∧ b.toNat + 127 ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalBody : canonical (b-11104) = true
  valid : Valid q
  stateSpan : s.regs.rdi.toNat + q.graft.heap.extent ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  requestSpan : s.regs.rsi.toNat + 64 ≤ 2^64
  requestAlign : s.regs.rsi.toNat % 8 = 0
  inputs : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  readField : ∀ a, fields s q a → rights.read a 8
  writeField : ∀ a, changes s q a → rights.write a 8
  data : ∀ a, fields s q a ∨ changes s q a → ∀ x, Region a 8 x →
    Region s.regs.rdi q.graft.heap.extent x ∨ Region s.regs.rsi 64 x
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 80 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : rights.read (frame s) 8 ∧ rights.write (frame s) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  reserved : ∀ a, Region (frame s) 8 a → ¬edits s q a
  outside : ¬Region b image.length (ret s)
  graft : ∀ t : Cpu, t.rip = b-11104 → t.ms = none → t.regs.rsp = frame s →
    t.regs.rdi = s.regs.rdi → t.regs.rsi = s.regs.rsi →
    t.mem = save b s (joined s q) → GSSendGraft.X86_64.Boundary rights (b-11104) t q.graft

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 1 => some (s.regs.rsi,8)
    | 2 => some (s.regs.rsi+8,8)
    | 3 => some (s.regs.rsi+16,8)
    | 4 => some (s.regs.rdi+1352,8)
    | 8 => some (s.regs.rdi+1360,8)
    | 11 => some (s.regs.rdi+1328,8)
    | 13 => some (s.regs.rdi+1344,8)
    | 16 => some (s.regs.r8,8)
    | 18 => some (s.regs.r11+288,8)
    | 27 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 20 => some (s.regs.r8,8)
    | 21 => some (s.regs.r8+8,8)
    | 22 => some (s.regs.r11+288,8)
    | 23 => some (s.regs.rsi+40,8)
    | 24 => some (s.regs.rsi+48,8)
    | 25 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 28)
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
  [⟨b+0,4,none,none⟩,
   ⟨b+4,3,some (s.regs.rsi,8),none⟩,
   ⟨b+7,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+11,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+15,7,some (s.regs.rdi+1352,8),none⟩,
   ⟨b+22,4,none,none⟩,
   ⟨b+26,3,none,none⟩,
   ⟨b+29,4,none,none⟩,
   ⟨b+33,7,some (s.regs.rdi+1360,8),none⟩,
   ⟨b+40,3,none,none⟩,
   ⟨b+43,7,none,none⟩,
   ⟨b+50,7,some (s.regs.rdi+1328,8),none⟩,
   ⟨b+57,7,none,none⟩,
   ⟨b+64,7,some (s.regs.rdi+1344,8),none⟩,
   ⟨b+71,3,none,none⟩,
   ⟨b+74,3,none,none⟩,
   ⟨b+77,3,some (cell s.regs.rdi q,8),none⟩,
   ⟨b+80,4,none,none⟩,
   ⟨b+84,7,some (topicSlot s.regs.rdi q+288,8),none⟩,
   ⟨b+91,4,none,none⟩,
   ⟨b+95,3,none,some (cell s.regs.rdi q,8)⟩,
   ⟨b+98,4,none,some (cell s.regs.rdi q+8,8)⟩,
   ⟨b+102,7,none,some (topicSlot s.regs.rdi q+288,8)⟩,
   ⟨b+109,4,none,some (s.regs.rsi+40,8)⟩,
   ⟨b+113,4,none,some (s.regs.rsi+48,8)⟩,
   ⟨b+117,5,none,some (frame s,8)⟩]
def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+122,4,none,none⟩,
   ⟨b+126,1,some (s.regs.rsp,8),none⟩]
def events (b : Word) (s : Cpu) (q : Request) :=
  initial b s q ++ GSSendGraft.X86_64.events (b-11104) (nested s) q.graft ++ epilogue b s
def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u v, Segment r b s (initial b s q) u ∧
    GSSendGraft.X86_64.Run r (b-11104) u v q.graft ∧
    GSSendGraft.X86_64.events (b-11104) u q.graft =
      GSSendGraft.X86_64.events (b-11104) (nested s) q.graft ∧
    Segment r b v (epilogue b s) t

end Libp2p.MeshAdd.X86_64
