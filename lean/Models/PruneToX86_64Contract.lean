import Requirements.BackoffSecsX86_64Equal
import Requirements.GSSendPruneX86_64Equal
import Models.PruneToX86_64
import Requirements.PruneTo

namespace Libp2p.PruneTo.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q

def frame (s : Cpu) := s.regs.rsp - 112
def slot (s : Cpu) := frame s+8
def nested (s : Cpu) := (s.setReg .q .rsp (frame s)).setReg .q .rsi (frame s+32)
def edits (s : Cpu) (q : Request) := GSSendPrune.X86_64.footprint (nested s) q.prune
def owned (s : Cpu) (q : Request) (a : Word) := Region (frame s) 112 a ∨ edits s q a
def spills (s : Cpu) := write s.mem (slot s) s.regs.rdi
def joined (s : Cpu) (q : Request) :=
  extendBackoff write s.regs.rdi (frame s) q (spills s)
def saveLink (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+127)
def convert (b : Word) (s : Cpu) (v : Word) (m : Mem) := write (saveLink b s m) (frame s+96) v
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+141)
def send (b : Word) (s : Cpu) (q : GSSendPrune.Request) (m : Mem) :=
  GSSendPrune.X86_64.result (b-7584) {nested s with mem := save b s m} q
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write (convert b s) (send b s) s.regs.rdi (frame s) q (spills s)
def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 32, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def fields (s : Cpu) (q : Request) (a : Word) :=
  a = s.regs.rsi ∨
  a = s.regs.rsi+8 ∨
  a = s.regs.rsi+16 ∨
  a = s.regs.rdi+1352 ∨
  a = s.regs.rdi+1360 ∨
  a = s.regs.rdi+1328 ∨
  a = s.regs.rdi+1344 ∨
  a = s.regs.rsi+24 ∨ a = cell s.regs.rdi q+16
def changes (s : Cpu) (q : Request) (a : Word) := a = cell s.regs.rdi q+16
structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : 7584 ≤ b.toNat ∧ b.toNat + 146 ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalBody : canonical (b-7584) = true
  valid : Valid q
  stateSpan : s.regs.rdi.toNat + q.prune.heap.extent ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  requestSpan : s.regs.rsi.toNat + 32 ≤ 2^64
  requestAlign : s.regs.rsi.toNat % 8 = 0
  inputs : Inputs (read s.mem) s.regs.rdi s.regs.rsi q
  readField : ∀ a, fields s q a → rights.read a 8
  writeField : ∀ a, changes s q a → rights.write a 8
  data : ∀ a, fields s q a ∨ changes s q a → ∀ x, Region a 8 x →
    Region s.regs.rdi q.prune.heap.extent x ∨ Region s.regs.rsi 32 x
  cellData : ∀ a, Region (cell s.regs.rdi q+16) 8 a → Region s.regs.rdi q.prune.heap.extent a
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 176 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ i, i+8 ≤ 112 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  disjoint : ∀ a, Region (frame s) 112 a → ¬Region s.regs.rdi q.prune.heap.extent a ∧ ¬Region s.regs.rsi 32 a
  readonly : ∀ a, Region s.regs.rsi 32 a → ¬owned s q a
  canonicalConvert : canonical (b-64) = true
  reserved : ∀ a, Region (frame s) 32 a → ¬edits s q a
  outside : ¬Region b image.length (ret s)

  converter : ∀ t : Cpu, t.rip = b-64 → t.ms = none → t.regs.rsp = frame s →
    t.regs.rdi = frame s+24 → t.regs.rsi = frame s+96 →
    t.mem = saveLink b s (joined s q) → BackoffSecs.X86_64.Entry (b-64) t
  prune : ∀ t : Cpu, t.rip = b-7584 → t.ms = none → t.regs.rsp = frame s →
    t.regs.rdi = s.regs.rdi → t.regs.rsi = frame s+32 →
    t.mem = save b s (convert b s (seconds q) (joined s q)) → GSSendPrune.X86_64.Boundary rights (b-7584) t q.prune

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 2 => some (s.regs.rsi,8)
    | 3 => some (s.regs.rsi+8,8)
    | 4 => some (s.regs.rsi+16,8)
    | 5 => some (s.regs.rdi+1352,8)
    | 9 => some (s.regs.rdi+1360,8)
    | 12 => some (s.regs.rdi+1328,8)
    | 14 => some (s.regs.rdi+1344,8)
    | 15 => some (s.regs.rsi+24,8)
    | 16 => some (s.regs.r8+16,8)
    | 27 | 31 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 20 => some (s.regs.r8+16,8)
    | 21 => some (s.regs.rsp+64,8)
    | 22 => some (s.regs.rsp+72,8)
    | 23 => some (s.regs.rsp+16,8)
    | 26 | 29 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 32)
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
   ⟨b+4,4,none,some (frame s+8,8)⟩,
   ⟨b+8,3,some (s.regs.rsi,8),none⟩,
   ⟨b+11,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+15,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+19,7,some (s.regs.rdi+1352,8),none⟩,
   ⟨b+26,4,none,none⟩,
   ⟨b+30,3,none,none⟩,
   ⟨b+33,4,none,none⟩,
   ⟨b+37,7,some (s.regs.rdi+1360,8),none⟩,
   ⟨b+44,3,none,none⟩,
   ⟨b+47,7,none,none⟩,
   ⟨b+54,7,some (s.regs.rdi+1328,8),none⟩,
   ⟨b+61,7,none,none⟩,
   ⟨b+68,7,some (s.regs.rdi+1344,8),none⟩,
   ⟨b+75,4,some (s.regs.rsi+24,8),none⟩,
   ⟨b+79,4,some (cell s.regs.rdi q+16,8),none⟩,
   ⟨b+83,3,none,none⟩,
   ⟨b+86,3,none,none⟩,
   ⟨b+89,4,none,none⟩,
   ⟨b+93,4,none,some (cell s.regs.rdi q+16,8)⟩,
   ⟨b+97,5,none,some (frame s+72,8)⟩,
   ⟨b+102,5,none,some (frame s+80,8)⟩,
   ⟨b+107,5,none,some (frame s+24,8)⟩,
   ⟨b+112,5,none,none⟩,
   ⟨b+117,5,none,none⟩,
   ⟨b+122,5,none,some (frame s,8)⟩]
def middle (b : Word) (s : Cpu) : List Observation :=
  [⟨b+127,4,some (frame s+8,8),none⟩,
   ⟨b+131,5,none,none⟩,
   ⟨b+136,5,none,some (frame s,8)⟩]
def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+141,4,none,none⟩,
   ⟨b+145,1,some (s.regs.rsp,8),none⟩]
def conversion (b : Word) (s : Cpu) :=
  BackoffSecs.X86_64.path.map (BackoffSecs.X86_64.eventAt (b-64) (frame s+24) (frame s+96) (frame s))
def events (b : Word) (s : Cpu) (q : Request) :=
  (initial b s q).map (Sum.inl (β:=BackoffSecs.X86_64.Event)) ++
    (conversion b s).map Sum.inr ++ (middle b s).map Sum.inl ++
    (GSSendPrune.X86_64.events (b-7584) (nested s) q.prune).map Sum.inl ++
    (epilogue b s).map Sum.inl

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u v y z, Segment r b s (initial b s q) u ∧
    BackoffSecs.X86_64.Run (b-64) u v ∧ BackoffSecs.X86_64.callTrace (b-64) u = conversion b s ∧
    Segment r b v (middle b s) y ∧ GSSendPrune.X86_64.Run r (b-7584) y z q.prune ∧
    GSSendPrune.X86_64.events (b-7584) y q.prune =
      GSSendPrune.X86_64.events (b-7584) (nested s) q.prune ∧
    Segment r b z (epilogue b s) t

end Libp2p.PruneTo.X86_64
