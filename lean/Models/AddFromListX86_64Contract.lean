import Requirements.MeshAddX86_64Equal
import Models.AddFromListX86_64
import Requirements.AddFromList

namespace Libp2p.AddFromList.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 112
def slot (s : Cpu) := frame s+8
def arg (s : Cpu) := frame s+48
def nested (s : Cpu) := (s.setReg .q .rsp (frame s)).setReg .q .rsi (arg s)
def edits (s : Cpu) (q : Request) (a : Word) := ∃ x ∈ q.rows, MeshAdd.X86_64.owned (nested s) x a
def owned (s : Cpu) (q : Request) (a : Word) := Region (frame s) 112 a ∨ edits s q a
def spills (s : Cpu) := write (write s.mem (frame s+8) s.regs.rdi) (frame s+16) s.regs.rsi
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+78)
def submit (b : Word) (s : Cpu) (x : Entry) (m : Mem) :=
  MeshAdd.X86_64.result (b-30048) {nested s with mem := save b s m} x
def after (b : Word) (s : Cpu) (a : Word) (x : Entry) (xs : List Entry) (m : Mem) :=
  submit b s x (prepare write (frame s) a x xs m)
def finish (b : Word) (s : Cpu) := reference write (submit b s) (frame s)
def result (b : Word) (s : Cpu) (q : Request) := finish b s s.regs.rdx q.rows (spills s)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 26, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def RowsAt (r : Rights) (b : Word) (s : Cpu) (q : Request) : Word → List Entry → Mem → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    r.read a 4 ∧ (∀ j < 4, Region s.regs.rdx (4*q.rows.length) (a+word j)) ∧
    (∀ t : Cpu, t.rip = b-30048 → t.ms = none → t.regs.rsp = frame s →
      t.regs.rdi = s.regs.rdi → t.regs.rsi = arg s →
      t.mem = save b s (prepare write (frame s) a x xs m) →
      MeshAdd.X86_64.Boundary r (b-30048) t x) ∧
    RowsAt r b s q (a+4) xs (after b s a x xs m)

structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : 30048 ≤ b.toNat ∧ b.toNat + 102 ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalBody : canonical (b-30048) = true
  valid : Valid q
  stateSpan : s.regs.rdi.toNat + q.size ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  requestSpan : s.regs.rsi.toNat + 24 ≤ 2^64
  requestAlign : s.regs.rsi.toNat % 8 = 0
  requestRead : ∀ i, i = 0 ∨ i = 8 ∨ i = 16 → rights.read (s.regs.rsi+word i) 8
  listSpan : s.regs.rdx.toNat + 4*q.rows.length ≤ 2^64
  listAlign : s.regs.rdx.toNat % 4 = 0
  header : Header (read s.mem) s.regs.rsi q
  slots : Peers (s.mem.readSize .d) s.regs.rdx q.rows
  rows : RowsAt rights b s q s.regs.rdx q.rows (spills s)
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 192 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ i, i+8 ≤ 112 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧
    ¬Region (ret s) 1 a ∧ ¬Region s.regs.rsi 24 a ∧ ¬Region s.regs.rdx (4*q.rows.length) a
  reserved : ∀ a, Region (frame s) 48 a → ¬edits s q a
  outside : ¬Region b image.length (ret s)

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rsi+8,8)
    | 6 => some (s.regs.rdx,4)
    | 12 => some (s.regs.rsi,8)
    | 14 => some (s.regs.rsi+16,8)
    | 16 => some (s.regs.rsp,8)
    | 19 => some (s.regs.rsp+16,8)
    | 20 => some (s.regs.rsp+24,8)
    | 21 => some (s.regs.rsp+8,8)
    | 25 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 9 => some (s.regs.rsp+16,8)
    | 10 => some (s.regs.rsp+24,8)
    | 11 => some (s.regs.rsp+40,8)
    | 13 => some (s.regs.rsp+48,8)
    | 15 => some (s.regs.rsp+56,8)
    | 18 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 26)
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
  [⟨b+0,4,none,none⟩,
   ⟨b+4,4,none,some (frame s+8,8)⟩,
   ⟨b+8,5,none,some (frame s+16,8)⟩,
   ⟨b+13,4,some (s.regs.rsi+8,8),none⟩]
def invoke (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+17,3,none,none⟩,
   ⟨b+20,2,none,none⟩,
   ⟨b+22,2,some (a,4),none⟩,
   ⟨b+24,4,none,none⟩,
   ⟨b+28,4,none,none⟩,
   ⟨b+32,5,none,some (frame s+24,8)⟩,
   ⟨b+37,5,none,some (frame s+32,8)⟩,
   ⟨b+42,5,none,some (frame s+48,8)⟩,
   ⟨b+47,3,some (s.regs.rsi,8),none⟩,
   ⟨b+50,5,none,some (frame s+56,8)⟩,
   ⟨b+55,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+59,5,none,some (frame s+64,8)⟩,
   ⟨b+64,4,some (frame s+8,8),none⟩,
   ⟨b+68,5,none,none⟩,
   ⟨b+73,5,none,some (frame s,8)⟩]
def resumeTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+78,5,some (frame s+24,8),none⟩,
   ⟨b+83,5,some (frame s+32,8),none⟩,
   ⟨b+88,5,some (frame s+16,8),none⟩,
   ⟨b+93,2,none,none⟩]
def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+17,3,none,none⟩,
   ⟨b+20,2,none,none⟩,
   ⟨b+95,2,none,none⟩,
   ⟨b+97,4,none,none⟩,
   ⟨b+101,1,some (s.regs.rsp,8),none⟩]

def schedule (b : Word) (s : Cpu) : Word → List Entry → List Observation
  | _, [] => epilogue b s
  | a, x::xs => invoke b s a ++ MeshAdd.X86_64.events (b-30048) (nested s) x ++
    resumeTrace b s ++ schedule b s (a+4) xs
def events (b : Word) (s : Cpu) (q : Request) :=
  initial b s ++ schedule b s s.regs.rdx q.rows

def Loop (r : Rights) (b : Word) (s : Cpu) : Word → List Entry → Cpu → Cpu → Prop
  | _, [], t, u => Segment r b t (epilogue b s) u
  | a, x::xs, t, u => ∃ v y z, Segment r b t (invoke b s a) v ∧
      MeshAdd.X86_64.Run r (b-30048) v y x ∧
      MeshAdd.X86_64.events (b-30048) v x = MeshAdd.X86_64.events (b-30048) (nested s) x ∧
      Segment r b y (resumeTrace b s) z ∧ Loop r b s (a+4) xs z u
def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ v, Segment r b s (initial b s) v ∧ Loop r b s s.regs.rdx q.rows v t

end Libp2p.AddFromList.X86_64
