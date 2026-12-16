import Requirements.SeenDropTailX86_64Equal
import Models.SeenExpireX86_64
import Requirements.SeenExpire

namespace Libp2p.SeenExpire.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 48
def slot (s : Cpu) := s.regs.rsp - 40
def localBytes (s : Cpu) := Region (frame s) 48
def edits (s : Cpu) (q : Request) (a : Word) :=
  Region (frame s) 8 a ∨ Region (s.regs.rsi+8) 8 a ∨ Region s.regs.rcx 8 a ∨
    Region s.regs.rdi (4*(2*q.cfg.capacity)) a
def owned (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ edits s q a

def spills (s : Cpu) :=
  write (write (write (write s.mem (slot s) s.regs.rdi) (slot s+8) s.regs.rsi)
    (slot s+16) s.regs.rdx) (slot s+24) s.regs.rcx
def nested (s : Cpu) : Cpu := {s with regs := {s.regs with rsp := frame s}}
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+110)
def after (b : Word) (s : Cpu) (c : Config) :=
  evict c SeenDropTail.X86_64.write write (save b s) s.regs.rdi s.regs.rsi s.regs.rcx
def finish (b : Word) (s : Cpu) (c : Config) :=
  reference c SeenDropTail.X86_64.write write (save b s) s.regs.rdi s.regs.rsi s.regs.rcx
def result (b : Word) (s : Cpu) (q : Request) := finish b s q.cfg q.rows (spills s)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 33, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

/-- Reference-prefix input layouts for the borrowed index, request, rows and count. -/
def RowsAt (rights : Rights) (b : Word) (s : Cpu) (c : Config) : List Row → Mem → Prop
  | [], m => read m s.regs.rcx = 0
  | x :: xs, m =>
    read m s.regs.rcx = word (xs.length+1) ∧ Fields (read m) s.regs.rsi c ∧
    read m (timestamp s.regs.rdx x) = x.stamp ∧
    (expired c x = true →
      (∀ t : Cpu, t.rip = b+48672 → t.ms = none → t.regs.rsp = frame s →
        t.regs.rdi = s.regs.rdi → t.regs.rsi = s.regs.rsi →
        t.regs.rdx = s.regs.rdx → t.regs.rcx = s.regs.rcx →
        t.mem = save b s (prepare write s.regs.rsi x m) →
        SeenDropTail.X86_64.Boundary rights (b+48672) t (dropRequest c x xs)) ∧
      RowsAt rights b s c xs (after b s c x xs m))

structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : b.toNat + 48672 + 15 + IdxDel.X86_64.image.length ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalBody : canonical (b+48672) = true
  valid : Valid q
  layout : Layout q.cfg s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx
  fields : Fields (read s.mem) s.regs.rsi q.cfg
  used : read s.mem s.regs.rcx = word q.rows.length
  rows : RowsAt rights b s q.cfg q.rows (spills s)
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 48 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ i, i+8 ≤ 48 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  usedRead : rights.read s.regs.rcx 8
  header : ∀ i, i+8 ≤ 56 → rights.read (s.regs.rsi+word i) 8
  targetWrite : rights.write (s.regs.rsi+8) 8
  times : ∀ i, i+8 ≤ 96*q.cfg.capacity → rights.read (s.regs.rdx+word i) 8
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (b+48672) (15+IdxDel.X86_64.image.length) a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  reserved : ∀ a, localBytes s a → ¬Region s.regs.rdi (4*(2*q.cfg.capacity)) a ∧
    ¬Region s.regs.rcx 8 a ∧ ¬Region s.regs.rsi 56 a ∧ ¬Region s.regs.rdx (96*q.cfg.capacity) a
  outside : ¬Region b image.length (ret s)

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 5 | 32 => some (s.regs.rsp,8)
    | 6 => some (s.regs.rsp+8,8)
    | 7 => some (s.regs.rsp+16,8)
    | 8 => some (s.regs.rsp+24,8)
    | 9 => some (s.regs.rcx,8)
    | 12 => some (s.regs.rsi+24,8)
    | 13 => some (s.regs.rsi+32,8)
    | 21 => some (s.regs.rax+40,8)
    | 22 => some (s.regs.rsi+48,8)
    | 24 => some (s.regs.rsi+40,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 3 => some (s.regs.rsp+16,8)
    | 4 => some (s.regs.rsp+24,8)
    | 27 => some (s.regs.rsi+8,8)
    | 28 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 33)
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
   ⟨b+4,4,none,some (slot s,8)⟩,
   ⟨b+8,5,none,some (slot s+8,8)⟩,
   ⟨b+13,5,none,some (slot s+16,8)⟩,
   ⟨b+18,5,none,some (slot s+24,8)⟩]

def inspectCount (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,4,some (slot s,8),none⟩,
   ⟨b+27,5,some (slot s+8,8),none⟩,
   ⟨b+32,5,some (slot s+16,8),none⟩,
   ⟨b+37,5,some (slot s+24,8),none⟩,
   ⟨b+42,3,some (s.regs.rcx,8),none⟩,
   ⟨b+45,3,none,none⟩,
   ⟨b+48,2,none,none⟩]

def inspectTime (b : Word) (s : Cpu) (x : Row) : List Observation :=
  [⟨b+50,4,some (s.regs.rsi+24,8),none⟩,
   ⟨b+54,4,some (s.regs.rsi+32,8),none⟩,
   ⟨b+58,3,none,none⟩,
   ⟨b+61,3,none,none⟩,
   ⟨b+64,4,none,none⟩,
   ⟨b+68,3,none,none⟩,
   ⟨b+71,3,none,none⟩,
   ⟨b+74,4,none,none⟩,
   ⟨b+78,3,none,none⟩,
   ⟨b+81,4,some (timestamp s.regs.rdx x,8),none⟩,
   ⟨b+85,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+89,3,none,none⟩,
   ⟨b+92,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+96,3,none,none⟩,
   ⟨b+99,2,none,none⟩]

def invoke (b : Word) (s : Cpu) : List Observation :=
  [⟨b+101,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+105,5,none,some (frame s,8)⟩]

def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+112,2,none,none⟩,
   ⟨b+114,4,none,none⟩,
   ⟨b+118,1,some (s.regs.rsp,8),none⟩]

def schedule (b : Word) (s : Cpu) (c : Config) : List Row → List Observation
  | [] => inspectCount b s ++ epilogue b s
  | r :: rs => inspectCount b s ++ inspectTime b s r ++
    if expired c r then invoke b s ++ SeenDropTail.X86_64.events (b+48672) (nested s) (dropRequest c r rs)
      ++ [⟨b+110,2,none,none⟩] ++ schedule b s c rs
    else epilogue b s

def events (b : Word) (s : Cpu) (q : Request) := initial b s ++ schedule b s q.cfg q.rows

def Loop (rights : Rights) (b : Word) (s : Cpu) (c : Config) : List Row → Cpu → Cpu → Prop
  | [], t, u => ∃ w, Segment rights b t (inspectCount b s) w ∧ Segment rights b w (epilogue b s) u
  | r :: rs, t, u => ∃ v w, Segment rights b t (inspectCount b s) v ∧ Segment rights b v (inspectTime b s r) w ∧
    if expired c r then ∃ x y z, Segment rights b w (invoke b s) x ∧
      SeenDropTail.X86_64.Run rights (b+48672) x y (dropRequest c r rs) ∧
      SeenDropTail.X86_64.events (b+48672) x (dropRequest c r rs) =
        SeenDropTail.X86_64.events (b+48672) (nested s) (dropRequest c r rs) ∧
      Segment rights b y [⟨b+110,2,none,none⟩] z ∧ Loop rights b s c rs z u
    else Segment rights b w (epilogue b s) u

def Run (rights : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ v, Segment rights b s (initial b s) v ∧ Loop rights b s q.cfg q.rows v t

end Libp2p.SeenExpire.X86_64
