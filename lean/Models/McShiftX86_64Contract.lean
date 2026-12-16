import Requirements.McDropTailX86_64Equal
import Models.McShiftX86_64
import Requirements.McShift

namespace Libp2p.McShift.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 64
def slot (s : Cpu) := s.regs.rsp - 56
def arg (s : Cpu) := slot s + 8
def count (s : Cpu) := s.regs.rdi + 1552
def localBytes (s : Cpu) := Region (frame s) 64
def changes (s : Cpu) (c : Config) (a : Word) :=
  Region (frame s) 8 a ∨ Region (arg s) 40 a ∨ Region (frame s-64) 64 a ∨ Region s.regs.rdi c.extent a
def edits (s : Cpu) (q : Request) := changes s q.cfg
def owned (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ edits s q a
def spills (s : Cpu) := write s.mem (slot s) s.regs.rdi
def nested (s : Cpu) : Cpu := {s with regs := {s.regs with rsp := frame s, rsi := arg s}}
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+141)
def free (b : Word) (s : Cpu) := McDropTail.X86_64.spill (b-48384) (nested s)
def del (b : Word) (s : Cpu) (m : Mem) :=
  write m (McDropTail.X86_64.slot (nested s)) (b-48384+97)
def after (b : Word) (s : Cpu) (c : Config) :=
  evict c write McDropTail.X86_64.write s.regs.rdi (arg s) (save b s) (free b s) (del b s)
def finish (b : Word) (s : Cpu) (c : Config) :=
  reference c write McDropTail.X86_64.write s.regs.rdi (arg s) (save b s) (free b s) (del b s)
def result (b : Word) (s : Cpu) (q : Request) := finish b s q.cfg q.rows (spills s)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 35, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

/-- Input data and mapping obligations for each prefix in the reference scan. -/
def RowsAt (rights : Rights) (b : Word) (s : Cpu) (c : Config) : List Row → Mem → Prop
  | [], m => read m (count s) = 0
  | x :: xs, m =>
    read m (count s) = word (xs.length+1) ∧ Fields (read m) s.regs.rdi c ∧
    read m (s.regs.rdi+offset c x+64) = x.stamp ∧
    rights.read (s.regs.rdi+offset c x+64) 8 ∧
    (expired c x = true →
      read m (s.regs.rdi+offset c x+48) = x.heap.offset ∧
      rights.read (s.regs.rdi+offset c x+48) 8 ∧
      (∀ t : Cpu, t.rip = b-48384 → t.ms = none → t.regs.rsp = frame s →
        t.regs.rdi = s.regs.rdi → t.regs.rsi = arg s →
        t.mem = save b s (prepare write (arg s) c x m) →
        McDropTail.X86_64.Boundary rights (b-48384) t (dropRequest c x xs) ∧
        ∀ a, McDropTail.X86_64.owned t (dropRequest c x xs) a → changes s c a) ∧
      RowsAt rights b s c xs (after b s c x xs m))

structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : b.toNat + 153 ≤ 2^64
  lower : 48384 + 50816 ≤ b.toNat
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalBody : canonical (b-48384) = true
  valid : Valid q
  stateSpan : s.regs.rdi.toNat + q.cfg.extent ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  fields : Fields (read s.mem) s.regs.rdi q.cfg
  used : read s.mem (count s) = word q.rows.length
  rows : RowsAt rights b s q.cfg q.rows (spills s)
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 128 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ i, i+8 ≤ 64 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  usedRead : rights.read (count s) 8
  header : ∀ i, i+8 ≤ 1576 → rights.read (s.regs.rdi+word i) 8
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (b-48384) 102 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a
  reserved : ∀ a, Region (slot s) 8 a → ¬edits s q a
  disjoint : ∀ a, Region (frame s-64) 128 a → ¬Region s.regs.rdi q.cfg.extent a
  outside : ¬Region b image.length (ret s)

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 2 => some (s.regs.rsp,8)
    | 3 => some (s.regs.rdi+1552,8)
    | 6 => some (s.regs.rdi+1544,8)
    | 7 => some (s.regs.rdi+1400,8)
    | 13 => some (s.regs.rdi+1416,8)
    | 16 => some (s.regs.rdi+1392,8)
    | 18 => some (s.regs.rsi+64,8)
    | 19 => some (s.regs.rdi+808,8)
    | 20 => some (s.regs.rdi+1568,8)
    | 22 => some (s.regs.rsi+48,8)
    | 34 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 24 => some (s.regs.rsp+8,8)
    | 25 => some (s.regs.rsp+16,8)
    | 26 => some (s.regs.rsp+24,8)
    | 27 => some (s.regs.rsp+32,8)
    | 28 => some (s.regs.rsp+40,8)
    | 30 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 35)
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
   ⟨b+4,4,none,some (slot s,8)⟩]

def inspectCount (b : Word) (s : Cpu) : List Observation :=
  [⟨b+8,4,some (slot s,8),none⟩,
   ⟨b+12,7,some (s.regs.rdi+1552,8),none⟩,
   ⟨b+19,3,none,none⟩,
   ⟨b+22,2,none,none⟩]

def inspectTime (b : Word) (s : Cpu) (c : Config) (x : Row) : List Observation :=
  [⟨b+24,7,some (s.regs.rdi+1544,8),none⟩,
   ⟨b+31,7,some (s.regs.rdi+1400,8),none⟩,
   ⟨b+38,3,none,none⟩,
   ⟨b+41,3,none,none⟩,
   ⟨b+44,4,none,none⟩,
   ⟨b+48,3,none,none⟩,
   ⟨b+51,3,none,none⟩,
   ⟨b+54,7,some (s.regs.rdi+1416,8),none⟩,
   ⟨b+61,3,none,none⟩,
   ⟨b+64,4,none,none⟩,
   ⟨b+68,7,some (s.regs.rdi+1392,8),none⟩,
   ⟨b+75,4,none,none⟩,
   ⟨b+79,4,some (s.regs.rdi+offset c x+64,8),none⟩,
   ⟨b+83,7,some (s.regs.rdi+808,8),none⟩,
   ⟨b+90,7,some (s.regs.rdi+1568,8),none⟩,
   ⟨b+97,2,none,none⟩]

def invoke (b : Word) (s : Cpu) (c : Config) (x : Row) : List Observation :=
  [⟨b+99,4,some (s.regs.rdi+offset c x+48,8),none⟩,
   ⟨b+103,3,none,none⟩,
   ⟨b+106,5,none,some (slot s+8,8)⟩,
   ⟨b+111,5,none,some (slot s+16,8)⟩,
   ⟨b+116,5,none,some (slot s+24,8)⟩,
   ⟨b+121,5,none,some (slot s+32,8)⟩,
   ⟨b+126,5,none,some (slot s+40,8)⟩,
   ⟨b+131,5,none,none⟩,
   ⟨b+136,5,none,some (frame s,8)⟩]

def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+146,2,none,none⟩,
   ⟨b+148,4,none,none⟩,
   ⟨b+152,1,some (s.regs.rsp,8),none⟩]

def schedule (b : Word) (s : Cpu) (c : Config) : List Row → List Observation
  | [] => inspectCount b s ++ epilogue b s
  | r :: rs => inspectCount b s ++ inspectTime b s c r ++
    if expired c r then invoke b s c r ++ McDropTail.X86_64.events (b-48384) (nested s) (dropRequest c r rs)
      ++ [⟨b+141,5,none,none⟩] ++ schedule b s c rs
    else epilogue b s

def events (b : Word) (s : Cpu) (q : Request) := initial b s ++ schedule b s q.cfg q.rows

def Loop (rights : Rights) (b : Word) (s : Cpu) (c : Config) : List Row → Cpu → Cpu → Prop
  | [], t, u => ∃ w, Segment rights b t (inspectCount b s) w ∧ Segment rights b w (epilogue b s) u
  | r :: rs, t, u => ∃ v w, Segment rights b t (inspectCount b s) v ∧ Segment rights b v (inspectTime b s c r) w ∧
    if expired c r then ∃ x y z, Segment rights b w (invoke b s c r) x ∧
      McDropTail.X86_64.Run rights (b-48384) x y (dropRequest c r rs) ∧
      McDropTail.X86_64.events (b-48384) x (dropRequest c r rs) =
        McDropTail.X86_64.events (b-48384) (nested s) (dropRequest c r rs) ∧
      Segment rights b y [⟨b+141,5,none,none⟩] z ∧ Loop rights b s c rs z u
    else Segment rights b w (epilogue b s) u

def Run (rights : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ v, Segment rights b s (initial b s) v ∧ Loop rights b s q.cfg q.rows v t

end Libp2p.McShift.X86_64
