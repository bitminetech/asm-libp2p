import Requirements.ScoreInvalidX86_64Equal
import Models.ScoreRejectedX86_64
import Requirements.ScoreRejected

namespace Libp2p.ScoreRejected.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 64
def slot (s : Cpu) := s.regs.rsp - 56
def arg (s : Cpu) := slot s + 24
def localBytes (s : Cpu) := Region (frame s) 64
def changes (s : Cpu) (c : Config) (a : Word) :=
  Region (frame s) 8 a ∨ Region (slot s+8) 40 a ∨ Region s.regs.rdi c.size a
def edits (s : Cpu) (q : Request) := changes s q.cfg
def owned (s : Cpu) (q : Request) (a : Word) := localBytes s a ∨ edits s q a
def spills (s : Cpu) := write s.mem (slot s) s.regs.rdi
def nested (s : Cpu) : Cpu := {s with regs := {s.regs with rsp := frame s, rsi := arg s}}
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+78)
def started (s : Cpu) (c : Config) := initRequest write (arg s) c (spills s)
def after (b : Word) (s : Cpu) (c : Config) := applyOne .x86_64 c write s.regs.rdi (arg s) (save b s)
def finish (b : Word) (s : Cpu) (c : Config) := reference .x86_64 c write s.regs.rdi (arg s) (save b s)
def result (b : Word) (s : Cpu) (q : Request) :=
  finish b s q.cfg (first s.regs.rsi) q.rows (started s q.cfg)
def raised (f : BitVec 32) (d : ScoreInvalid.Request) :=
  if ScoreInvalid.active d then f ||| BehaviourPenalty.X86_64.stickyBits (ScoreInvalid.increment .x86_64 d).2 else f
def half (m : Mem) (p : Word) := Value.zext .w (m.readSize .w p)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 24, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1

/-- Input data and mapping obligations for each prefix in the reference scan. -/
def RowsAt (rights : Rights) (b : Word) (s : Cpu) (c : Config) :
    Word → List Delivery → Mem → BitVec 32 → Prop
  | _, [], _, _ => True
  | a, x::xs, m, f =>
    half m a = word x.peer ∧ rights.read a 2 ∧
    (∀ t : Cpu, t.rip = b+2880 → t.ms = none → t.regs.rsp = frame s →
      t.regs.rdi = s.regs.rdi → t.regs.rsi = arg s →
      t.mem = save b s (prepare write (arg s) a x xs m) → t.mxcsr = f →
      ScoreInvalid.X86_64.Boundary rights (b+2880) t (charge c x)) ∧
    RowsAt rights b s c (a+2) xs (after b s c a x xs m) (raised f (charge c x))

structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : b.toNat + 2880 + 143 ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalBody : canonical (b+2880) = true
  valid : Valid q
  stateSpan : s.regs.rdi.toNat + q.cfg.size ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  requestSpan : s.regs.rsi.toNat + 48 ≤ 2^64
  requestAlign : s.regs.rsi.toNat % 8 = 0
  requestRead : rights.read s.regs.rsi 8 ∧ rights.read (s.regs.rsi+8) 8
  header : Header (read s.mem) s.regs.rsi q
  slots : Peers (half s.mem) (first s.regs.rsi) q.rows
  counters : ∀ x ∈ q.rows, ∀ a, BehaviourPenalty.X86_64.InWord a
    (ScoreInvalid.cell s.regs.rdi (charge q.cfg x)) → Region s.regs.rdi q.cfg.size a
  rows : RowsAt rights b s q.cfg (first s.regs.rsi) q.rows (started s q.cfg) s.mxcsr
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 64 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ i, i+8 ≤ 64 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧
    ¬Region (b+2880) 143 a ∧ ¬Region s.regs.rsp 8 a ∧ ¬Region (ret s) 1 a ∧ ¬Region s.regs.rsi 48 a
  reserved : ∀ a, Region (slot s) 8 a → ¬edits s q a
  disjoint : ∀ a, localBytes s a → ¬Region s.regs.rdi q.cfg.size a
  outside : ¬Region b image.length (ret s)

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 2 => some (s.regs.rsi,8)
    | 3 => some (s.regs.rsi+8,8)
    | 9 => some (s.regs.rsi,2)
    | 15 => some (s.regs.rsp,8)
    | 18 => some (s.regs.rsp+8,8)
    | 19 => some (s.regs.rsp+16,8)
    | 23 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 5 => some (s.regs.rsp+32,8)
    | 6 => some (s.regs.rsp+40,8)
    | 12 => some (s.regs.rsp+8,8)
    | 13 => some (s.regs.rsp+16,8)
    | 14 => some (s.regs.rsp+24,8)
    | 17 => some (s.regs.rsp-8,8)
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
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.mmx = s.mmx

def Preserved (s t : Cpu) : Prop := Kept s t ∧ t.rip = ret s ∧
  t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none



def Footprint (s t : Cpu) (q : Request) : Prop :=
  ∀ a, ¬owned s q a → t.mem.read a = s.mem.read a

def initial (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,4,none,none⟩,
   ⟨b+4,4,none,some (slot s,8)⟩]
def initTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+8,3,some (s.regs.rsi,8),none⟩,
   ⟨b+11,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+15,4,none,none⟩,
   ⟨b+19,5,none,some (slot s+32,8)⟩,
   ⟨b+24,9,none,some (slot s+40,8)⟩]
def invoke (b : Word) (s : Cpu) (cursor : Word) : List Observation :=
  [⟨b+33,3,none,none⟩,
   ⟨b+36,2,none,none⟩,
   ⟨b+38,3,some (cursor,2),none⟩,
   ⟨b+41,4,none,none⟩,
   ⟨b+45,4,none,none⟩,
   ⟨b+49,5,none,some (slot s+8,8)⟩,
   ⟨b+54,5,none,some (slot s+16,8)⟩,
   ⟨b+59,5,none,some (slot s+24,8)⟩,
   ⟨b+64,4,some (slot s,8),none⟩,
   ⟨b+68,5,none,none⟩,
   ⟨b+73,5,none,some (frame s,8)⟩]
def resumeTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+78,5,some (slot s+8,8),none⟩,
   ⟨b+83,5,some (slot s+16,8),none⟩,
   ⟨b+88,2,none,none⟩]
def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+33,3,none,none⟩,
   ⟨b+36,2,none,none⟩,
   ⟨b+90,2,none,none⟩,
   ⟨b+92,4,none,none⟩,
   ⟨b+96,1,some (s.regs.rsp,8),none⟩]
def schedule (b : Word) (s : Cpu) (c : Config) : Word → List Delivery →
    List Observation × List (List BehaviourPenalty.X86_64.Event)
  | _, [] => (epilogue b s, [])
  | cursor, x::xs =>
    let es := ScoreInvalid.X86_64.events (b+2880) (nested s) (charge c x)
    let rest := schedule b s c (cursor+2) xs
    (invoke b s cursor ++ es.1 ++ resumeTrace b s ++ rest.1,es.2 :: rest.2)
def events (b : Word) (s : Cpu) (q : Request) :=
  let rest := schedule b s q.cfg (first s.regs.rsi) q.rows
  (initial b s ++ initTrace b s ++ rest.1, rest.2)

def Loop (r : Rights) (b : Word) (s : Cpu) (c : Config) : Word → List Delivery → Cpu → Cpu → Prop
  | _, [], t, u => Segment r b t (epilogue b s) u
  | cursor, x::xs, t, u => ∃ a y z, Segment r b t (invoke b s cursor) a ∧
      ScoreInvalid.X86_64.Execution r (b+2880) a y (charge c x) ∧
      ScoreInvalid.X86_64.events (b+2880) a (charge c x) =
        ScoreInvalid.X86_64.events (b+2880) (nested s) (charge c x) ∧
      Segment r b y (resumeTrace b s) z ∧ Loop r b s c (cursor+2) xs z u

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ v w, Segment r b s (initial b s) v ∧ Segment r b v (initTrace b s) w ∧
    Loop r b s q.cfg (first s.regs.rsi) q.rows w t

end Libp2p.ScoreRejected.X86_64
