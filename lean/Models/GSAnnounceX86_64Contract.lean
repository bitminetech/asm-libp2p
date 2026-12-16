import Requirements.GsReadyX86_64Equal
import Requirements.GSSendSubX86_64Equal
import Models.GSAnnounceX86_64
import Requirements.GSAnnounce

namespace Libp2p.GSAnnounce.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def ret (s : Cpu) := s.mem.readSize .q s.regs.rsp
def write (m : Mem) := m.writeSize .q
def read (m : Mem) := m.readSize .q
def frame (s : Cpu) := s.regs.rsp - 128
def slot (s : Cpu) := frame s+8
def arg (s : Cpu) := frame s+48
def nested (s : Cpu) := (s.setReg .q .rsp (frame s)).setReg .q .rsi (arg s)
def edits (s : Cpu) (q : Request) (a : Word) := ∃ x ∈ q.rows, GSSendSub.X86_64.footprint (nested s) x a
def owned (s : Cpu) (q : Request) (a : Word) := Region (frame s) 128 a ∨ edits s q a
def spills (s : Cpu) := write (write s.mem (frame s+8) s.regs.rdi) (frame s+16) s.regs.rsi
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+128)
def submit (b : Word) (s : Cpu) (x : Entry) (m : Mem) :=
  GSSendSub.X86_64.result (b-4112) {nested s with mem := save b s m} x
def saveProbe (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+104)
def probe (b : Word) (s : Cpu) (x : Entry) (m : Mem) :=
  write (saveProbe b s m) (arg s) (decision x)
def checked (b : Word) (s : Cpu) (a : Word) (x : Entry) (xs : List Entry) (m : Mem) :=
  probe b s x (prepare write (frame s) a x xs m)
def after (b : Word) (s : Cpu) (a : Word) (x : Entry) (xs : List Entry) (m : Mem) :=
  let n := checked b s a x xs m
  if decision x = 0 then n else submit b s x n
def finish (b : Word) (s : Cpu) := reference write (probe b s) (submit b s) (frame s)
def result (b : Word) (s : Cpu) (q : Request) := finish b s q.start q.rows (spills s)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 37, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def RowsAt (r : Rights) (b : Word) (s : Cpu) (q : Request) : Word → List Entry → Mem → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    (∀ t : Cpu, t.rip = b-8800 → t.ms = none → t.regs.rsp = frame s →
      t.regs.rdi = s.regs.rdi+a → t.regs.rsi = arg s →
      t.mem = saveProbe b s (prepare write (frame s) a x xs m) →
      GsReady.X86_64.Entry (b-8800) t ∧
      GsReady.X86_64.peerState t = x.push.tag.extractLsb' 32 32 ∧
      GsReady.X86_64.peerFlags t = x.push.flags ∧ GsReady.X86_64.peerStream t = x.push.outbound) ∧
    (decision x ≠ 0 → ∀ t : Cpu, t.rip = b-4112 → t.ms = none → t.regs.rsp = frame s →
      t.regs.rdi = s.regs.rdi → t.regs.rsi = arg s →
      t.mem = save b s (checked b s a x xs m) →
      GSSendSub.X86_64.Boundary r (b-4112) t x) ∧
    RowsAt r b s q (a+184) xs (after b s a x xs m)

structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : 8800 ≤ b.toNat ∧ b.toNat + 152 ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalProbe : canonical (b-8800) = true
  canonicalBody : canonical (b-4112) = true
  valid : Valid q
  stateSpan : s.regs.rdi.toNat + q.size ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  requestSpan : s.regs.rsi.toNat + 48 ≤ 2^64
  requestAlign : s.regs.rsi.toNat % 8 = 0
  requestRead : ∀ i, i+8 ≤ 48 → rights.read (s.regs.rsi+word i) 8
  header : Header (read s.mem) s.regs.rsi q
  rows : RowsAt rights b s q q.start q.rows (spills s)
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 192 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ i, i+8 ≤ 128 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧
    ¬Region (ret s) 1 a ∧ ¬Region s.regs.rsi 48 a
  reserved : ∀ a, Region (frame s) 48 a → ¬edits s q a
  outside : ¬Region b image.length (ret s)

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rsi+8,8)
    | 4 => some (s.regs.rsi,8)
    | 8 => some (s.regs.rsp,8)
    | 14 => some (s.regs.rsi+16,8)
    | 16 => some (s.regs.rsi+24,8)
    | 18 => some (s.regs.rsi+32,8)
    | 20 => some (s.regs.rsi+40,8)
    | 24 => some (s.regs.rsp+40,8)
    | 27 => some (s.regs.rsp,8)
    | 30 => some (s.regs.rsp+16,8)
    | 31 => some (s.regs.rsp+24,8)
    | 32 => some (s.regs.rsp+8,8)
    | 36 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 7 => some (s.regs.rsp+80,8)
    | 12 => some (s.regs.rsp+16,8)
    | 13 => some (s.regs.rsp+24,8)
    | 15 => some (s.regs.rsp+88,8)
    | 17 => some (s.regs.rsp+96,8)
    | 19 => some (s.regs.rsp+104,8)
    | 21 => some (s.regs.rsp+112,8)
    | 23 => some (s.regs.rsp-8,8)
    | 29 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 37)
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
   ⟨b+13,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+17,3,some (s.regs.rsi,8),none⟩]
def invoke (b : Word) (s : Cpu) : List Observation :=
  [⟨b+20,3,none,none⟩,
   ⟨b+23,2,none,none⟩,
   ⟨b+25,5,none,some (frame s+88,8)⟩,
   ⟨b+30,4,some (frame s+8,8),none⟩,
   ⟨b+34,3,none,none⟩,
   ⟨b+37,7,none,none⟩,
   ⟨b+44,4,none,none⟩,
   ⟨b+48,5,none,some (frame s+24,8)⟩,
   ⟨b+53,5,none,some (frame s+32,8)⟩,
   ⟨b+58,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+62,5,none,some (frame s+96,8)⟩,
   ⟨b+67,4,some (s.regs.rsi+24,8),none⟩,
   ⟨b+71,5,none,some (frame s+104,8)⟩,
   ⟨b+76,4,some (s.regs.rsi+32,8),none⟩,
   ⟨b+80,5,none,some (frame s+112,8)⟩,
   ⟨b+85,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+89,5,none,some (frame s+120,8)⟩,
   ⟨b+94,5,none,none⟩,
   ⟨b+99,5,none,some (frame s,8)⟩]
def testTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+104,5,some (frame s+48,8),none⟩,
   ⟨b+109,3,none,none⟩,
   ⟨b+112,2,none,none⟩]
def dispatch (b : Word) (s : Cpu) : List Observation :=
  [⟨b+114,4,some (frame s+8,8),none⟩,
   ⟨b+118,5,none,none⟩,
   ⟨b+123,5,none,some (frame s,8)⟩]
def resumeTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+128,5,some (frame s+24,8),none⟩,
   ⟨b+133,5,some (frame s+32,8),none⟩,
   ⟨b+138,5,some (frame s+16,8),none⟩,
   ⟨b+143,2,none,none⟩]
def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+20,3,none,none⟩,
   ⟨b+23,2,none,none⟩,
   ⟨b+145,2,none,none⟩,
   ⟨b+147,4,none,none⟩,
   ⟨b+151,1,some (s.regs.rsp,8),none⟩]

def probeTrace (b : Word) (s : Cpu) (a : Word) (x : Entry) :=
  (GsReady.X86_64.pathOf (accessClass x)).map
    (GsReady.X86_64.eventAt (b-8800) (s.regs.rdi+a) (arg s) (frame s))

def observeProbe (b : Word) (s : Cpu) (a : Word) (x : Entry) : List Observation :=
  (GsReady.X86_64.pathOf (accessClass x)).map fun i =>
    let e := GsReady.X86_64.eventAt (b-8800) (s.regs.rdi+a) (arg s) (frame s) i
    ⟨e.1,GsReady.X86_64.instructions[i]!.len,
      (e.2.find? fun k => !k.1).map Prod.snd,(e.2.find? fun k => k.1).map Prod.snd⟩

def schedule (b : Word) (s : Cpu) : Word → List Entry → List Observation
  | _, [] => epilogue b s
  | a, x::xs => invoke b s ++ observeProbe b s a x ++ testTrace b s ++
    (if decision x = 0 then [] else dispatch b s ++ GSSendSub.X86_64.events (b-4112) (nested s) x) ++
    resumeTrace b s ++ schedule b s (a+184) xs
def events (b : Word) (s : Cpu) (q : Request) :=
  initial b s ++ schedule b s q.start q.rows

def Deliver (r : Rights) (b : Word) (s : Cpu) (x : Entry) (v y : Cpu) : Prop :=
  if decision x = 0 then v = y else
    ∃ w, Segment r b v (dispatch b s) w ∧ GSSendSub.X86_64.Run r (b-4112) w y x ∧
      GSSendSub.X86_64.events (b-4112) w x = GSSendSub.X86_64.events (b-4112) (nested s) x

def Loop (r : Rights) (b : Word) (s : Cpu) : Word → List Entry → Cpu → Cpu → Prop
  | _, [], t, u => Segment r b t (epilogue b s) u
  | a, x::xs, t, u => ∃ v w h y z, Segment r b t (invoke b s) v ∧
      GsReady.X86_64.Run (b-8800) v w ∧ GsReady.X86_64.callTrace (b-8800) v = probeTrace b s a x ∧
      Segment r b w (testTrace b s) h ∧ Deliver r b s x h y ∧
      Segment r b y (resumeTrace b s) z ∧ Loop r b s (a+184) xs z u
def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ v, Segment r b s (initial b s) v ∧ Loop r b s q.start q.rows v t

end Libp2p.GSAnnounce.X86_64
