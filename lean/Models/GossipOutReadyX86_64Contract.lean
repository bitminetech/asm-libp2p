import Requirements.GSSendExtX86_64Equal
import Requirements.GSSendSubX86_64Equal
import Models.GossipOutReadyX86_64
import Requirements.GossipOutReady

namespace Libp2p.GossipOutReady.X86_64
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
def edits (s : Cpu) (q : Request) (a : Word) :=
  Region (s.regs.rdi+q.peer+72) 8 a ∨
  (advertise q ≠ 0 ∧ GSSendExt.X86_64.footprint (nested s) q.ext a) ∨
  ∃ x ∈ q.rows, GSSendSub.X86_64.footprint (nested s) x.sub a
def owned (s : Cpu) (q : Request) (a : Word) := Region (frame s) 128 a ∨ edits s q a
def spills (s : Cpu) := write (write s.mem (frame s+8) s.regs.rdi) (frame s+16) s.regs.rsi
def save (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+188)
def submit (b : Word) (s : Cpu) (x : Entry) (m : Mem) :=
  GSSendSub.X86_64.result (b-3712) {nested s with mem := save b s m} x.sub
def saveExt (b : Word) (s : Cpu) (m : Mem) := write m (frame s) (b+59)
def extend (b : Word) (s : Cpu) (q : Request) (m : Mem) :=
  GSSendExt.X86_64.result (b+44000) {nested s with mem := saveExt b s m} q.ext
def marked (s : Cpu) (q : Request) := mark write (s.regs.rdi) (frame s) q (spills s)
def started (b : Word) (s : Cpu) (q : Request) :=
  let n := marked s q
  if advertise q = 0 then n else extend b s q n
def checked (s : Cpu) (a : Word) (x : Entry) (xs : List Entry) (m : Mem) :=
  prepare write (frame s) a x xs m
def after (b : Word) (s : Cpu) (a : Word) (x : Entry) (xs : List Entry) (m : Mem) :=
  let n := checked s a x xs m
  if decision x = 0 then n else submit b s x n
def finish (b : Word) (s : Cpu) := scan write (submit b s) (frame s)
def result (b : Word) (s : Cpu) (q : Request) :=
  reference write (extend b s q) (submit b s) (s.regs.rdi) (frame s) q (spills s)

def CodeRights (rights : Rights) (base : Val) : Prop :=
  ∀ i : Fin 53, ∀ j : Fin instructions[i.val]!.len,
    rights.execute (base + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j.val) 1


def RowsAt (r : Rights) (b : Word) (s : Cpu) (q : Request) : Word → List Entry → Mem → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    r.read (s.regs.rdi+a) 8 ∧ r.read (s.regs.rdi+a+8) 8 ∧
    read m (s.regs.rdi+a) = GSSendSub.flag x.used ∧ read m (s.regs.rdi+a+8) = x.sub.flags ∧
    (decision x ≠ 0 → ∀ t : Cpu, t.rip = b-3712 → t.ms = none → t.regs.rsp = frame s →
      t.regs.rdi = s.regs.rdi → t.regs.rsi = arg s →
      t.mem = save b s (checked s a x xs m) →
      GSSendSub.X86_64.Boundary r (b-3712) t x.sub) ∧
    RowsAt r b s q (a+456) xs (after b s a x xs m)

structure Boundary (rights : Rights) (b : Word) (s : Cpu) (q : Request) : Prop where
  entry : s.rip = b
  live : s.ms = none
  codeImage : ImageLoaded b s.mem
  code : CodeRights rights b
  extent : 3712 ≤ b.toNat ∧ b.toNat + 44128 ≤ 2^64
  branch : ∀ off ∈ offsets, canonical (b + word off) = true
  canonicalProbe : canonical (b+44000) = true
  canonicalBody : canonical (b-3712) = true
  valid : Valid q
  stateSpan : s.regs.rdi.toNat + q.size ≤ 2^64
  aligned : s.regs.rdi.toNat % 8 = 0
  requestSpan : s.regs.rsi.toNat + 40 ≤ 2^64
  requestAlign : s.regs.rsi.toNat % 8 = 0
  requestRead : ∀ i, i+8 ≤ 40 → rights.read (s.regs.rsi+word i) 8
  header : Header (read s.mem) s.regs.rsi q
  flags : read s.mem (s.regs.rdi+q.peer+72) = q.flags
  readable : rights.read (s.regs.rdi+q.peer+72) 8
  writable : rights.write (s.regs.rdi+q.peer+72) 8
  extension : advertise q ≠ 0 → ∀ t : Cpu, t.rip = b+44000 → t.ms = none → t.regs.rsp = frame s →
    t.regs.rdi = s.regs.rdi → t.regs.rsi = arg s → t.mem = saveExt b s (marked s q) →
    GSSendExt.X86_64.Boundary rights (b+44000) t q.ext
  rows : RowsAt rights b s q q.start q.rows (started b s q)
  alignedStack : s.regs.rsp.toNat % 16 = 8
  stackExtent : 192 ≤ s.regs.rsp.toNat
  retSlot : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : ∀ i, i+8 ≤ 128 → rights.read (frame s+word i) 8 ∧ rights.write (frame s+word i) 8
  readReturn : rights.read s.regs.rsp 8
  canonicalRet : canonical (ret s) = true
  separate : ∀ a, owned s q a → ¬Region b image.length a ∧ ¬Region s.regs.rsp 8 a ∧
    ¬Region (ret s) 1 a ∧ ¬Region s.regs.rsi 40 a
  stackApart : ∀ a, Region (frame s) 128 a → ¬Region (s.regs.rdi) q.size a
  reserved : ∀ a, Region (frame s) 48 a → ¬edits s q a
  outside : ¬Region b image.length (ret s)

def observationAt (s : Cpu) (i : Nat) : Observation :=
  let read := match i with
    | 3 => some (s.regs.rsi+16,8)
    | 6 => some (s.regs.rdx+72,8)
    | 7 => some (s.regs.rsi+24,8)
    | 10 => some (s.regs.rsi+32,8)
    | 15 => some (s.regs.rsp+8,8)
    | 16 => some (s.regs.rsi+8,8)
    | 17 => some (s.regs.rsi,8)
    | 21 => some (s.regs.rsp,8)
    | 27 => some (s.regs.rsi+16,8)
    | 31 => some (s.regs.rdi,8)
    | 32 => some (s.regs.rdi+8,8)
    | 43 => some (s.regs.rsp,8)
    | 46 => some (s.regs.rsp+16,8)
    | 47 => some (s.regs.rsp+24,8)
    | 48 => some (s.regs.rsp+8,8)
    | 52 => some (s.regs.rsp,8)
    | _ => none
  let write := match i with
    | 1 => some (s.regs.rsp,8)
    | 2 => some (s.regs.rsp+8,8)
    | 4 => some (s.regs.rsp+80,8)
    | 9 => some (s.regs.rdx+72,8)
    | 14 => some (s.regs.rsp-8,8)
    | 20 => some (s.regs.rsp+88,8)
    | 25 => some (s.regs.rsp+16,8)
    | 26 => some (s.regs.rsp+24,8)
    | 28 => some (s.regs.rsp+80,8)
    | 30 => some (s.regs.rsp+96,8)
    | 36 => some (s.regs.rsp+104,8)
    | 40 => some (s.regs.rsp+112,8)
    | 45 => some (s.regs.rsp-8,8)
    | _ => none
  ⟨s.rip,instructions[i]!.len,read,write⟩

def permits (r : Rights) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p,n) → r.read p n) ∧
  (∀ p n, o.write = some (p,n) → r.write p n)

inductive Segment (r : Rights) (b : Val) : Cpu → List Observation → Cpu → Prop
  | stop (s) : Segment r b s [] s
  | next {s t : Cpu} {es : List Observation} (i : Fin 53)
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
   ⟨b+8,5,none,some (frame s+16,8)⟩,
   ⟨b+13,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+17,5,none,some (frame s+88,8)⟩,
   ⟨b+22,3,none,none⟩,
   ⟨b+25,4,some (s.regs.rdi+q.peer+72,8),none⟩,
   ⟨b+29,4,some (s.regs.rsi+24,8),none⟩,
   ⟨b+33,3,none,none⟩,
   ⟨b+36,4,none,some (s.regs.rdi+q.peer+72,8)⟩,
   ⟨b+40,4,some (s.regs.rsi+32,8),none⟩,
   ⟨b+44,3,none,none⟩,
   ⟨b+47,2,none,none⟩]
def extensionTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+49,5,none,none⟩,
   ⟨b+54,5,none,some (frame s,8)⟩]
def enter (b : Word) (s : Cpu) : List Observation :=
  [⟨b+59,5,some (frame s+16,8),none⟩,
   ⟨b+64,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+68,3,some (s.regs.rsi,8),none⟩]
def invoke (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+71,3,none,none⟩,
   ⟨b+74,6,none,none⟩,
   ⟨b+80,5,none,some (frame s+96,8)⟩,
   ⟨b+85,4,some (frame s+8,8),none⟩,
   ⟨b+89,3,none,none⟩,
   ⟨b+92,7,none,none⟩,
   ⟨b+99,4,none,none⟩,
   ⟨b+103,5,none,some (frame s+24,8)⟩,
   ⟨b+108,5,none,some (frame s+32,8)⟩,
   ⟨b+113,4,some (s.regs.rsi+16,8),none⟩,
   ⟨b+117,5,none,some (frame s+88,8)⟩,
   ⟨b+122,5,none,none⟩,
   ⟨b+127,5,none,some (frame s+104,8)⟩,
   ⟨b+132,3,some (s.regs.rdi+a,8),none⟩,
   ⟨b+135,4,some (s.regs.rdi+a+8,8),none⟩,
   ⟨b+139,3,none,none⟩,
   ⟨b+142,4,none,none⟩,
   ⟨b+146,3,none,none⟩,
   ⟨b+149,5,none,some (frame s+112,8)⟩,
   ⟨b+154,3,none,none⟩,
   ⟨b+157,4,none,none⟩,
   ⟨b+161,3,none,none⟩,
   ⟨b+164,5,none,some (frame s+120,8)⟩,
   ⟨b+169,3,none,none⟩,
   ⟨b+172,2,none,none⟩]
def dispatch (b : Word) (s : Cpu) : List Observation :=
  [⟨b+174,4,some (frame s+8,8),none⟩,
   ⟨b+178,5,none,none⟩,
   ⟨b+183,5,none,some (frame s,8)⟩]
def resumeTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+188,5,some (frame s+24,8),none⟩,
   ⟨b+193,5,some (frame s+32,8),none⟩,
   ⟨b+198,5,some (frame s+16,8),none⟩,
   ⟨b+203,5,none,none⟩]
def epilogue (b : Word) (s : Cpu) : List Observation :=
  [⟨b+71,3,none,none⟩,
   ⟨b+74,6,none,none⟩,
   ⟨b+208,2,none,none⟩,
   ⟨b+210,4,none,none⟩,
   ⟨b+214,1,some (s.regs.rsp,8),none⟩]

def schedule (b : Word) (s : Cpu) : Word → List Entry → List Observation
  | _, [] => epilogue b s
  | a, x::xs => invoke b s a ++
    (if decision x = 0 then [] else dispatch b s ++ GSSendSub.X86_64.events (b-3712) (nested s) x.sub) ++
    resumeTrace b s ++ schedule b s (a+456) xs
def events (b : Word) (s : Cpu) (q : Request) :=
  initial b s q ++
    (if advertise q = 0 then [] else extensionTrace b s ++ GSSendExt.X86_64.events (b+44000) (nested s) q.ext) ++
    enter b s ++ schedule b s q.start q.rows

def Begin (r : Rights) (b : Word) (s : Cpu) (q : Request) (v y : Cpu) : Prop :=
  if advertise q = 0 then v = y else
    ∃ w, Segment r b v (extensionTrace b s) w ∧ GSSendExt.X86_64.Run r (b+44000) w y q.ext ∧
      GSSendExt.X86_64.events (b+44000) w q.ext = GSSendExt.X86_64.events (b+44000) (nested s) q.ext

def Deliver (r : Rights) (b : Word) (s : Cpu) (x : Entry) (v y : Cpu) : Prop :=
  if decision x = 0 then v = y else
    ∃ w, Segment r b v (dispatch b s) w ∧ GSSendSub.X86_64.Run r (b-3712) w y x.sub ∧
      GSSendSub.X86_64.events (b-3712) w x.sub = GSSendSub.X86_64.events (b-3712) (nested s) x.sub

def Loop (r : Rights) (b : Word) (s : Cpu) : Word → List Entry → Cpu → Cpu → Prop
  | _, [], t, u => Segment r b t (epilogue b s) u
  | a, x::xs, t, u => ∃ h y z, Segment r b t (invoke b s a) h ∧
      Deliver r b s x h y ∧
      Segment r b y (resumeTrace b s) z ∧ Loop r b s (a+456) xs z u
def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ t₁ t₂ v, Segment r b s (initial b s q) t₁ ∧ Begin r b s q t₁ t₂ ∧
    Segment r b t₂ (enter b s) v ∧ Loop r b s q.start q.rows v t

end Libp2p.GossipOutReady.X86_64
