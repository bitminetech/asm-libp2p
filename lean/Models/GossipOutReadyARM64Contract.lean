import Models.GossipOutReadyARM64
import Requirements.GossipOutReady
import Requirements.GSSendSubARM64Equal
import Requirements.GSSendExtARM64Equal

namespace Libp2p.GossipOutReady.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev input := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 128
def arg (s : State) := frame s + 48
def localBytes (s : State) := Contains (frame s) 128
def nested (s : State) := ({s with sp := frame s} : State).writeReg64 .x1 (arg s)
def edits (s : State) (q : Request) (a : Word) :=
  Contains (ptr s+q.peer+72) 8 a ∨
  (advertise q ≠ 0 ∧ GSSendExt.ARM64.footprint (nested s) q.ext a) ∨
  ∃ x ∈ q.rows, GSSendSub.ARM64.footprint (nested s) x.sub a
def owned (s : State) (q : Request) (x : Word) := localBytes s x ∨ edits s q x

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  (m.write64 (frame s+16) (ptr s)).write64 (frame s+40) (input s)

def submit (b : Word) (s : State) (x : Entry) (m : Memory) :=
  let t := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+172)).setMem m
  GSSendSub.ARM64.result (b-3632) t x.sub
def extend (b : Word) (s : State) (q : Request) (m : Memory) :=
  let t := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+60)).setMem m
  GSSendExt.ARM64.result (b+40256) t q.ext
def marked (s : State) (q : Request) := mark Memory.write64 (ptr s) (frame s) q (spills s)
def started (b : Word) (s : State) (q : Request) :=
  let n := marked s q
  if advertise q = 0 then n else extend b s q n
def checked (s : State) (a : Word) (x : Entry) (xs : List Entry) (m : Memory) :=
  prepare Memory.write64 (frame s) a x xs m
def after (b : Word) (s : State) (a : Word) (x : Entry) (xs : List Entry) (m : Memory) :=
  let n := checked s a x xs m
  if decision x = 0 then n else submit b s x n
def finish (b : Word) (s : State) := scan Memory.write64 (submit b s) (frame s)
def result (b : Word) (s : State) (q : Request) :=
  reference Memory.write64 (extend b s q) (submit b s) (ptr s) (frame s) q (spills s)

def RowsAt (b : Word) (s : State) (q : Request) : Word → List Entry → Memory → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    m.canRead (ptr s+a) 8 = true ∧ m.canRead (ptr s+a+8) 8 = true ∧
    m.read64 (ptr s+a) = GSSendSub.flag x.used ∧ m.read64 (ptr s+a+8) = x.sub.flags ∧
    (decision x ≠ 0 → ∀ t : State, t.pc = b-3632 → t.status = .Running → t.sp = frame s →
      t.readReg64 .lr = b+172 → t.readReg64 .x29 = frame s →
      ptr t = ptr s → input t = arg s →
      t.mem = checked s a x xs m →
      ambient t = ambient {s with sp := frame s} →
      GSSendSub.ARM64.CallBoundary (b-3632) t x.sub) ∧
    RowsAt b s q (a+456) xs (after b s a x xs m)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : 3632 ≤ b.toNat ∧ b.toNat + 40376 ≤ 2^64
  valid : Valid q
  stateSpan : (ptr s).toNat + q.size ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0
  requestSpan : (input s).toNat + 40 ≤ 2^64
  requestAlign : (input s).toNat % 8 = 0
  requestRead : ∀ i, i+8 ≤ 40 → s.mem.canRead (input s+word i) 8 = true
  header : Header s.mem.read64 (input s) q
  flags : s.mem.read64 (ptr s+q.peer+72) = q.flags
  readable : s.mem.canRead (ptr s+q.peer+72) 8 = true
  writable : s.mem.canWrite (ptr s+q.peer+72) 8 = true
  extension : advertise q ≠ 0 → ∀ t : State, t.pc = b+40256 → t.status = .Running → t.sp = frame s →
    t.readReg64 .lr = b+60 → t.readReg64 .x29 = frame s →
    ptr t = ptr s → input t = arg s → t.mem = marked s q →
    ambient t = ambient {s with sp := frame s} → GSSendExt.ARM64.CallBoundary (b+40256) t q.ext
  rows : RowsAt b s q q.start q.rows (started b s q)
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 192 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 128 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 200 a ∧
    ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (input s) 40 a
  stackApart : ∀ a, Contains (frame s) 128 a → ¬Contains (ptr s) q.size a
  reserved : ∀ a, Contains (frame s) 48 a → ¬edits s q a
  outside : ¬Contains b 200 (s.readReg64 .lr)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => PeerRelease.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ PeerRelease.ARM64.permitted s i
  | _ => PeerRelease.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 50)
      (pc : s.pc = b + BitVec.ofNat 64 (4 * i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)


def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a)


def initial (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[.write (frame s+40) 8]),
   (b+16,[.read (input s+16) 8]),
   (b+20,[.write (frame s+88) 8]),
   (b+24,[]),
   (b+28,[.read (ptr s+q.peer+72) 8]),
   (b+32,[.read (input s+24) 8]),
   (b+36,[]),
   (b+40,[.write (ptr s+q.peer+72) 8]),
   (b+44,[.read (input s+32) 8]),
   (b+48,[])]
def extensionTrace (b : Word) (_s : State) : List Observation :=
  [(b+52,[]),
   (b+56,[])]
def enter (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (frame s+40) 8]),
   (b+64,[.read (input s+8) 8]),
   (b+68,[.read (input s) 8])]
def invoke (b : Word) (s : State) (a : Word) : List Observation :=
  [(b+72,[]),
   (b+76,[.write (frame s+96) 8]),
   (b+80,[.read (frame s+16) 8]),
   (b+84,[]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[.write (frame s+24) 8]),
   (b+100,[.write (frame s+32) 8]),
   (b+104,[.read (input s+16) 8]),
   (b+108,[.write (frame s+88) 8]),
   (b+112,[]),
   (b+116,[.write (frame s+104) 8]),
   (b+120,[.read (ptr s+a) 8]),
   (b+124,[.read (ptr s+a+8) 8]),
   (b+128,[]),
   (b+132,[]),
   (b+136,[.write (frame s+112) 8]),
   (b+140,[]),
   (b+144,[]),
   (b+148,[.write (frame s+120) 8]),
   (b+152,[]),
   (b+156,[])]
def dispatch (b : Word) (s : State) : List Observation :=
  [(b+160,[.read (frame s+16) 8]),
   (b+164,[]),
   (b+168,[])]
def resumeTrace (b : Word) (s : State) : List Observation :=
  [(b+172,[.read (frame s+24) 8]),
   (b+176,[.read (frame s+32) 8]),
   (b+180,[.read (frame s+40) 8]),
   (b+184,[])]
def epilogue (b : Word) (s : State) : List Observation :=
  [(b+72,[]),
   (b+188,[]),
   (b+192,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+196,[])]

def schedule (b : Word) (s : State) : Word → List Entry → List Observation
  | _, [] => epilogue b s
  | a, x::xs => invoke b s a ++
    (if decision x = 0 then [] else dispatch b s ++ GSSendSub.ARM64.events (b-3632) (nested s) x.sub) ++
    resumeTrace b s ++ schedule b s (a+456) xs
def events (b : Word) (s : State) (q : Request) :=
  initial b s q ++
    (if advertise q = 0 then [] else extensionTrace b s ++ GSSendExt.ARM64.events (b+40256) (nested s) q.ext) ++
    enter b s ++ schedule b s q.start q.rows

def Begin (b : Word) (s : State) (q : Request) (v y : State) : Prop :=
  if advertise q = 0 then v = y else
    ∃ w, Segment b v (extensionTrace b s) w ∧ GSSendExt.ARM64.Run (b+40256) w y q.ext ∧
      GSSendExt.ARM64.events (b+40256) w q.ext = GSSendExt.ARM64.events (b+40256) (nested s) q.ext

def Deliver (b : Word) (s : State) (x : Entry) (v y : State) : Prop :=
  if decision x = 0 then v = y else
    ∃ w, Segment b v (dispatch b s) w ∧ GSSendSub.ARM64.Run (b-3632) w y x.sub ∧
      GSSendSub.ARM64.events (b-3632) w x.sub = GSSendSub.ARM64.events (b-3632) (nested s) x.sub

def Loop (b : Word) (s : State) : Word → List Entry → State → State → Prop
  | _, [], t, u => Segment b t (epilogue b s) u
  | a, x::xs, t, u => ∃ h y z, Segment b t (invoke b s a) h ∧
      Deliver b s x h y ∧
      Segment b y (resumeTrace b s) z ∧ Loop b s (a+456) xs z u
def Run (b : Word) (s t : State) (q : Request) :=
  ∃ t₁ t₂ v, Segment b s (initial b s q) t₁ ∧ Begin b s q t₁ t₂ ∧
    Segment b t₂ (enter b s) v ∧ Loop b s q.start q.rows v t

end Libp2p.GossipOutReady.ARM64
