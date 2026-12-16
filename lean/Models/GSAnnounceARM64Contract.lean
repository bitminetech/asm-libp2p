import Models.GSAnnounceARM64
import Requirements.GSAnnounce
import Requirements.GSSendSubARM64Equal
import Requirements.GsReadyARM64Equal

namespace Libp2p.GSAnnounce.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev input := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 128
def arg (s : State) := frame s + 48
def localBytes (s : State) := Contains (frame s) 128
def nested (s : State) := ({s with sp := frame s} : State).writeReg64 .x1 (arg s)
def edits (s : State) (q : Request) (x : Word) :=
  ∃ e ∈ q.rows, GSSendSub.ARM64.footprint (nested s) e x
def owned (s : State) (q : Request) (x : Word) := localBytes s x ∨ edits s q x

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  (m.write64 (frame s+16) (ptr s)).write64 (frame s+40) (input s)

def submit (b : Word) (s : State) (x : Entry) (m : Memory) :=
  let t := (((nested s).writeReg64 .x29 (frame s)).writeReg64 .lr (b+116)).setMem m
  GSSendSub.ARM64.result (b-4016) t x
def probe (s : State) (x : Entry) (m : Memory) := m.write64 (arg s) (decision x)
def checked (s : State) (a : Word) (x : Entry) (xs : List Entry) (m : Memory) :=
  probe s x (prepare Memory.write64 (frame s) a x xs m)
def after (b : Word) (s : State) (a : Word) (x : Entry) (xs : List Entry) (m : Memory) :=
  let n := checked s a x xs m
  if decision x = 0 then n else submit b s x n
def finish (b : Word) (s : State) := reference Memory.write64 (probe s) (submit b s) (frame s)
def result (b : Word) (s : State) (q : Request) := finish b s q.start q.rows (spills s)

def RowsAt (b : Word) (s : State) (q : Request) : Word → List Entry → Memory → Prop
  | _, [], _ => True
  | a, x::xs, m =>
    (∀ t : State, t.pc = b-8848 → t.status = .Running → t.sp = frame s →
      t.readReg64 .lr = b+96 → t.readReg64 .x29 = frame s →
      ptr t = ptr s + a → input t = arg s →
      t.mem = prepare Memory.write64 (frame s) a x xs m →
      ambient t = ambient {s with sp := frame s} →
      GsReady.ARM64.Entry (b-8848) t ∧
      GsReady.ARM64.peerState t = x.push.tag.extractLsb' 32 32 ∧
      GsReady.ARM64.peerFlags t = x.push.flags ∧ GsReady.ARM64.peerStream t = x.push.outbound) ∧
    (decision x ≠ 0 → ∀ t : State, t.pc = b-4016 → t.status = .Running → t.sp = frame s →
      t.readReg64 .lr = b+116 → t.readReg64 .x29 = frame s →
      ptr t = ptr s → input t = arg s →
      t.mem = checked s a x xs m →
      ambient t = ambient {s with sp := frame s} →
      GSSendSub.ARM64.CallBoundary (b-4016) t x) ∧
    RowsAt b s q (a+184) xs (after b s a x xs m)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : 8848 ≤ b.toNat ∧ b.toNat + 144 ≤ 2^64
  valid : Valid q
  stateSpan : (ptr s).toNat + q.size ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0
  requestSpan : (input s).toNat + 48 ≤ 2^64
  requestAlign : (input s).toNat % 8 = 0
  requestRead : ∀ i, i+8 ≤ 48 → s.mem.canRead (input s+word i) 8 = true
  header : Header s.mem.read64 (input s) q
  rows : RowsAt b s q q.start q.rows (spills s)
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 192 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 128 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 144 a ∧
    ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (input s) 48 a
  reserved : ∀ a, Contains (frame s) 48 a → ¬edits s q a
  outside : ¬Contains b 144 (s.readReg64 .lr)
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
  | step {s t : State} {es : List Observation} (i : Fin 36)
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


def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),(b+8,[.write (frame s+16) 8]),
   (b+12,[.write (frame s+40) 8]),(b+16,[.read (input s+8) 8]),(b+20,[.read (input s) 8])]

def invoke (b : Word) (s : State) : List Observation :=
  [(b+24,[]),
   (b+28,[.write (frame s+88) 8]),
   (b+32,[.read (frame s+16) 8]),
   (b+36,[]),
   (b+40,[]),
   (b+44,[]),
   (b+48,[.write (frame s+24) 8]),
   (b+52,[.write (frame s+32) 8]),
   (b+56,[.read (input s+16) 8]),
   (b+60,[.write (frame s+96) 8]),
   (b+64,[.read (input s+24) 8]),
   (b+68,[.write (frame s+104) 8]),
   (b+72,[.read (input s+32) 8]),
   (b+76,[.write (frame s+112) 8]),
   (b+80,[.read (input s+40) 8]),
   (b+84,[.write (frame s+120) 8]),
   (b+88,[]),
   (b+92,[])]
def testTrace (b : Word) (s : State) : List Observation :=
  [(b+96,[.read (frame s+48) 8]),
   (b+100,[])]
def dispatch (b : Word) (s : State) : List Observation :=
  [(b+104,[.read (frame s+16) 8]),
   (b+108,[]),
   (b+112,[])]
def resumeTrace (b : Word) (s : State) : List Observation :=
  [(b+116,[.read (frame s+24) 8]),
   (b+120,[.read (frame s+32) 8]),
   (b+124,[.read (frame s+40) 8]),
   (b+128,[])]
def epilogue (b : Word) (s : State) : List Observation :=
  [(b+24,[]),(b+132,[]),(b+136,[.read (frame s) 8,.read (frame s+8) 8]),(b+140,[])]

def probeTrace (b : Word) (s : State) (a : Word) (x : Entry) :=
  (GsReady.ARM64.pathOf (accessClass x)).map
    (GsReady.ARM64.eventAt (b-8848) (ptr s+a) (arg s))

def observeProbe (b : Word) (s : State) (a : Word) (x : Entry) : List Observation :=
  (probeTrace b s a x).map fun (pc,d) => (pc,match d with
    | none => []
    | some (v,n) => [if pc = b-8848+44 then .write v n else .read v n])

def schedule (b : Word) (s : State) : Word → List Entry → List Observation
  | _, [] => epilogue b s
  | a, x::xs => invoke b s ++ observeProbe b s a x ++ testTrace b s ++
    (if decision x = 0 then [] else dispatch b s ++ GSSendSub.ARM64.events (b-4016) (nested s) x) ++
    resumeTrace b s ++ schedule b s (a+184) xs
def events (b : Word) (s : State) (q : Request) :=
  initial b s ++ schedule b s q.start q.rows

def Deliver (b : Word) (s : State) (x : Entry) (v y : State) : Prop :=
  if decision x = 0 then v = y else
    ∃ w, Segment b v (dispatch b s) w ∧ GSSendSub.ARM64.Run (b-4016) w y x ∧
      GSSendSub.ARM64.events (b-4016) w x = GSSendSub.ARM64.events (b-4016) (nested s) x

def Loop (b : Word) (s : State) : Word → List Entry → State → State → Prop
  | _, [], t, u => Segment b t (epilogue b s) u
  | a, x::xs, t, u => ∃ v w h y z, Segment b t (invoke b s) v ∧
      GsReady.ARM64.Run (b-8848) v w ∧ GsReady.ARM64.callTrace (b-8848) v = probeTrace b s a x ∧
      Segment b w (testTrace b s) h ∧ Deliver b s x h y ∧
      Segment b y (resumeTrace b s) z ∧ Loop b s (a+184) xs z u
def Run (b : Word) (s t : State) (q : Request) :=
  ∃ v, Segment b s (initial b s) v ∧ Loop b s q.start q.rows v t

end Libp2p.GSAnnounce.ARM64
