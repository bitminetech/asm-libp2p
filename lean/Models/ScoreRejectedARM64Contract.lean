import Models.ScoreRejectedARM64
import Requirements.ScoreRejected
import Requirements.ScoreInvalidARM64Equal

namespace Libp2p.ScoreRejected.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := ScoreInvalid.ARM64.ptr
def frame (s : State) := s.sp - 64
abbrev input := ScoreInvalid.ARM64.arg
def arg (s : State) := frame s + 40
def localBytes (s : State) := Contains (frame s) 64
def changes (s : State) (c : Config) (a : Word) :=
  Contains (frame s+24) 40 a ∨ Contains (ptr s) c.size a
def edits (s : State) (q : Request) := changes s q.cfg
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ edits s q a

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  m.write64 (frame s+16) (ptr s)


def started (s : State) (c : Config) := initRequest Memory.write64 (arg s) c (spills s)
def after (s : State) (c : Config) := applyOne .arm64 c Memory.write64 (ptr s) (arg s) id
def finish (s : State) (c : Config) := reference .arm64 c Memory.write64 (ptr s) (arg s) id
def result (s : State) (q : Request) := finish s q.cfg (first (input s)) q.rows (started s q.cfg)
def raised (f : BitVec 32) (r : ScoreInvalid.Request) :=
  if ScoreInvalid.active r then f ||| BehaviourPenalty.ARM64.stickyBits (ScoreInvalid.increment .arm64 r).2 else f
def contextState (s : State) := { ambient s with fpsr := 0, vregs := VRegFile.empty }
def vectors (s t : State) := ∀ i, i ≠ 0 → i ≠ 1 → t.readVReg128 i = s.readVReg128 i

def RowsAt (b : Word) (s : State) (c : Config) :
    Word → List Delivery → Memory → BitVec 32 → Prop
  | _, [], _, _ => True
  | cursor, x::xs, m, f =>
    (m.read16 cursor).zeroExtend 64 = word x.peer ∧ m.canRead cursor 2 = true ∧
    (∀ t : State, t.pc = b+2784 → t.status = .Running → t.sp = frame s →
      t.readReg64 .lr = b+76 → ptr t = ptr s → input t = arg s →
      t.mem = prepare Memory.write64 (arg s) cursor x xs m → t.fpsr = f →
      contextState t = contextState {s with sp := frame s} →
      ScoreInvalid.ARM64.CallBoundary (b+2784) t (charge c x)) ∧
    RowsAt b s c (cursor+2) xs (after s c cursor x xs m) (raised f (charge c x))

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : b.toNat + 2784 + 116 ≤ 2^64
  valid : Valid q
  stateSpan : (ptr s).toNat + q.cfg.size ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0
  requestSpan : (input s).toNat + 48 ≤ 2^64
  requestAlign : (input s).toNat % 8 = 0
  requestRead : s.mem.canRead (input s) 8 = true ∧ s.mem.canRead (input s+8) 8 = true
  header : Header s.mem.read64 (input s) q
  counters : ∀ x ∈ q.rows, ∀ a, BehaviourPenalty.ARM64.InBytes a
    (ScoreInvalid.cell (ptr s) (charge q.cfg x)) 8 → Contains (ptr s) q.cfg.size a
  slots : Peers (fun a => (s.mem.read16 a).zeroExtend 64) (first (input s)) q.rows
  rows : RowsAt b s q.cfg (first (input s)) q.rows (started s q.cfg) s.fpsr
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 64 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 64 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 100 a ∧ ¬Contains (b+2784) 116 a ∧
    ¬Contains (s.readReg64 .lr) 4 a ∧ ¬Contains (input s) 48 a
  reserved : ∀ a, Contains (frame s) 24 a → ¬edits s q a
  disjoint : ∀ a, localBytes s a → ¬Contains (ptr s) q.cfg.size a
  outside : ¬Contains b 100 (s.readReg64 .lr)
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
  | step {s t : State} {es : List Observation} (i : Fin 25)
      (pc : s.pc = b + BitVec.ofNat 64 (4 * i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ contextState t = contextState s ∧ vectors s t ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)


def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a)

def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]), (b+4,[]),(b+8,[.write (frame s+16) 8])]


def initTrace (b : Word) (s : State) : List Observation :=
  [(b+12,[.read (input s) 8]),(b+16,[.read (input s+8) 8]),(b+20,[]),
   (b+24,[.write (frame s+48) 8]),(b+28,[]),(b+32,[.write (frame s+56) 8])]
def invoke (b : Word) (s : State) (cursor : Word) : List Observation :=
  [(b+36,[]),(b+40,[.read cursor 2]),(b+44,[]),(b+48,[]),
   (b+52,[.write (frame s+24) 8]),(b+56,[.write (frame s+32) 8]),
   (b+60,[.write (frame s+40) 8]),(b+64,[.read (frame s+16) 8]),(b+68,[]),(b+72,[])]
def resumeTrace (b : Word) (s : State) : List Observation :=
  [(b+76,[.read (frame s+24) 8]),(b+80,[.read (frame s+32) 8]),(b+84,[])]
def epilogue (b : Word) (s : State) : List Observation :=
  [(b+36,[]),(b+88,[]),(b+92,[.read (frame s) 8,.read (frame s+8) 8]),(b+96,[])]

def inner (s : State) := (s.writeReg64 .x1 (arg s))
def cost (b : Word) (s : State) (r : ScoreInvalid.Request) :=
  let es := ScoreInvalid.ARM64.events (b+2784) (inner s) r
  es.1.length + es.2.length

def schedule (b : Word) (s : State) (c : Config) : Word → List Delivery →
    List Observation × List (List BehaviourPenalty.ARM64.Access)
  | _, [] => (epilogue b s, [])
  | cursor, x::xs =>
    let es := ScoreInvalid.ARM64.events (b+2784) (inner s) (charge c x)
    let rest := schedule b s c (cursor+2) xs
    (invoke b s cursor ++ es.1 ++ resumeTrace b s ++ rest.1,es.2 :: rest.2)
def events (b : Word) (s : State) (q : Request) :=
  let rest := schedule b s q.cfg (first (input s)) q.rows
  (initial b s ++ initTrace b s ++ rest.1, rest.2)

def Loop (b : Word) (s : State) (c : Config) : Word → List Delivery → State → State → Prop
  | _, [], t, u => Segment b t (epilogue b s) u
  | cursor, x::xs, t, u => ∃ a y z, Segment b t (invoke b s cursor) a ∧
      ScoreInvalid.ARM64.Execution (b+2784) a y (charge c x) ∧
      ScoreInvalid.ARM64.events (b+2784) a (charge c x) =
        ScoreInvalid.ARM64.events (b+2784) (inner s) (charge c x) ∧
      Segment b y (resumeTrace b s) z ∧ Loop b s c (cursor+2) xs z u

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ v w, Segment b s (initial b s) v ∧ Segment b v (initTrace b s) w ∧
    Loop b s q.cfg (first (input s)) q.rows w t

end Libp2p.ScoreRejected.ARM64
