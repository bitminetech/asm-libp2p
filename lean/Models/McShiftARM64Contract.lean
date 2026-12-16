import Models.McShiftARM64
import Requirements.McShift
import Requirements.McDropTailARM64Equal

namespace Libp2p.McShift.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := McDropTail.ARM64.ptr
def frame (s : State) := s.sp - 64
def arg (s : State) := frame s + 24
def count (s : State) := ptr s + 1552
def localBytes (s : State) := Contains (frame s) 64
def changes (s : State) (c : Config) (a : Word) :=
  Contains (arg s) 40 a ∨ Contains (frame s-32) 32 a ∨ Contains (ptr s) c.extent a
def edits (s : State) (q : Request) := changes s q.cfg
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ edits s q a

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  m.write64 (frame s+16) (ptr s)

def save (b : Word) (s : State) (m : Memory) :=
  (m.write64 (frame s-32) (frame s)).write64 (frame s-32+8) (b+124)
def free (s : State) (m : Memory) :=
  (m.write64 (frame s-32+16) (ptr s)).write64 (frame s-32+24) (arg s)
def after (b : Word) (s : State) (c : Config) :=
  evict c Memory.write64 Memory.write32 (ptr s) (arg s) (save b s) (free s) id
def finish (b : Word) (s : State) (c : Config) :=
  reference c Memory.write64 Memory.write32 (ptr s) (arg s) (save b s) (free s) id
def result (b : Word) (s : State) (q : Request) := finish b s q.cfg q.rows (spills s)

def inner (s : State) := {s.writeReg64 .x1 (arg s) with sp := frame s}

/-- The reference prefixes determine all data, physical layout and nested entry
    conditions. No callee result or execution is part of the input. -/
def RowsAt (b : Word) (s : State) (c : Config) : List Row → Memory → Prop
  | [], m => m.read64 (count s) = 0
  | r :: rs, m =>
    m.read64 (count s) = word (rs.length+1) ∧ Fields m.read64 (ptr s) c ∧
    m.read64 (ptr s+offset c r+64) = r.stamp ∧
    s.mem.canRead (ptr s+offset c r+64) 8 = true ∧
    (expired c r = true →
      m.read64 (ptr s+offset c r+48) = r.heap.offset ∧
      s.mem.canRead (ptr s+offset c r+48) 8 = true ∧
      (∀ t : State, t.pc = b-45280 → t.status = .Running → t.sp = frame s →
        t.readReg64 .lr = b+124 → ptr t = ptr s → McDropTail.ARM64.arg t = arg s →
        t.mem = prepare Memory.write64 (arg s) c r m →
        McDropTail.ARM64.CallBoundary (b-45280) t (dropRequest c r rs) ∧
        ∀ a, McDropTail.ARM64.owned t (dropRequest c r rs) a → changes s c a) ∧
      RowsAt b s c rs (after b s c r rs m))

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : b.toNat + 140 ≤ 2^64
  lower : 45280 + 49296 ≤ b.toNat
  valid : Valid q
  stateSpan : (ptr s).toNat + q.cfg.extent ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0
  fields : Fields s.mem.read64 (ptr s) q.cfg
  used : s.mem.read64 (count s) = word q.rows.length
  rows : RowsAt b s q.cfg q.rows (spills s)
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 96 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 64 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  usedRead : s.mem.canRead (count s) 8 = true
  header : ∀ i, i+8 ≤ 1576 → s.mem.canRead (ptr s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 140 a ∧ ¬Contains (b-45280) 92 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  reserved : ∀ a, Contains (frame s) 24 a → ¬edits s q a
  disjoint : ∀ a, Contains (frame s-32) 96 a → ¬Contains (ptr s) q.cfg.extent a
  outside : ¬Contains b 140 (s.readReg64 .lr)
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
  | step {s t : State} {es : List Observation} (i : Fin 35)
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
  [(b,[.write (frame s) 8,.write (frame s+8) 8]), (b+4,[]),(b+8,[.write (frame s+16) 8])]

def inspectCount (b : Word) (s : State) : List Observation :=
  [(b+12,[.read (frame s+16) 8]),(b+16,[.read (count s) 8]),(b+20,[])]

def loadIndex (b : Word) (s : State) : List Observation :=
  [(b+24,[.read (ptr s+1544) 8]),(b+28,[.read (ptr s+1400) 8])]
def wrapIndex (b : Word) : List Observation := [(b+32,[]),(b+36,[]),(b+40,[]),(b+44,[])]
def readIndex (b : Word) (s : State) := loadIndex b s ++ wrapIndex b

def loadBase (b : Word) (s : State) : List Observation :=
  [(b+48,[.read (ptr s+1416) 8]),(b+52,[.read (ptr s+1392) 8])]
def mulBase (b : Word) : List Observation := [(b+56,[]),(b+60,[])]
def readBase (b : Word) (s : State) := loadBase b s ++ mulBase b

def takeRow (b : Word) (s : State) := readIndex b s ++ readBase b s

def compareWindow (b : Word) (s : State) (c : Config) (r : Row) : List Observation :=
  [(b+64,[.read (ptr s+offset c r+64) 8]),(b+68,[.read (ptr s+808) 8]),
   (b+72,[]),(b+76,[.read (ptr s+1568) 8]),(b+80,[]),(b+84,[])]

def inspectTime (b : Word) (s : State) (c : Config) (r : Row) :=
  takeRow b s ++ compareWindow b s c r

def invoke (b : Word) (s : State) (c : Config) (r : Row) : List Observation :=
  [(b+88,[.read (ptr s+offset c r+48) 8]),(b+92,[]),(b+96,[.write (frame s+24) 8]),
   (b+100,[.write (frame s+32) 8]),(b+104,[.write (frame s+40) 8]),
   (b+108,[.write (frame s+48) 8]),(b+112,[.write (frame s+56) 8]),(b+116,[]),(b+120,[])]

def epilogue (b : Word) (s : State) : List Observation :=
  [(b+128,[]),(b+132,[.read (frame s) 8,.read (frame s+8) 8]),(b+136,[])]

def schedule (b : Word) (s : State) (c : Config) : List Row → List Observation
  | [] => inspectCount b s ++ epilogue b s
  | r :: rs => inspectCount b s ++ inspectTime b s c r ++
    if expired c r then invoke b s c r ++ McDropTail.ARM64.events (b-45280) (inner s) (dropRequest c r rs)
      ++ [(b+124,[])] ++ schedule b s c rs
    else epilogue b s

def events (b : Word) (s : State) (q : Request) := initial b s ++ schedule b s q.cfg q.rows

def Loop (b : Word) (s : State) (c : Config) : List Row → State → State → Prop
  | [], t, u => ∃ w, Segment b t (inspectCount b s) w ∧ Segment b w (epilogue b s) u
  | r :: rs, t, u => ∃ v w, Segment b t (inspectCount b s) v ∧ Segment b v (inspectTime b s c r) w ∧
    if expired c r then ∃ x y z, Segment b w (invoke b s c r) x ∧
      McDropTail.ARM64.Run (b-45280) x y (dropRequest c r rs) ∧
      McDropTail.ARM64.events (b-45280) x (dropRequest c r rs) =
        McDropTail.ARM64.events (b-45280) (inner s) (dropRequest c r rs) ∧
      Segment b y [(b+124,[])] z ∧ Loop b s c rs z u
    else Segment b w (epilogue b s) u

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ v, Segment b s (initial b s) v ∧ Loop b s q.cfg q.rows v t

end Libp2p.McShift.ARM64
