import Models.SeenExpireARM64
import Requirements.SeenExpire
import Requirements.SeenDropTailARM64Equal

namespace Libp2p.SeenExpire.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := SeenDropTail.ARM64.ptr
abbrev arg := SeenDropTail.ARM64.arg
abbrev input := SeenDropTail.ARM64.input
abbrev count := SeenDropTail.ARM64.count
def frame (s : State) := s.sp - 48
def localBytes (s : State) := Contains (frame s) 48
def edits (s : State) (q : Request) (a : Word) :=
  Contains (arg s+8) 8 a ∨ Contains (count s) 8 a ∨ Contains (ptr s) (4*(2*q.cfg.capacity)) a
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ edits s q a

def spills (s : State) :=
  let m := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
  let n := (m.write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
  (n.write64 (frame s+32) (input s)).write64 (frame s+40) (count s)

def after (s : State) (c : Config) :=
  evict c Memory.write32 Memory.write64 id (ptr s) (arg s) (count s)
def finish (s : State) (c : Config) :=
  reference c Memory.write32 Memory.write64 id (ptr s) (arg s) (count s)
def result (s : State) (q : Request) := finish s q.cfg q.rows (spills s)

/-- Input layout at each reference prefix. Only data, mapping and ABI obligations
    are required at the nested entry. No execution or callee output is assumed. -/
def RowsAt (b : Word) (s : State) (c : Config) : List Row → Memory → Prop
  | [], m => m.read64 (count s) = 0
  | r :: rs, m =>
    m.read64 (count s) = word (rs.length+1) ∧ Fields m.read64 (arg s) c ∧
    m.read64 (timestamp (input s) r) = r.stamp ∧
    (expired c r = true →
      (∀ t : State, t.pc = b+45520 → t.status = .Running → t.sp = frame s →
        t.readReg64 .lr = b+112 → ptr t = ptr s → arg t = arg s →
        input t = input s → count t = count s → t.mem = prepare Memory.write64 (arg s) r m →
        SeenDropTail.ARM64.CallBoundary (b+45520) t (dropRequest c r rs)) ∧
      RowsAt b s c rs (after s c r rs m))

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  start : s.pc = b
  running : s.status = .Running
  code : HasImage b s.mem
  extent : b.toNat + 45520 + 284 ≤ 2^64
  valid : Valid q
  layout : Layout q.cfg (ptr s) (arg s) (input s) (count s)
  fields : Fields s.mem.read64 (arg s) q.cfg
  used : s.mem.read64 (count s) = word q.rows.length
  rows : RowsAt b s q.cfg q.rows (spills s)
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 48 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 48 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  usedRead : s.mem.canRead (count s) 8 = true
  header : ∀ i, i+8 ≤ 56 → s.mem.canRead (arg s+word i) 8 = true
  targetWrite : s.mem.canWrite (arg s+8) 8 = true
  times : ∀ i, i+8 ≤ 96*q.cfg.capacity → s.mem.canRead (input s+word i) 8 = true
  separate : ∀ a, owned s q a → ¬Contains b 128 a ∧ ¬Contains (b+45520) 284 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  reserved : ∀ a, localBytes s a → ¬edits s q a ∧ ¬Contains (arg s) 56 a ∧
    ¬Contains (input s) (96*q.cfg.capacity) a
  outside : ¬Contains b 128 (s.readReg64 .lr)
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
  | step {s t : State} {es : List Observation} (i : Fin 32)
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
  [(b,[.write (frame s) 8,.write (frame s+8) 8]), (b+4,[]),
   (b+8,[.write (frame s+16) 8]),(b+12,[.write (frame s+24) 8]),
   (b+16,[.write (frame s+32) 8]),(b+20,[.write (frame s+40) 8])]

def inspectCount (b : Word) (s : State) : List Observation :=
  [(b+24,[.read (frame s+16) 8]),(b+28,[.read (frame s+24) 8]),
   (b+32,[.read (frame s+32) 8]),(b+36,[.read (frame s+40) 8]),
   (b+40,[.read (count s) 8]),(b+44,[])]

def inspectTime (b : Word) (s : State) (r : Row) : List Observation :=
  [(b+48,[.read (arg s+24) 8]),(b+52,[.read (arg s+32) 8]),(b+56,[]),
   (b+60,[]),(b+64,[]),(b+68,[]),(b+72,[]),(b+76,[]),
   (b+80,[.read (timestamp (input s) r) 8]),(b+84,[.read (arg s+48) 8]),
   (b+88,[]),(b+92,[.read (arg s+40) 8]),(b+96,[]),(b+100,[])]

def invoke (b : Word) (s : State) : List Observation :=
  [(b+104,[.write (arg s+8) 8]),(b+108,[])]

def epilogue (b : Word) (s : State) : List Observation :=
  [(b+116,[]),(b+120,[.read (frame s) 8,.read (frame s+8) 8]),(b+124,[])]

def schedule (b : Word) (s : State) (c : Config) : List Row → List Observation
  | [] => inspectCount b s ++ epilogue b s
  | r :: rs => inspectCount b s ++ inspectTime b s r ++
    if expired c r then invoke b s ++ SeenDropTail.ARM64.events (b+45520) s (dropRequest c r rs)
      ++ [(b+112,[])] ++ schedule b s c rs
    else epilogue b s

def events (b : Word) (s : State) (q : Request) := initial b s ++ schedule b s q.cfg q.rows

def Loop (b : Word) (s : State) (c : Config) : List Row → State → State → Prop
  | [], t, u => ∃ w, Segment b t (inspectCount b s) w ∧ Segment b w (epilogue b s) u
  | r :: rs, t, u => ∃ v w, Segment b t (inspectCount b s) v ∧ Segment b v (inspectTime b s r) w ∧
    if expired c r then ∃ x y z, Segment b w (invoke b s) x ∧
      SeenDropTail.ARM64.Run (b+45520) x y (dropRequest c r rs) ∧
      SeenDropTail.ARM64.events (b+45520) x (dropRequest c r rs) =
        SeenDropTail.ARM64.events (b+45520) s (dropRequest c r rs) ∧
      Segment b y [(b+112,[])] z ∧ Loop b s c rs z u
    else Segment b w (epilogue b s) u

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ v, Segment b s (initial b s) v ∧ Loop b s q.cfg q.rows v t

end Libp2p.SeenExpire.ARM64
