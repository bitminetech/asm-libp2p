import Models.PeerEvictARM64
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.PeerEvict.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

def frame (s : State) := s.sp - 16#64
def spills (s : State) :=
  ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s + 8) (s.readReg64 .lr))

def marked (s : State) (q : Request) :=
  (spills s).write64 (s.readReg64 .x3) (result q)

def expected (s : State) (q : Request) :=
  reference Memory.write32 Memory.write64 (s.readReg64 .x1) (s.readReg64 .x2) q (marked s q)

def localBytes (s : State) (a : Word) :=
  Contains (frame s) 16 a ∨ Contains (s.readReg64 .x3) 8 a

def slot (s : State) (q : Request) (i : Nat) (a : Word) :=
  Contains (peer (s.readReg64 .x2) i) 184 a ∨ Contains (topicRow (s.readReg64 .x1) q i) q.row.span a

def changed (s : State) (q : Request) (a : Word) :=
  localBytes s a ∨ ∃ i, selected q = some i ∧
    (Contains (peer (s.readReg64 .x2) i + 4) 4 a ∨ Contains (topicRow (s.readReg64 .x1) q i) q.row.span a)

def Protected (base : Word) (s : State) (a : Word) :=
  ¬Contains base 116 a ∧ ¬Contains (base+208) 44 a ∧ ¬Contains (s.readReg64 .x0) 16 a ∧
  ¬Contains (s.readReg64 .lr) 4 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  leaf : PeerRelease.ARM64.HasImage (base+208) s.mem
  codeExtent : base.toNat + 252 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Fields s.mem.read64 (s.readReg64 .x0) q
  table : Table s.mem.read32 s.mem.read64 (s.readReg64 .x2) q
  header : ∀ j < 2, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (j * 8)) 8 = true
  reads : ∀ i < q.count, let p := peer (s.readReg64 .x2) i
    s.mem.canRead (p+4) 4 = true ∧ s.mem.canRead (p+152) 8 = true
  write : s.mem.canWrite (s.readReg64 .x3) 8 = true
  requestSpan : (s.readReg64 .x0).toNat + 16 ≤ 2^64
  requestAlignment : (s.readReg64 .x0).toNat % 8 = 0
  tableSpan : (s.readReg64 .x2).toNat + q.count * 184 ≤ 2^64
  rowsSpan : (s.readReg64 .x1).toNat + q.count * q.row.span ≤ 2^64
  outputSpan : (s.readReg64 .x3).toNat + 8 ≤ 2^64
  outputAlignment : (s.readReg64 .x3).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  space : 16 ≤ s.sp.toNat
  stack : ∀ i < 2, let a := frame s + BitVec.ofNat 64 (8*i)
    s.mem.canRead a 8 = true ∧ s.mem.canWrite a 8 = true
  separate : ∀ a, localBytes s a → Protected base s a
  privateStack : ∀ a, Contains (frame s) 16 a → ¬Contains (s.readReg64 .x3) 8 a
  slotApart : ∀ i < q.count, ∀ a, slot s q i a → Protected base s a ∧ ¬ localBytes s a
  distinct : ∀ i < q.count, ∀ j < q.count, ∀ a, Contains (peer (s.readReg64 .x2) i) 184 a →
    ¬Contains (topicRow (s.readReg64 .x1) q j) q.row.span a
  peerSpan : ∀ i < q.count, let p := peer (s.readReg64 .x2) i
    p.toNat + 184 ≤ 2^64 ∧ p.toNat % 8 = 0 ∧ s.mem.canWrite (p+4) 4 = true
  rowSpan : ∀ i < q.count, let r := topicRow (s.readReg64 .x1) q i
    r.toNat + q.row.span ≤ 2^64 ∧ r.toNat % 8 = 0 ∧
    ∀ j < q.row.count, s.mem.canWrite (PeerRelease.cell r j) 8 = true
  returnOutside : ∀ i : Fin 29, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  externalLeaf : ∀ i : Fin 11, s.readReg64 .lr ≠ base + 208 + BitVec.ofNat 64 (4*i.val)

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
  | step {s t : State} {es : List Observation} (i : Fin 29)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]), (b+4,[]),
   (b+8,[.read (s.readReg64 .x0+8) 8]),(b+12,[]),(b+16,[]),(b+20,[])]

def visit (b : Word) (s : State) (q : Request) (i : Nat) : List Observation :=
  let p := peer (s.readReg64 .x2) i
  [(b+24,[]),(b+28,[]),(b+32,[]),(b+36,[.read (p+4) 4]),(b+40,[]),(b+44,[])] ++
    if retained q i then
      [(b+48,[.read (p+152) 8]),(b+52,[]),(b+56,[])] ++
        if (q.entry i).expires ≤ expiry q (winner q (i+1)) then [(b+60,[]),(b+64,[]),(b+68,[])] else []
    else []

def scan (b : Word) (s : State) (q : Request) : Nat → List Observation
  | 0 => []
  | i+1 => visit b s q i ++ scan b s q i

def dispatch (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+24,[]),(b+72,[.write (s.readReg64 .x3) 8]),(b+76,[])] ++
  if selected q = none then [] else
    [(b+80,[]),(b+84,[]),(b+88,[.read (s.readReg64 .x0) 8]),(b+92,[]),(b+96,[]),(b+100,[])]

def before (b : Word) (s : State) (q : Request) :=
  initial b s ++ scan b s q q.count ++ dispatch b s q

def afterCall (b : Word) (s : State) : List Observation :=
  [(b+104,[]),(b+108,[.read (frame s) 8,.read (frame s+8) 8]),(b+112,[])]

def leafTrace (b : Word) (s : State) (q : Request) (i : Nat) :=
  PeerRelease.ARM64.headerTrace (b+208) (s.readReg64 .x0) (peer (s.readReg64 .x2) i) ++
    PeerRelease.ARM64.loopTrace (b+208) (topicRow (s.readReg64 .x1) q i) 0 q.row.count

def middle (b : Word) (s : State) (q : Request) :=
  ((selected q).map (leafTrace b s q)).getD []

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ middle b s q ++ afterCall b s

def Invoke (b : Word) (s u v : State) (q : Request) : Prop :=
  (selected q = none ∧ v = u) ∨
  ∃ i, selected q = some i ∧ PeerRelease.ARM64.CallBoundary (b+208) u q.row ∧
    u.readReg64 .x0 = s.readReg64 .x0 ∧ u.readReg64 .x1 = topicRow (s.readReg64 .x1) q i ∧
    u.readReg64 .x2 = peer (s.readReg64 .x2) i ∧ u.readReg64 .lr = b+104 ∧
    PeerRelease.ARM64.ObservedRun (b+208) u (middle b s q) v

def Run (b : Word) (s t : State) (q : Request) : Prop :=
  ∃ u v, Segment b s (before b s q) u ∧ Invoke b s u v q ∧ v.pc = b+104 ∧
    Segment b v (afterCall b s) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  ∀ a, ¬ changed s q a → t.mem.cells a = s.mem.cells a

end Libp2p.PeerEvict.ARM64
