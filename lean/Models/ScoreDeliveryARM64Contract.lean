import Requirements.BehaviourPenaltyARM64Equal
import Models.ScoreDeliveryARM64
import Models.StreamResetARM64Contract
import Requirements.ScoreDelivery
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.ScoreDelivery.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def owned (s : State) (q : Request) (p : Word) :=
  active q ∧ ((q.first ≠ 0 ∧ Contains (cell (ptr s) q + 24) 8 p) ∨
    (inMesh q ∧ Contains (cell (ptr s) q + 32) 8 p))

def result (s : State) (q : Request) := reference .arm64 Memory.write64 (ptr s) q s.mem

def Ready (base : Word) (s t : State) (q : Request) :=
  t.mem = s.mem ∧ t.pc = base+88 ∧ t.status = .Running ∧ t.sp = s.sp ∧
  ptr t = cell (ptr s) q ∧ t.readReg64 .x6 = topicSlot (ptr s) q ∧ t.readReg64 .x2 = q.first ∧ t.fpsr = s.fpsr ∧
  ambient t = ambient s ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 152 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stateSpan : (ptr s).toNat + q.size ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 24 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  buffers : ∀ x, Contains (ptr s) q.size x → ¬Contains (arg s) 24 x
  topic : s.mem.canRead ((arg s)+8) 8 = true
  scoring : s.mem.canRead ((ptr s)+920) 8 = true
  startField : s.mem.canRead ((ptr s)+1344) 8 = true
  used : s.mem.canRead (topicSlot (ptr s) q) 8 = true
  flags : s.mem.canRead (topicSlot (ptr s) q+8) 8 = true
  peer : s.mem.canRead ((arg s)) 8 = true
  count : s.mem.canRead ((ptr s)+1352) 8 = true
  matrix : s.mem.canRead ((ptr s)+1360) 8 = true
  first : s.mem.canRead (arg s+16) 8 = true
  member : s.mem.canRead (cell (ptr s) q) 8 = true
  firstCounter : s.mem.canRead (cell (ptr s) q+24) 8 = true
  firstLimit : s.mem.canRead (topicSlot (ptr s) q+368) 8 = true
  meshCounter : s.mem.canRead (cell (ptr s) q+32) 8 = true
  meshLimit : s.mem.canRead (topicSlot (ptr s) q+400) 8 = true
  firstWrite : s.mem.canWrite (cell (ptr s) q+24) 8 = true
  meshWrite : s.mem.canWrite (cell (ptr s) q+32) 8 = true
  inside : ∀ a, owned s q a → Contains (ptr s) q.size a
  apart : ∀ a, Contains (cell (ptr s) q+24) 8 a →
    ¬Contains (cell (ptr s) q) 8 a ∧ ¬Contains (cell (ptr s) q+32) 8 a ∧
    ¬Contains (topicSlot (ptr s) q+400) 8 a
  separate : ∀ a, owned s q a → ¬Contains base 152 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 38, s.readReg64 .lr ≠ base + word (4*i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

def accesses (s : State) (i : Instr) : List Access :=
  match i with
  | .ldrSimd .D64 _ mode => [.read (evalAddrMode s mode).1 8]
  | .strSimd .D64 _ mode => [.write (evalAddrMode s mode).1 8]
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    [.write a 8, .write (a+8) 8]
  | _ => PeerRelease.ARM64.accesses s i

def grant (s : State) (i : Instr) : Prop :=
  match i with
  | .ldrSimd .D64 _ mode => s.mem.canRead (evalAddrMode s mode).1 8 = true
  | .strSimd .D64 _ mode => s.mem.canWrite (evalAddrMode s mode).1 8 = true
  | .stp .W64 _ _ mode =>
    let a := (evalAddrMode s mode).1
    s.spAligned = true ∧ s.mem.canWrite a 8 = true ∧ s.mem.canWrite (a+8) 8 = true
  | .ldp .W64 false _ _ _ => s.spAligned = true ∧ PeerRelease.ARM64.permitted s i
  | _ => PeerRelease.ARM64.permitted s i

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 38)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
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

def visits (b : Word) (s : State) (q : Request) : List Observation := route q
  [(b,[.read ((arg s)+8) 8]), (b+4,[.read ((ptr s)+920) 8]), (b+8,[])]
  [(b+12,[.read ((ptr s)+1344) 8]), (b+16,[]), (b+20,[]), (b+24,[]), (b+28,[.read (topicSlot (ptr s) q) 8]), (b+32,[])]
  [(b+36,[.read (topicSlot (ptr s) q+8) 8]), (b+40,[])]
  [(b+44,[]), (b+48,[])]
  [(b+52,[]), (b+56,[.read (arg s) 8]), (b+60,[.read (ptr s+1352) 8]), (b+64,[]),
   (b+68,[.read (ptr s+1360) 8]), (b+72,[]), (b+76,[]), (b+80,[]), (b+84,[.read (arg s+16) 8])]

def firstTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+88,[]),(b+92,[])] ++ (if q.first = 0 then [] else
    [(b+96,[.read (cell (ptr s) q+24) 8]), (b+100,[]),
     (b+104,[.read (topicSlot (ptr s) q+368) 8]), (b+108,[]),
     (b+112,[.write (cell (ptr s) q+24) 8])])

def meshTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+116,[.read (cell (ptr s) q) 8]),(b+120,[])] ++ (if inMesh q then
    [(b+124,[.read (cell (ptr s) q+32) 8]), (b+128,[]),
     (b+132,[.read (topicSlot (ptr s) q+400) 8]), (b+136,[]),
     (b+140,[.write (cell (ptr s) q+32) 8]),(b+144,[]),(b+148,[])]
    else [(b+44,[]),(b+48,[])])

def events (b : Word) (s : State) (q : Request) :=
  visits b s q ++ if active q then firstTrace b s q ++ meshTrace b s q else []

def raiseBits (f : BitVec 32) (e : Exceptions) := f ||| BehaviourPenalty.ARM64.stickyBits e
def retained (s : State) := {ambient s with fpsr := 0, vregs := VRegFile.empty}
def ABI (s t : State) :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ retained t = retained s ∧
    (∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → t.readVReg128 i = s.readVReg128 i)

end Libp2p.ScoreDelivery.ARM64
