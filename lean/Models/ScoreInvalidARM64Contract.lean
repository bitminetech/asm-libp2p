import Requirements.BehaviourPenaltyARM64Equal
import Models.ScoreInvalidARM64
import Models.StreamResetARM64Contract
import Requirements.ScoreInvalid
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.ScoreInvalid.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def owned (s : State) (q : Request) (p : Word) :=
  active q ∧ BehaviourPenalty.ARM64.InBytes p (cell (ptr s) q) 8

def result (s : State) (q : Request) := reference .arm64 Memory.write64 (ptr s) q s.mem

def Ready (base : Word) (s t : State) (q : Request) :=
  t.mem = s.mem ∧ t.pc = base+88 ∧ t.status = .Running ∧ t.sp = s.sp ∧
  ptr t = cell (ptr s) q ∧ arg t = arg s + 16 ∧ t.fpsr = s.fpsr ∧
  ambient t = ambient s ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 116 ≤ 2^64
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
  bodyImage : BehaviourPenalty.ARM64.HasImage (base+88) s.mem
  update : active q → ∀ t, Ready base s t q → BehaviourPenalty.ARM64.Entry (base+88) t
  separate : ∀ a, owned s q a → ¬Contains base 116 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 22, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 22)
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
  [(b+52,[.read ((arg s)) 8]), (b+56,[.read ((ptr s)+1352) 8]), (b+60,[]), (b+64,[.read ((ptr s)+1360) 8]), (b+68,[]), (b+72,[]), (b+76,[]), (b+80,[]), (b+84,[])]

def PrefixResult (b : Word) (s t : State) (q : Request) :=
  if active q then Ready b s t q else
    Preserved s t ∧ ptr t = 0 ∧ t.mem = s.mem

end Libp2p.ScoreInvalid.ARM64
