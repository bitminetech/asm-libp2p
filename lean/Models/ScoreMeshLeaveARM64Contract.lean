import Requirements.BehaviourPenaltyARM64Equal
import Models.ScoreMeshLeaveARM64
import Models.StreamResetARM64Contract
import Requirements.ScoreMeshLeave
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.ScoreMeshLeave.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr

def owned (s : State) (q : Request) (p : Word) :=
  charge .arm64 q ∧ Contains ((s.readReg64 .x0)+40) 8 p

def result (s : State) (q : Request) :=
  applyUpdate .arm64 q Memory.write64 (s.readReg64 .x0) s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 100 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  stackAlignment : s.sp.toNat % 16 = 0
  buffers : Buffers (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (s.readReg64 .x3)
  fields : Inputs s.mem.read64 (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) (s.readReg64 .x3) q
  scoring : s.mem.canRead ((s.readReg64 .x3)) 8 = true
  used : s.mem.canRead ((s.readReg64 .x1)) 8 = true
  flags : s.mem.canRead ((s.readReg64 .x1)+8) 8 = true
  member : s.mem.canRead ((s.readReg64 .x0)) 8 = true
  now : s.mem.canRead ((s.readReg64 .x2)) 8 = true
  graft : s.mem.canRead ((s.readReg64 .x0)+8) 8 = true
  activation : s.mem.canRead ((s.readReg64 .x1)+408) 8 = true
  deliveries : s.mem.canRead ((s.readReg64 .x0)+32) 8 = true
  threshold : s.mem.canRead ((s.readReg64 .x1)+392) 8 = true
  failure : s.mem.canRead ((s.readReg64 .x0)+40) 8 = true
  writeFailure : s.mem.canWrite ((s.readReg64 .x0)+40) 8 = true
  separate : ∀ a, owned s q a → ¬Contains base 100 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 25, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 25)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Footprint (s t : State) (q : Request) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a)

def retained (s : State) := {ambient s with fpsr := 0, vregs := VRegFile.empty}
def ABI (s t : State) :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ retained t = retained s ∧
    (∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → t.readVReg128 i = s.readVReg128 i)


def events (b : Word) (s : State) (q : Request) : List Observation := route .arm64 q
  [(b,[.read ((s.readReg64 .x3)) 8]), (b+4,[])]
  [(b+8,[.read ((s.readReg64 .x1)) 8]), (b+12,[])]
  [(b+16,[.read ((s.readReg64 .x1)+8) 8]), (b+20,[])]
  [(b+24,[.read ((s.readReg64 .x0)) 8]), (b+28,[])]
  [(b+32,[.read ((s.readReg64 .x2)) 8]), (b+36,[.read ((s.readReg64 .x0)+8) 8]), (b+40,[]), (b+44,[.read ((s.readReg64 .x1)+408) 8]), (b+48,[]), (b+52,[])]
  [(b+56,[.read ((s.readReg64 .x0)+32) 8]), (b+60,[.read ((s.readReg64 .x1)+392) 8]), (b+64,[]), (b+68,[])]
  [(b+72,[]), (b+76,[]), (b+80,[.read ((s.readReg64 .x0)+40) 8]), (b+84,[]), (b+88,[.write ((s.readReg64 .x0)+40) 8])]
  [(b+92,[]), (b+96,[])]

def finalFlags (m : BitVec 32) (q : Request) : BitVec 32 :=
  if eligible q then
    let a := q.deliveries
    let b := q.threshold
    let cmp := m ||| (fpCmp fpFormat64 false a b).2
    if Binary64.less .arm64 a b then
      let d := fpSub fpFormat64 .RNE b a
      let sq := fpMul fpFormat64 .RNE d.1 d.1
      let sum := fpAdd fpFormat64 .RNE sq.1 q.failure
      ((cmp ||| d.2) ||| sq.2) ||| sum.2
    else cmp
  else m

def Complete (s t : State) (q : Request) :=
  ABI s t ∧ t.readReg64 .x0 = (reference .arm64 q).1 ∧
  t.mem = result s q ∧ t.fpsr = finalFlags s.fpsr q

end Libp2p.ScoreMeshLeave.ARM64
