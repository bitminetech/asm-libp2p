import Models.SortScoreARM64
import Requirements.SortScore
import Requirements.PeerReleaseARM64Equal

set_option maxRecDepth 40000
namespace Libp2p.SortScore.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := fun (s : State) => s.readReg64 .x0
abbrev arg := fun (s : State) => s.readReg64 .x1
abbrev write := Memory.write64

abbrev table (s : State) := s.readReg64 .x2

def owned (s : State) (q : Request) (a : Word) :=
  Contains (ptr s) (4*q.input.length) a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  start : s.pc = base
  running : s.status = .Running
  codeExtent : base.toNat + 232 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 58, s.readReg64 .lr ≠ base+word (4*i.val)
  separate : ∀ a, owned s q a → ¬Contains base 232 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  countR : s.mem.canRead (arg s) 8 = true
  listR : ∀ k, k < q.input.length → s.mem.canRead (cell (ptr s) k) 4 = true
  listW : ∀ k, k < q.input.length → s.mem.canWrite (cell (ptr s) k) 4 = true
  scoreR : ∀ x ∈ q.input, s.mem.canRead (field (table s) x) 8 = true
  contents : Contents s.mem.read32 (ptr s) q.input
  valid : Valid q
  count : s.mem.read64 (arg s) = word q.input.length
  scores : ∀ x ∈ q.input, s.mem.read64 (field (table s) x) = q.score x
  listSpan : (ptr s).toNat + 4*q.input.length ≤ 2^64
  listAlign : (ptr s).toNat % 4 = 0
  countSpan : (arg s).toNat + 8 ≤ 2^64
  countAlign : (arg s).toNat % 8 = 0
  tableSpan : (table s).toNat + q.slots*PeerAt.peerStride ≤ 2^64
  tableAlign : (table s).toNat % 8 = 0
  apart : ∀ a, owned s q a → ¬Contains (arg s) 8 a ∧ ¬Contains (table s) (q.slots*PeerAt.peerStride) a

abbrev grant := PeerRelease.ARM64.permitted
abbrev accesses := PeerRelease.ARM64.accesses

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 58)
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

end Libp2p.SortScore.ARM64
