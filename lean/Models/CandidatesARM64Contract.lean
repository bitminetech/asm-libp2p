import Models.CandidatesARM64
import Requirements.Candidates
import Requirements.PeerReleaseARM64Equal

set_option maxRecDepth 40000
namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev peers := fun (s : State) => s.readReg64 .x0
abbrev column := fun (s : State) => s.readReg64 .x1
abbrev write := Memory.write64

abbrev arg (s : State) := s.readReg64 .x2

abbrev ptr (s : State) := s.readReg64 .x3

def region (s : State) (q : Request) (a : Word) := Contains (ptr s) (4*q.count) a
def owned (s : State) (q : Request) (a : Word) :=
  region s q a ∨ Contains (arg s) 8 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  start : s.pc = base
  running : s.status = .Running
  codeExtent : base.toNat + 324 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 81, s.readReg64 .lr ≠ base+word (4*i.val)
  separate : ∀ a, owned s q a → ¬Contains base 324 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  valid : Valid q
  inputs : Inputs s.mem.read64 s.mem.read32 (peers s) (column s) q
  transfer : Transfer s.mem.read64 (arg s) q
  listW : ∀ k, k < q.count → s.mem.canWrite (cell (ptr s) k) 4 = true
  countW : s.mem.canWrite (arg s) 8 = true
  sourceR : ∀ a n, Source (peers s) (column s) (arg s) q a n → s.mem.canRead a n = true
  listSpan : (ptr s).toNat + 4*q.count ≤ 2^64
  listAlign : (ptr s).toNat % 8 = 0
  argSpan : (arg s).toNat + 48 ≤ 2^64
  argAlign : (arg s).toNat % 8 = 0
  peersSpan : (peers s).toNat + 184*q.count ≤ 2^64
  peersAlign : (peers s).toNat % 8 = 0
  columnSpan : (column s).toNat + columnBytes q ≤ 2^64
  columnAlign : (column s).toNat % 8 = 0
  listApart : ∀ a n, Source (peers s) (column s) (arg s) q a n →
    ∀ j < n, ¬region s q (a + word j)
  inputsApart : ∀ a, Contains (arg s) 48 a ∨ region s q a →
    ¬Contains (peers s) (184*q.count) a ∧ ¬Contains (column s) (columnBytes q) a

abbrev grant := PeerRelease.ARM64.permitted
abbrev accesses := PeerRelease.ARM64.accesses

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 81)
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

end Libp2p.Candidates.ARM64
