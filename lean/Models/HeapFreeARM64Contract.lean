import Models.HeapFreeARM64
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev accesses := PeerRelease.ARM64.accesses
abbrev grant := PeerRelease.ARM64.permitted
abbrev ptr (s : State) := s.readReg64 .x0
abbrev arg (s : State) := s.readReg64 .x1

def owned (s : State) (q : Request) (a : Word) : Prop :=
  ∃ i, Slot q i ∧ Contains (ptr s + word i) 8 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 228 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  request : s.mem.canRead (arg s) 8 = true
  rights : ∀ i, Slot q i → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  requestSpan : (arg s).toNat + 8 ≤ 2^64
  requestAlignment : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, owned s q a →
    ¬Contains base 228 a ∧ ¬Contains (arg s) 8 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 57, s.readReg64 .lr ≠ base + word (4*i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 57)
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

def Inside (state input : Word) (q : Request) : Access → Prop
  | .read a w => w = 8 ∧ (a = input ∨ ∃ i, Slot q i ∧ a = state + word i)
  | .write a w => w = 8 ∧ ∃ i, Slot q i ∧ a = state + word i

def Safe (s : State) (q : Request) (es : List Observation) : Prop :=
  ∀ o ∈ es, ∀ a ∈ o.2, Inside (ptr s) (arg s) q a

end Libp2p.HeapFree.ARM64
