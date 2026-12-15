import Models.IdxDelARM64
import Models.StreamResetARM64Contract
import Requirements.IdxDel
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
def owned (s : State) (q : Request) (a : Word) := Contains (ptr s) (4*q.slots) a

def result (s : State) (q : Request) := reference q Memory.write32 (ptr s) s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  extent : base.toNat + 260 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  layout : Layout q (ptr s) (arg s) (input s)
  data : DataAt s.mem.read64 s.mem.read32 s.mem.read8 (ptr s) (arg s) (input s) q
  header : ∀ j < 3, s.mem.canRead (arg s + word (j * 8)) 8 = true
  slot : ∀ i < q.slots, s.mem.canRead (cell (ptr s) i) 4 = true
  writes : ∀ i < q.slots, s.mem.canWrite (cell (ptr s) i) 4 = true
  rows : ∀ e ∈ q.target :: q.entries, let p := row (input s) q e
    s.mem.canRead p 8 = true ∧ ∀ j < 32, s.mem.canRead (p + 8 + word j) 1 = true
  stackAlignment : s.sp.toNat % 16 = 0
  separate : ∀ a, owned s q a → ¬Contains base 260 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧
    ¬Contains (arg s) 24 a ∧ ¬Contains (input s) (recordSize q) a
  outside : ∀ i : Fin 65, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 65)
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

end Libp2p.IdxDel.ARM64
