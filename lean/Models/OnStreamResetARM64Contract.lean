import Models.OnStreamResetARM64
import Models.StreamResetARM64Contract
import Requirements.OnStreamReset
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def bottom (s : State) := frame s - 48
def localBytes (s : State) := Contains (bottom s) 80
def stateBytes (s : State) (q : Request) := Contains (ptr s) q.row.extent
def owned (s : State) (q : Request) (a : Word) := localBytes s a ∨ stateBytes s q a
def paired (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def staged (s : State) (q : Request) := (paired s).write64 (frame s+16) (word (OnStreamClose.slot q.row))

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  reset : StreamReset.ARM64.HasImage (base+464) s.mem
  heap : HeapFree.ARM64.HasImage (base+464-35472) s.mem
  codeExtent : base.toNat + 580 ≤ 2^64
  codeStart : 35472 ≤ (base+464).toNat
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  event : s.mem.canRead (arg s+16) 8 = true
  eventSpan : (arg s).toNat + 24 ≤ 2^64
  eventAlignment : (arg s).toNat % 8 = 0
  read : ∀ i, i % 8 = 0 → i + 8 ≤ q.row.extent → s.mem.canRead (ptr s+word i) 8 = true
  write : ∀ i, HeapFree.Slot q.reset.heap i → s.mem.canWrite (ptr s+word i) 8 = true
  stateSpan : (ptr s).toNat + q.row.extent ≤ 2^64
  stateAlignment : (ptr s).toNat % 8 = 0
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 80 ≤ s.sp.toNat
  stack : ∀ i, i + 8 ≤ 80 → s.mem.canRead (bottom s+word i) 8 = true ∧
    s.mem.canWrite (bottom s+word i) 8 = true
  disjoint : ∀ a, stateBytes s q a → ¬localBytes s a
  separate : ∀ a, owned s q a → ¬Contains base 112 a ∧ ¬Contains (base+464) 116 a ∧
    ¬Contains (base+464-35472) 228 a ∧ ¬Contains (arg s) 24 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 28, s.readReg64 .lr ≠ base + word (4*i.val)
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
  | step {s t : State} {es : List Observation} (i : Fin 28)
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

def seed (b : Word) (s : State) (q : Request) : State :=
  { ((s.writeReg64 .x1 (frame s+16)).writeReg64 .x29 (frame s)).writeReg64 .lr (b+100)
    with sp := frame s, mem := staged s q }

def result (b : Word) (s : State) (q : Request) :=
  if selected q = 0 then paired s else
    let u := seed b s q
    reference Memory.write64 (StreamReset.ARM64.marshal u) (ptr s) q (StreamReset.ARM64.spills u q.reset)

end Libp2p.OnStreamReset.ARM64
