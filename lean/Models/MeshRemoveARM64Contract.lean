import Models.MeshRemoveARM64
import Requirements.MeshRemove
import Requirements.ScoreMeshLeaveARM64Equal

namespace Libp2p.MeshRemove.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def count (s : State) := arg s + 288
def failure (s : State) := ptr s + 40
def edits (s : State) (a : Word) :=
  Contains (failure s) 8 a ∨ Contains (ptr s) 8 a ∨ Contains (count s) 8 a
def owned (s : State) (a : Word) := localBytes s a ∨ edits s a
def spills (s : State) :=
  (((s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)).write64
    (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def result (s : State) (q : Request) :=
  update .arm64 q Memory.write64 (ptr s) (arg s) (spills s)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  child : ScoreMeshLeave.ARM64.HasImage (b+12080) s.mem
  extent : b.toNat + 12180 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  stackAlignment : s.sp.toNat % 16 = 0
  stackExtent : 32 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s+word i) 8 = true ∧
    s.mem.canWrite (frame s+word i) 8 = true
  valid : valid q
  buffers : Buffers (ptr s) (arg s) (s.readReg64 .x2) (s.readReg64 .x3)
  fields : Inputs s.mem.read64 (ptr s) (arg s) (s.readReg64 .x2) (s.readReg64 .x3) q
  apart : ∀ a, localBytes s a → ¬Contains (ptr s) 64 a ∧ ¬Contains (arg s) 456 a ∧
    ¬Contains (s.readReg64 .x2) 8 a ∧ ¬Contains (s.readReg64 .x3) 8 a
  disjoint : ∀ a, Contains (count s) 8 a → ¬Contains (ptr s) 64 a
  separate : ∀ a, owned s a → ¬Contains b 52 a ∧ ¬Contains (b+12080) 100 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  outside : ¬Contains b 52 (s.readReg64 .lr) ∧ ¬Contains (b+12080) 100 (s.readReg64 .lr)
  readCount : s.mem.canRead (count s) 8 = true
  writeCount : s.mem.canWrite (count s) 8 = true
  writeMember : s.mem.canWrite (ptr s) 8 = true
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
  | step {s t : State} {es : List Observation} (i : Fin 13)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Footprint (s t : State) : Prop :=
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  (∀ a, ¬owned s a → t.mem.cells a = s.mem.cells a)

abbrev ABI := ScoreMeshLeave.ARM64.ABI

def before (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),(b+12,[])]

def after (b : Word) (s : State) : List Observation :=
  [(b+16,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+20,[.read (ptr s) 8]),(b+24,[]),(b+28,[.write (ptr s) 8]),
   (b+32,[.read (count s) 8]),(b+36,[]),(b+40,[.write (count s) 8]),
   (b+44,[.read (frame s) 8,.read (frame s+8) 8]),(b+48,[])]

def inner (b : Word) (s : State) (q : Request) :=
  ScoreMeshLeave.ARM64.events (b+12080) s q.departure

def events (b : Word) (s : State) (q : Request) :=
  before b s ++ inner b s q ++ after b s

end Libp2p.MeshRemove.ARM64
