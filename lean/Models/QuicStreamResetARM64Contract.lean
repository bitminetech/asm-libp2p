import Requirements.StreamKillARM64Equal
import Models.QuicStreamResetARM64
import Models.HeapFreeARM64Path
import Requirements.QuicStreamReset
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.QuicStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev actions (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 16
def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def pending (s : State) (q : Request) := notify Memory.write64 (ptr s) q (pair s)
def nested (b : Word) (s : State) (q : Request) :=
  ((((s.setMem (pending s q)).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)).writeReg64 .lr (b+132)).setPC (b-4480)
def result (b : Word) (s : State) (q : Request) :=
  if matched q then StreamKill.ARM64.result (b-4480) (nested b s q) q.kill else pair s
def localBytes (s : State) := Contains (frame s) 16
def owned (s : State) (q : Request) (a : Word) :=
  localBytes s a ∨ Contains (actions s) q.kill.failure.extent a ∨
  Contains (ptr s) q.extent a ∨ Contains (frame s-96) 96 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 144 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 112 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 16 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  source : Source s.mem.read64 s.mem.read32 (ptr s) q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 36, s.readReg64 .lr ≠ base+word (4*i.val)
  actionSpan : (actions s).toNat + q.kill.failure.extent ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 216 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) q.extent a → ¬Contains (actions s) q.kill.failure.extent a
  stackApart : ∀ a, localBytes s a ∨ Contains (frame s-96) 96 a →
    ¬Contains (ptr s) q.extent a ∧ ¬Contains (actions s) q.kill.failure.extent a
  separate : ∀ a, owned s q a → ¬Contains base 144 a ∧
    ¬Contains (arg s) 216 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  fieldApart : ∀ a, localBytes s a →
    ∀ p, p = ptr s+1320 ∨ p = arg s+184 ∨ p = arg s+192 ∨
      p = arg s+200 ∨ p = arg s+208 ∨ p = arg s+176 ∨
      p = ptr s+1504 ∨ p = atList (ptr s) q ∨ p = atList (ptr s) q+16 →
      ¬Contains p 8 a
  r0 : s.mem.canRead (ptr s+1320) 8 = true
  r1 : s.mem.canRead (arg s+184) 8 = true
  r2 : q.key < q.count → s.mem.canRead (arg s+192) 8 = true
  r3 : q.key < q.count → q.index < q.count → s.mem.canRead (arg s+200) 8 = true
  r4 : q.key < q.count → q.index < q.count → q.live ≠ 0 → s.mem.canRead (arg s+208) 8 = true
  r5 : q.key < q.count → q.index < q.count → q.live ≠ 0 → s.mem.canRead (arg s+176) 8 = true
  r6 : matched q → s.mem.canRead (ptr s+1504) 8 = true
  r7 : matched q → s.mem.canRead (atList (ptr s) q) 8 = true
  r8 : matched q → s.mem.canRead (atList (ptr s) q+16) 8 = true
  w0 : matched q → ¬space q < 56 → s.mem.canWrite (atList (ptr s) q+16) 8 = true
  w1 : matched q → ¬space q < 56 → s.mem.canWrite (dest (ptr s) q) 8 = true
  w2 : matched q → ¬space q < 56 → s.mem.canWrite (dest (ptr s) q+8) 8 = true
  w3 : matched q → ¬space q < 56 → s.mem.canWrite (dest (ptr s) q+16) 8 = true
  w4 : matched q → ¬space q < 56 → s.mem.canWrite (dest (ptr s) q+24) 8 = true
  childEntry : matched q → ∀ u : State, u.pc = base-4480 → u.status = .Running →
    ptr u = ptr s → arg u = arg s → actions u = actions s → u.sp = frame s → u.readReg64 .x29 = frame s →
    u.readReg64 .lr = base+132 → u.mem = pending s q → StreamKill.ARM64.CallBoundary (base-4480) u q.kill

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
  | step {s t : State} {es : List Observation} (i : Fin 36)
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

def path (q : Request) : List (Fin 36) :=
  [0,1,2,3,4,5] ++
    (if q.key < q.count then [6,7,8] ++
      (if q.index < q.count then [9,10] ++
        (if q.live = 0 then [] else [11,12,13,14] ++
          (if q.id = q.event.stream then [15,16,17,18,19,20,21] ++
            (if space q < 56 then [] else [22,23,24,25,26,27,28,29,30,31]) ++ [32]
          else []))
      else [])
    else [])

def event (b : Word) (s : State) (q : Request) (i : Fin 36) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.read (ptr s+1320) 8]
    | 3 => [.read (arg s+184) 8]
    | 6 => [.read (arg s+192) 8]
    | 9 => [.read (arg s+200) 8]
    | 11 => [.read (arg s+208) 8]
    | 12 => [.read (arg s+176) 8]
    | 15 => [.read (ptr s+1504) 8]
    | 17 => [.read (atList (ptr s) q) 8]
    | 18 => [.read (atList (ptr s) q+16) 8]
    | 25 => [.write (atList (ptr s) q+16) 8]
    | 27 => [.write (dest (ptr s) q) 8]
    | 29 => [.write (dest (ptr s) q+8) 8]
    | 30 => [.write (dest (ptr s) q+16) 8]
    | 31 => [.write (dest (ptr s) q+24) 8]
    | _ => []
  (b+word (4*i.val),data)
def entry (b : Word) (s : State) (q : Request) := (path q).map (event b s q)
def exitPath (b : Word) (s : State) : List Observation :=
  [(b+132,[]),(b+136,[.read (frame s) 8,.read (frame s+8) 8]),(b+140,[])]
def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (entry b s q) u ∧
    (if matched q then StreamKill.ARM64.CallBoundary (b-4480) u q.kill ∧
    StreamKill.ARM64.Run (b-4480) u v q.kill else u = v) ∧
    Segment b v (exitPath b s) t

end Libp2p.QuicStreamReset.ARM64
