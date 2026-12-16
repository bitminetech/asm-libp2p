import Requirements.StreamResetARM64Equal
import Models.StreamAbortARM64
import Models.HeapFreeARM64Path
import Requirements.StreamAbort
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.StreamAbort.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev actions (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 16
def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def pending (s : State) (q : Request) := emit Memory.write64 (actions s) q (pair s)
def nested (b : Word) (s : State) (q : Request) :=
  ((((s.setMem (pending s q)).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)).writeReg64 .lr (b+156)).setPC (b+176)
def result (b : Word) (s : State) (q : Request) := StreamReset.ARM64.result (nested b s q) q.reset
def localBytes (s : State) := Contains (frame s) 16
def owned (s : State) (q : Request) (a : Word) :=
  localBytes s a ∨ Contains (actions s) q.failure.extent a ∨
  Contains (ptr s) q.reset.heap.extent a ∨ Contains (frame s-48) 48 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 292 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 64 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 16 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  fields : Inputs s.mem.read64 (ptr s) (arg s) (actions s) q
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 41, s.readReg64 .lr ≠ base+word (4*i.val)
  actionSpan : (actions s).toNat + q.failure.extent ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 24 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.reset.heap.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) q.reset.heap.extent a → ¬Contains (actions s) q.failure.extent a
  stackApart : ∀ a, localBytes s a ∨ Contains (frame s-48) 48 a →
    ¬Contains (ptr s) q.reset.heap.extent a ∧ ¬Contains (actions s) q.failure.extent a
  separate : ∀ a, owned s q a → ¬Contains base 164 a ∧
    ¬Contains (arg s) 24 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  fieldApart : ∀ a, localBytes s a →
    ∀ p, p = arg s ∨ p = arg s+8 ∨ p = arg s+16 ∨ p = ptr s+slot q+24 ∨ p = ptr s+slot q+32 ∨
      p = ptr s+slot q+352 ∨ p = ptr s+slot q+48 ∨ p = actions s ∨ p = actions s+8 ∨ p = actions s+16 →
      ¬Contains p 8 a
  slotR : s.mem.canRead (arg s) 8 = true
  flagsR : s.mem.canRead (ptr s+slot q+24) 8 = true
  kindR : s.mem.canRead (ptr s+slot q+32) 8 = true
  sizeR : s.mem.canRead (actions s) 8 = true
  offsetR : s.mem.canRead (actions s+8) 8 = true
  countR : s.mem.canRead (actions s+16) 8 = true
  handleR : s.mem.canRead (arg s+8) 8 = true
  targetR : s.mem.canRead (ptr s+slot q+352) 8 = true
  tagR : s.mem.canRead (ptr s+slot q+48) 8 = true
  reasonR : s.mem.canRead (arg s+16) 8 = true
  reasonW : ¬room q < 32 → s.mem.canWrite (actions s+cursor q+24) 8 = true
  countW : ¬room q < 24 → s.mem.canWrite (actions s+16) 8 = true
  sizeW : ¬room q < 24 → s.mem.canWrite (actions s+cursor q) 8 = true
  kindW : ¬room q < 24 → s.mem.canWrite (actions s+cursor q+8) 8 = true
  valueW : ¬room q < 24 → s.mem.canWrite (actions s+cursor q+16) 8 = true
  resetEntry : ∀ u : State, u.pc = base+176 → u.status = .Running →
    ptr u = ptr s → arg u = arg s → u.sp = frame s → u.readReg64 .x29 = frame s →
    u.readReg64 .lr = base+156 → u.mem = pending s q → StreamReset.ARM64.CallBoundary (base+176) u q.reset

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
  | step {s t : State} {es : List Observation} (i : Fin 41)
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

def path (q : Request) : List (Fin 41) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13] ++
    (if q.kind = 3 then
      [14] ++ (if flags q &&& 128 = 0 then [] else
        [15,16] ++ (if room q < 24 then [] else [17,18,19,20,33,34,35,36,37]))
    else
      [21] ++ (if q.kind = 0 then
        [22] ++ (if flags q &&& 1 = 0 then [] else
          [23,24,25] ++ (if q.target = 3 then
            [26,27] ++ (if room q < 32 then [] else [28,29,30,31,32,33,34,35,36,37])
          else []))
      else [])) ++ [38]

def event (b : Word) (s : State) (q : Request) (i : Fin 41) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.read (arg s) 8]
    | 4 => [.read (ptr s+slot q+24) 8]
    | 5 => [.read (ptr s+slot q+32) 8]
    | 6 => [.read (actions s) 8]
    | 7 => [.read (actions s+8) 8]
    | 8 => [.read (actions s+16) 8]
    | 17 => [.read (arg s+8) 8]
    | 23 => [.read (ptr s+slot q+352) 8]
    | 28 => [.read (ptr s+slot q+48) 8]
    | 29 => [.read (arg s+16) 8]
    | 30 => [.write (actions s+cursor q+24) 8]
    | 34 => [.write (actions s+16) 8]
    | 35 => [.write (actions s+cursor q) 8]
    | 36 => [.write (actions s+cursor q+8) 8]
    | 37 => [.write (actions s+cursor q+16) 8]
    | _ => []
  (b+word (4*i.val),data)
def entry (b : Word) (s : State) (q : Request) := (path q).map (event b s q)
def exitPath (b : Word) (s : State) : List Observation :=
  [(b+156,[.read (frame s) 8,.read (frame s+8) 8]),(b+160,[])]
def events (b : Word) (s : State) (q : Request) :=
  entry b s q ++ StreamReset.ARM64.events (b+176) (nested b s q) q.reset ++ exitPath b s

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (entry b s q) u ∧ StreamReset.ARM64.Run (b+176) u v q.reset ∧
    Segment b v (exitPath b s) t

end Libp2p.StreamAbort.ARM64
