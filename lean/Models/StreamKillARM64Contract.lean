import Requirements.StreamFreeARM64Equal
import Models.StreamKillARM64
import Models.HeapFreeARM64Path
import Requirements.StreamKill
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.StreamKill.ARM64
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
  ((((s.setMem (pending s q)).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)).writeReg64 .lr (b+172)).setPC (b-272)
def result (b : Word) (s : State) (q : Request) := StreamFree.ARM64.result (b-272) (nested b s q) q.free
def localBytes (s : State) := Contains (frame s) 16
def owned (s : State) (q : Request) (a : Word) :=
  localBytes s a ∨ Contains (actions s) q.failure.extent a ∨
  Contains (ptr s) q.reset.heap.extent a ∨ Contains (frame s-80) 80 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 180 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 96 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 16 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  fields : Inputs s.mem.read64 (ptr s) (arg s) (actions s) q
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 45, s.readReg64 .lr ≠ base+word (4*i.val)
  actionSpan : (actions s).toNat + q.failure.extent ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 176 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.reset.heap.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) q.reset.heap.extent a → ¬Contains (actions s) q.failure.extent a
  stackApart : ∀ a, localBytes s a ∨ Contains (frame s-80) 80 a →
    ¬Contains (ptr s) q.reset.heap.extent a ∧ ¬Contains (actions s) q.failure.extent a
  separate : ∀ a, owned s q a → ¬Contains base 180 a ∧
    ¬Contains (arg s) 176 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  fieldApart : ∀ a, localBytes s a →
    ∀ p, p = arg s ∨ p = arg s+160 ∨ p = arg s+168 ∨ p = ptr s+slot q+24 ∨ p = ptr s+slot q+32 ∨
      p = ptr s+slot q+352 ∨ p = ptr s+slot q+48 ∨ p = actions s ∨ p = actions s+8 ∨ p = actions s+16 →
      ¬Contains p 8 a
  slotR : s.mem.canRead (arg s) 8 = true
  flagsR : s.mem.canRead (ptr s+slot q+24) 8 = true
  kindR : s.mem.canRead (ptr s+slot q+32) 8 = true
  sizeR : s.mem.canRead (actions s) 8 = true
  offsetR : s.mem.canRead (actions s+8) 8 = true
  countR : s.mem.canRead (actions s+16) 8 = true
  handleR : s.mem.canRead (arg s+160) 8 = true
  targetR : s.mem.canRead (ptr s+slot q+352) 8 = true
  tagR : s.mem.canRead (ptr s+slot q+48) 8 = true
  reasonR : s.mem.canRead (arg s+168) 8 = true
  reasonW : ¬room q < 32 → s.mem.canWrite (actions s+cursor q+24) 8 = true
  countW : ¬room q < 24 → s.mem.canWrite (actions s+16) 8 = true
  sizeW : ¬room q < 24 → s.mem.canWrite (actions s+cursor q) 8 = true
  kindW : ¬room q < 24 → s.mem.canWrite (actions s+cursor q+8) 8 = true
  valueW : ¬room q < 24 → s.mem.canWrite (actions s+cursor q+16) 8 = true
  freeEntry : ∀ u : State, u.pc = base-272 → u.status = .Running →
    ptr u = ptr s → arg u = arg s → u.sp = frame s → u.readReg64 .x29 = frame s →
    u.readReg64 .lr = base+172 → u.mem = pending s q → StreamFree.ARM64.CallBoundary (base-272) u q.free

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
  | step {s t : State} {es : List Observation} (i : Fin 45)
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

def path (q : Request) : List (Fin 45) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13] ++
    (if q.kind = 3 then
      [14] ++ (if flags q &&& 128 = 0 then [] else
        [15,16,17,18] ++ (if flags q &&& 80 = 80 then [] else
        [19,20] ++ (if room q < 24 then [] else [21,22,23,24,37,38,39,40,41])))
    else
      [25] ++ (if q.kind = 0 then
        [26] ++ (if flags q &&& 1 = 0 then [] else
          [27,28,29] ++ (if q.target = 3 then
            [30,31] ++ (if room q < 32 then [] else [32,33,34,35,36,37,38,39,40,41])
          else []))
      else [])) ++ [42]

def event (b : Word) (s : State) (q : Request) (i : Fin 45) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.read (arg s) 8]
    | 4 => [.read (ptr s+slot q+24) 8]
    | 5 => [.read (ptr s+slot q+32) 8]
    | 6 => [.read (actions s) 8]
    | 7 => [.read (actions s+8) 8]
    | 8 => [.read (actions s+16) 8]
    | 21 => [.read (arg s+160) 8]
    | 27 => [.read (ptr s+slot q+352) 8]
    | 32 => [.read (ptr s+slot q+48) 8]
    | 33 => [.read (arg s+168) 8]
    | 34 => [.write (actions s+cursor q+24) 8]
    | 38 => [.write (actions s+16) 8]
    | 39 => [.write (actions s+cursor q) 8]
    | 40 => [.write (actions s+cursor q+8) 8]
    | 41 => [.write (actions s+cursor q+16) 8]
    | _ => []
  (b+word (4*i.val),data)
def entry (b : Word) (s : State) (q : Request) := (path q).map (event b s q)
def exitPath (b : Word) (s : State) : List Observation :=
  [(b+172,[.read (frame s) 8,.read (frame s+8) 8]),(b+176,[])]
def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (entry b s q) u ∧ StreamFree.ARM64.CallBoundary (b-272) u q.free ∧
    StreamFree.ARM64.Run (b-272) u v q.free ∧
    Segment b v (exitPath b s) t

end Libp2p.StreamKill.ARM64
