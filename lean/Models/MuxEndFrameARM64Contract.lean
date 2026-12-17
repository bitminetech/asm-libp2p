import Requirements.StreamRemoteFinARM64Equal
import Requirements.StreamKillARM64Equal
import Models.MuxEndFrameARM64
import Models.HeapFreeARM64Path
import Requirements.MuxEndFrame
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.MuxEndFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev actions (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 16
def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def pending (s : State) (q : Request) := detach Memory.write64 (ptr s) q (pair s)
def nested (b : Word) (s : State) (q : Request) :=
  ((((s.setMem (pending s q)).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)).writeReg64 .lr (b+76)).setPC (b-3984)
def result (b : Word) (s : State) (q : Request) :=
  if matched q then StreamKill.ARM64.result (b-3984) (nested b s q) q.kill else
  if finish q then StreamRemoteFin.reference Memory.write64 (slot (ptr s) q) (actions s) q.fin (pending s q)
  else pending s q
def localBytes (s : State) := Contains (frame s) 16
def owned (s : State) (q : Request) (a : Word) :=
  localBytes s a ∨ Contains (actions s) q.kill.failure.extent a ∨
  Contains (ptr s) q.extent a ∨ Contains (frame s-96) 96 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 88 ≤ 2^64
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
  returnOutside : ∀ i : Fin 22, s.readReg64 .lr ≠ base+word (4*i.val)
  actionSpan : (actions s).toNat + q.kill.failure.extent ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  requestSpan : (arg s).toNat + 192 ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) q.extent a → ¬Contains (actions s) q.kill.failure.extent a
  stackApart : ∀ a, localBytes s a ∨ Contains (frame s-96) 96 a →
    ¬Contains (ptr s) q.extent a ∧ ¬Contains (actions s) q.kill.failure.extent a
  separate : ∀ a, owned s q a → ¬Contains base 88 a ∧
    ¬Contains (arg s) 192 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  fieldApart : ∀ a, localBytes s a ∨ Contains (conn (ptr s) q+1464) 8 a →
    ∀ p, p = arg s+176 ∨ p = arg s+184 ∨ p = conn (ptr s) q+1480 ∨ p = arg s →
      ¬Contains p 8 a
  r0 : s.mem.canRead (arg s+176) 8 = true
  w0 : s.mem.canWrite (conn (ptr s) q+1464) 8 = true
  r1 : s.mem.canRead (arg s+184) 8 = true
  r2 : q.live ≠ 0 → s.mem.canRead (conn (ptr s) q+1480) 8 = true
  r3 : finish q → s.mem.canRead (arg s) 8 = true
  finEntry : finish q → ∀ u : State, u.pc = base-71024 → u.status = .Running →
    ptr u = slot (ptr s) q → arg u = actions s → actions u = arg s+160 → u.sp = frame s →
    u.readReg64 .x29 = frame s → u.readReg64 .lr = base+68 → u.mem = pending s q →
    StreamRemoteFin.ARM64.CallBoundary (base-71024) u q.fin
  childEntry : matched q → ∀ u : State, u.pc = base-3984 → u.status = .Running →
    ptr u = ptr s → arg u = arg s → actions u = actions s → u.sp = frame s → u.readReg64 .x29 = frame s →
    u.readReg64 .lr = base+76 → u.mem = pending s q → StreamKill.ARM64.CallBoundary (base-3984) u q.kill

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
  | step {s t : State} {es : List Observation} (i : Fin 22)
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

def path (q : Request) : List (Fin 22) :=
  [0,1,2,3,4,5,6,7] ++
    (if q.live = 0 then [] else [8,9] ++
      (if q.flags &&& 8 ≠ 0 then [18] else [10] ++
        (if q.flags &&& 4 = 0 then [] else [11,12,13,14,15,16])))

def event (b : Word) (s : State) (q : Request) (i : Fin 22) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.read (arg s+176) 8]
    | 5 => [.write (conn (ptr s) q+1464) 8]
    | 6 => [.read (arg s+184) 8]
    | 8 => [.read (conn (ptr s) q+1480) 8]
    | 11 => [.read (arg s) 8]
    | _ => []
  (b+word (4*i.val),data)
def entry (b : Word) (s : State) (q : Request) := (path q).map (event b s q)
def exitPath (b : Word) (s : State) : List Observation :=
  [(b+76,[]),(b+80,[.read (frame s) 8,.read (frame s+8) 8]),(b+84,[])]
def resume (b : Word) (q : Request) : List Observation :=
  if finish q then [(b+68,[])] else []
def Run (b : Word) (s t : State) (q : Request) :=
  ∃ u v, Segment b s (entry b s q) u ∧
    (if matched q then StreamKill.ARM64.CallBoundary (b-3984) u q.kill ∧
    StreamKill.ARM64.Run (b-3984) u v q.kill else
    if finish q then StreamRemoteFin.ARM64.CallBoundary (b-71024) u q.fin ∧
    StreamRemoteFin.ARM64.Run (b-71024) u v q.fin else u = v) ∧
    Segment b v (resume b q ++ exitPath b s) t

end Libp2p.MuxEndFrame.ARM64
