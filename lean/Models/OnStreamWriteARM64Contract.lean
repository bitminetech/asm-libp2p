import Requirements.AppStreamARM64Equal
import Requirements.StreamQueueARM64Equal
import Requirements.StreamAbortARM64Equal
import Models.OnStreamWriteARM64
import Requirements.OnStreamWrite

namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

local instance : AppStream.ARM64.Placement := AppStream.ARM64.fixedPlacement
local instance : Stream.ARM64.Placement := AppStream.ARM64.fixedStream

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev actions (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 80
def localBytes (s : State) := Contains (frame s) 80
def scratch (s : State) (a : Word) := localBytes s a ∨ Contains (frame s-96) 96 a
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.row.extent a ∨ Contains (actions s) q.abort.failure.extent a

def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def inputs (s : State) := ((pair s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def saved (s : State) := (inputs s).write64 (frame s+32) (actions s)

def child (s : State) (m : Memory) (pc lr x y : Word) :=
  (((((((s.setMem m).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)).writeReg64 .x1 x).writeReg64 .x2 y).writeReg64 .lr lr).setPC pc)

def probe (b : Word) (s : State) :=
  child s (saved s) (b-80) (b+28) (arg s+16) (frame s+56)
def checked (b : Word) (s : State) (q : Request) :=
  AppStream.ARM64.finalMemory (b-80) (probe b s) q.row.streams
def marked (b : Word) (s : State) (q : Request) :=
  (checked b s q).write64 (frame s+64) q.row.handle
def prepared (s : State) (q : Request) (m : Memory) :=
  (m.write64 (frame s+40) 0).write64 (frame s+48) (count q)
def enqueue (b : Word) (s : State) (q : Request) (m : Memory) :=
  StreamQueue.ARM64.result (b+64496)
    (child s (prepared s q m) (b+64496) (b+108) (frame s+40) (arg s+32)) q.queue
def abort (b : Word) (s : State) (q : Request) (m : Memory) :=
  StreamAbort.ARM64.result (b-2208)
    (child s (m.write64 (frame s+72) 4) (b-2208) (b+136) (frame s+56) (actions s)) q.abort
def beforeAbort (b : Word) (s : State) (q : Request) :=
  if limit q < total q then marked b s q else enqueue b s q (marked b s q)
def result (b : Word) (s : State) (q : Request) :=
  reference (enqueue b s q) (abort b s q) q
    (if route q = .ignore then checked b s q else marked b s q)

def ChildArgs (s t : State) (m : Memory) (pc lr x y : Word) :=
  t.pc = pc ∧ t.status = .Running ∧ ptr t = ptr s ∧ arg t = x ∧ actions t = y ∧
  t.sp = frame s ∧ t.readReg64 .x29 = frame s ∧ t.readReg64 .lr = lr ∧ t.mem = m

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 2208 ≤ b.toNat ∧ b.toNat + 64648 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 176 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 37, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + (32 + q.queue.count) ≤ 2^64
  stateSpan : (ptr s).toNat + q.row.extent ≤ 2^64
  actionSpan : (actions s).toNat + q.abort.failure.extent ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (actions s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 148 a ∧ ¬Contains (arg s) (32+q.queue.count) a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  buffers : ∀ a, Contains (ptr s) q.row.extent a → ¬Contains (actions s) q.abort.failure.extent a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.row.extent a ∧ ¬Contains (actions s) q.abort.failure.extent a
  stateWords : ∀ i, i+8 ≤ q.row.extent → s.mem.read64 (ptr s+word i) = q.row.read i
  handleR : s.mem.canRead (arg s+16) 8 = true
  countR : s.mem.canRead (arg s+24) 8 = true
  limitR : s.mem.canRead (ptr s+720) 8 = true
  flagsR : selected q ≠ 0 → s.mem.canRead (ptr s+word (selected q)+24) 8 = true
  pendingR : Active q → s.mem.canRead (ptr s+word (selected q)+104) 8 = true
  lookupEntry : AppStream.ARM64.Entry (b-80) (probe b s) q.row.extent q.row.streams
  enqueueEntry : Active q → Fits q → ∀ u,
    ChildArgs s u (prepared s q (marked b s q)) (b+64496) (b+108) (frame s+40) (arg s+32) →
    StreamQueue.ARM64.CallBoundary (b+64496) u q.queue
  queueWrites : Active q → Fits q → ∀ a, StreamQueue.Writes (ptr s) (frame s+40) q.queue a →
    Contains (ptr s) q.row.extent a ∨ Contains (frame s+40) 8 a
  abortEntry : Reject q → ∀ u,
    ChildArgs s u ((beforeAbort b s q).write64 (frame s+72) 4) (b-2208) (b+136) (frame s+56) (actions s) →
    StreamAbort.ARM64.CallBoundary (b-2208) u q.abort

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
  | step {s t : State} {es : List Observation} (i : Fin 37)
      (pc : s.pc = b + BitVec.ofNat 64 (4 * i.val))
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


def event (b : Word) (s : State) (q : Request) (i : Fin 37) : Observation :=
  let f := frame s
  let slot := ptr s + word (selected q)
  let data : List Access := match i.val with
    | 0 => [.write f 8,.write (f+8) 8]
    | 2 => [.write (f+16) 8,.write (f+24) 8]
    | 3 => [.write (f+32) 8]
    | 7 => [.read (f+56) 8]
    | 9 => [.read (f+16) 8,.read (f+24) 8]
    | 11 => [.read (slot+24) 8]
    | 15 => [.read (arg s+16) 8]
    | 16 => [.write (f+64) 8]
    | 17 => [.read (arg s+24) 8]
    | 18 => [.read (slot+104) 8]
    | 20 => [.read (ptr s+720) 8]
    | 23 => [.write (f+40) 8,.write (f+48) 8]
    | 29 => [.write (f+72) 8]
    | 30 => [.read (f+16) 8]
    | 32 => [.read (f+32) 8]
    | 35 => [.read f 8,.read (f+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 37) := [0,1,2,3,4,5,6]
def selectPath (q : Request) : List (Fin 37) :=
  if selected q = 0 then [7,8] else if inactive q ≠ 0 then [7,8,9,10,11,12,13,14]
  else [7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]
def queuePath : List (Fin 37) := [23,24,25,26]
def abortPath : List (Fin 37) := [28,29,30,31,32,33]
def exitPath : List (Fin 37) := [34,35,36]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 37)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

def queueState (b : Word) (s : State) (q : Request) :=
  child s (prepared s q (marked b s q)) (b+64496) (b+108) (frame s+40) (arg s+32)

def abortState (b : Word) (s : State) (q : Request) :=
  child s ((beforeAbort b s q).write64 (frame s+72) 4)
    (b-2208) (b+136) (frame s+56) (actions s)

def queueTrace (b : Word) (s : State) (q : Request) :=
  StreamQueue.ARM64.events (b+64496) (queueState b s q) q.queue

def abortTrace (b : Word) (s : State) (q : Request) :=
  StreamAbort.ARM64.events (b-2208) (abortState b s q) q.abort

open scoped Classical in
def QueueRun (b : Word) (s : State) (q : Request) (u v : State) :=
  if Active q ∧ Fits q then ∃ x y, Part b s q queuePath u x ∧
    StreamQueue.ARM64.CallBoundary (b+64496) x q.queue ∧
    StreamQueue.ARM64.events (b+64496) x q.queue = queueTrace b s q ∧
    StreamQueue.ARM64.Run (b+64496) x y q.queue ∧ Part b s q [27] y v
  else u = v

open scoped Classical in
def AbortRun (b : Word) (s : State) (q : Request) (u v : State) :=
  if Reject q then ∃ x, Part b s q abortPath u x ∧
    StreamAbort.ARM64.CallBoundary (b-2208) x q.abort ∧
    StreamAbort.ARM64.events (b-2208) x q.abort = abortTrace b s q ∧
    StreamAbort.ARM64.Run (b-2208) x v q.abort
  else u = v

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ x y z v, Part b s q startPath s (probe b s) ∧
    AppStream.ARM64.Run (b-80) (probe b s) q.row.streams x ∧
    Part b s q (selectPath q) x y ∧ QueueRun b s q y z ∧ AbortRun b s q z v ∧ Part b s q exitPath v t

end Libp2p.OnStreamWrite.ARM64
