import Requirements.AllocSlotARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.ConnNewARM64
import Requirements.ConnNew

namespace Libp2p.ConnNew.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 80
def localBytes (s : State) := Contains (frame s) 80
def scratch (s : State) := localBytes s
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.heap.extent a ∨ Contains (out s) 8 a

def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def inputs (s : State) := ((pair s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def saved (s : State) := (inputs s).write64 (frame s+32) (out s)

def fields (s : State) (q : Request) :=
  ((saved s).write64 (frame s+40) (word q.table.offset)).write64 (frame s+48) (word q.table.heads.length)
def prepared (s : State) (q : Request) := (fields s q).write64 (frame s+56) 1680

def probe (b : Word) (s : State) (q : Request) :=
  let t := ((s.setMem (prepared s q)).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
  let t := ((t.writeReg64 .x1 (ptr s)).writeReg64 .x3 (word q.table.offset)).writeReg64 .x4 (word q.table.heads.length)
  (((t.writeReg64 .x3 1680).writeReg64 .x0 (frame s+40)).writeReg64 .lr (b+48)).setPC (b-95472)

def reserve (s : State) (q : Request) := AllocSlot.reference Memory.write64 (ptr s) (out s) q.table
def checked (s : State) (q : Request) := reserve s q (prepared s q)
def buffer (s : State) (q : Request) (m : Memory) :=
  HeapAlloc.expected Memory.write64 (ptr s) (frame s+72) q.heap (m.write64 (frame s+64) 65552)
def result (s : State) (q : Request) :=
  reference Memory.write64 (reserve s q) (buffer s q) (ptr s) (out s) q (prepared s q)
def HeapArgs (b : Word) (s t : State) (q : Request) :=
  t.pc = b-256 ∧ t.status = .Running ∧ ptr t = ptr s ∧ arg t = frame s+64 ∧ out t = frame s+72 ∧
  t.sp = frame s ∧ t.readReg64 .x29 = frame s ∧ t.readReg64 .lr = b+100 ∧
  t.mem = (checked s q).write64 (frame s+64) 65552

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 95472 ≤ b.toNat ∧ b.toNat + 220 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 80 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 55, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 16 ≤ 2^64
  stateSpan : (ptr s).toNat + q.heap.extent ≤ 2^64
  actionSpan : (out s).toNat + 8 ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 220 a ∧ ¬Contains (arg s) 16 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  buffers : ∀ a, Contains (ptr s) q.heap.extent a → ¬Contains (out s) 8 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.heap.extent a ∧ ¬Contains (out s) 8 a
  stateRights : ∀ i, i+8 ≤ q.heap.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  flagsR : s.mem.canRead (arg s) 8 = true
  timeR : s.mem.canRead (arg s+8) 8 = true
  resultRights : s.mem.canRead (out s) 8 = true ∧ s.mem.canWrite (out s) 8 = true
  slotEntry : AllocSlot.ARM64.CallBoundary (b-95472) (probe b s q) q.table
  heapEntry : needsHeap q → ∀ u, HeapArgs b s u q → HeapAlloc.ARM64.CallBoundary (b-256) u q.heap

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
  | step {s t : State} {es : List Observation} (i : Fin 55)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 55) : Observation :=
  let f := frame s
  let row := ptr s + slot q
  let data : List Access := match i.val with
    | 0 => [.write f 8,.write (f+8) 8]
    | 2 => [.write (f+16) 8,.write (f+24) 8]
    | 3 => [.write (f+32) 8]
    | 5 => [.read (ptr s+1296) 8]
    | 6 => [.read (ptr s+1304) 8]
    | 7 => [.write (f+40) 8,.write (f+48) 8]
    | 9 => [.write (f+56) 8]
    | 12 | 26 => [.read (f+32) 8]
    | 13 | 27 => [.read (out s) 8]
    | 15 | 25 => [.read (f+16) 8,.read (f+24) 8]
    | 16 => [.read (arg s) 8]
    | 21 => [.write (f+64) 8]
    | 28 => [.read (f+72) 8]
    | 31 => [.read row 8]
    | 33 => [.write row 8]
    | 34 => [.write (out s) 8]
    | 37 => [.write (row+128) 8]
    | 39 => [.read (arg s) 8,.read (arg s+8) 8]
    | 40 => [.write (row+8) 8]
    | 42 => [.write (row+16) 8]
    | 43 => [.write (row+1520) 8]
    | 44 => [.write (row+1464) 8]
    | 45 => [.write (row+1544) 8]
    | 46 => [.read (ptr s+704) 8]
    | 48 => [.write (row+64) 8]
    | 49 => [.read (ptr s+1584) 8]
    | 51 => [.write (ptr s+1584) 8]
    | 53 => [.read f 8,.read (f+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 55) := [0,1,2,3,4,5,6,7,8,9,10,11]
def selectPath (q : Request) : List (Fin 55) :=
  if slot q = 0 then [12,13,14] else [12,13,14,15,16,17,18]
def heapPath : List (Fin 55) := [19,20,21,22,23,24]
def receivePath (q : Request) : List (Fin 55) :=
  if rx q = 0 then [25,26,27,28,29,30,31,32,33,34,35] else [25,26,27,28,29,36,37]
def publishPath : List (Fin 55) := [38,39,40,41,42,43,44,45,46,47,48,49,50,51]
def exitPath : List (Fin 55) := [52,53,54]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 55)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

def heapState (s : State) := (s.writeReg64 .x1 (frame s+64)).writeReg64 .x2 (frame s+72)
def heapTrace (b : Word) (s : State) (q : Request) :=
  HeapAlloc.ARM64.events (b-256) (heapState s) q.heap

open scoped Classical in
def HeapRun (b : Word) (s : State) (q : Request) (u v : State) :=
  if needsHeap q then ∃ x y, Part b s q heapPath u x ∧
    HeapAlloc.ARM64.CallBoundary (b-256) x q.heap ∧
    HeapAlloc.ARM64.events (b-256) x q.heap = heapTrace b s q ∧
    HeapAlloc.ARM64.Run (b-256) x y q.heap ∧ Part b s q (receivePath q) y v
  else u = v

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ x y z v, Part b s q startPath s (probe b s q) ∧
    AllocSlot.ARM64.Run (b-95472) (probe b s q) x q.table ∧
    Part b s q (selectPath q) x y ∧ HeapRun b s q y z ∧
    (if offset q = 0 then z = v else Part b s q publishPath z v) ∧ Part b s q exitPath v t

end Libp2p.ConnNew.ARM64
