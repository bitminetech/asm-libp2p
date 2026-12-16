import Requirements.AllocSlotARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.StreamNewARM64
import Requirements.StreamNew

namespace Libp2p.StreamNew.ARM64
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
  scratch s a ∨ Contains (ptr s) q.extent a ∨ Contains (out s) 8 a

def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def inputs (s : State) := ((pair s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def saved (s : State) := (inputs s).write64 (frame s+32) (out s)

def fields (s : State) (q : Request) :=
  ((saved s).write64 (frame s+40) (word q.table.offset)).write64 (frame s+48) (word q.table.heads.length)
def prepared (s : State) (q : Request) := (fields s q).write64 (frame s+56) 368

def probe (b : Word) (s : State) (q : Request) :=
  let t := ((s.setMem (prepared s q)).writeReg64 .sp (frame s)).writeReg64 .x29 (frame s)
  let t := t.writeReg64 .x5 ((q.count >>> 8) - 1)
  let t := ((t.writeReg64 .x1 (ptr s)).writeReg64 .x3 (word q.table.offset)).writeReg64 .x4 (word q.table.heads.length)
  (((t.writeReg64 .x3 368).writeReg64 .x0 (frame s+40)).writeReg64 .lr (b+72)).setPC (b-30784)

def reserve (s : State) (q : Request) := AllocSlot.reference Memory.write64 (ptr s) (out s) q.table
def checked (s : State) (q : Request) := reserve s q (prepared s q)
def result (s : State) (q : Request) :=
  reference Memory.write64 (ptr s) (out s) q (prepared s q)

structure CallBoundary (b : Word) (s : State) (q : Request) : Prop where
  code : HasImage b s.mem
  extent : 30784 ≤ b.toNat ∧ b.toNat + 272 ≤ 2^64
  start : s.pc = b
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read64 (ptr s) (arg s) q
  stackAlignment : s.sp.toNat % 16 = 0
  stackSpace : 80 ≤ s.sp.toNat
  stack : ∀ i, i+8 ≤ 80 → s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 68, s.readReg64 .lr ≠ b+word (4 * i.val)
  eventSpan : (arg s).toNat + 24 ≤ 2^64
  stateSpan : (ptr s).toNat + q.extent ≤ 2^64
  actionSpan : (out s).toNat + 8 ≤ 2^64
  align : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains b 272 a ∧ ¬Contains (arg s) 24 a ∧
    ¬Contains (s.readReg64 .lr) 4 a
  buffers : ∀ a, Contains (ptr s) q.extent a → ¬Contains (out s) 8 a
  stackApart : ∀ a, scratch s a → ¬Contains (ptr s) q.extent a ∧ ¬Contains (out s) 8 a
  stateRights : ∀ i, i+8 ≤ q.extent → s.mem.canRead (ptr s+word i) 8 = true ∧
    s.mem.canWrite (ptr s+word i) 8 = true
  localR : s.mem.canRead (arg s+16) 8 = true
  flagsR : s.mem.canRead (arg s) 8 = true
  timeR : s.mem.canRead (arg s+8) 8 = true
  resultRights : s.mem.canRead (out s) 8 = true ∧ s.mem.canWrite (out s) 8 = true
  slotEntry : AllocSlot.ARM64.CallBoundary (b-30784) (probe b s q) q.table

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
  | step {s t : State} {es : List Observation} (i : Fin 68)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 68) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8,.write (frame s+24) 8]
    | 3 => [.write (frame s+32) 8]
    | 4 => [.read (arg s) 8]
    | 6 => [.read (ptr s+conn q+1528) 8]
    | 10 => [.read (ptr s+1312) 8]
    | 11 => [.read (ptr s+1320) 8]
    | 13 => [.write (frame s+40) 8,.write (frame s+48) 8]
    | 15 => [.write (frame s+56) 8]
    | 18 => [.read (frame s+32) 8]
    | 19 => [.read (out s) 8]
    | 21 => [.read (frame s+16) 8,.read (frame s+24) 8]
    | 23 => [.read (arg s) 8]
    | 25 => [.read (ptr s+1296) 8]
    | 32 => [.write (ptr s+slot q+8) 8]
    | 33 => [.read (arg s+8) 8]
    | 34 => [.write (ptr s+slot q+16) 8]
    | 35 => [.read (arg s+16) 8]
    | 36 => [.write (ptr s+slot q+24) 8]
    | 37 => [.read (ptr s+conn q+16) 8]
    | 38 => [.write (ptr s+slot q+56) 8]
    | 40 => [.write (ptr s+slot q+64) 8]
    | 41 => [.write (ptr s+slot q+72) 8]
    | 43 => [.write (ptr s+slot q+88) 8]
    | 44 => [.write (ptr s+slot q+96) 8]
    | 45 => [.write (ptr s+slot q+120) 8]
    | 46 => [.read (ptr s+conn q+1520) 8]
    | 47 => [.write (ptr s+slot q+112) 8]
    | 48 => [.read (frame s+40) 8]
    | 55 => [.write (ptr s+conn q+1520) 8]
    | 56 => [.read (ptr s+conn q+1528) 8]
    | 58 => [.write (ptr s+conn q+1528) 8]
    | 64 => [.write (ptr s+previous q+120) 8]
    | 66 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 68) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]
def selectPath : List (Fin 68) := [18,19,20]
def publishPath : List (Fin 68) := [21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60]
def backPath : List (Fin 68) := [61,62,63,64]
def exitPath : List (Fin 68) := [65,66,67]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 68)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ x y z v, Part b s q startPath s (probe b s q) ∧
    AllocSlot.ARM64.Run (b-30784) (probe b s q) x q.table ∧
    Part b s q selectPath x y ∧
    (if slot q = 0 then y = z else Part b s q publishPath y z) ∧
    (if slot q = 0 ∨ q.head = -1 then z = v else Part b s q backPath z v) ∧
    Part b s q exitPath v t

end Libp2p.StreamNew.ARM64
