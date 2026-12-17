import Requirements.ConnNewARM64Equal
import Requirements.ConnFreeARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.OnDialARM64
import Requirements.OnDial

namespace Libp2p.OnDial.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
abbrev clock (s : State) := s.readReg64 .x3
def frame (s : State) := s.sp - 80
def localBytes (s : State) := Contains (frame s) 80
def scratch (s : State) (a : Word) := localBytes s a ∨ Contains (frame s-80) 80 a
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.allocation.heap.extent a ∨ Contains (out s) q.size a

def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def saved (s : State) := ((pair s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)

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
  | step {s t : State} {es : List Observation} (i : Fin 81)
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


def eventAt (b : Word) (s : State) (q : Request) (index : Nat) (i : Fin 81) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8,.write (frame s+16+8) 8]
    | 3 => [.write (frame s+32) 8]
    | 4 => [.read (clock s) 8]
    | 5 => [.read (arg s+112) 8]
    | 8 => [.write (frame s+40) 8,.write (frame s+40+8) 8]
    | 12 => [.read (frame s+16) 8,.read (frame s+16+8) 8]
    | 13 => [.read (frame s+32) 8]
    | 14 => [.read (frame s+56) 8]
    | 15 => [.read (out s+16) 8]
    | 17 => [.read (out s) 8]
    | 20 => [.read (arg s+16) 8]
    | 26 => [.write (cursor (out s) q) 8,.write (cursor (out s) q+8) 8]
    | 28 => [.write (cursor (out s) q+16) 8,.write (cursor (out s) q+16+8) 8]
    | 30 => [.write (out s+16) 8]
    | 33 => [.write (row (ptr s) q+24) 8]
    | 34 => [.read (arg s+24) 8,.read (arg s+24+8) 8]
    | 35 => [.write (row (ptr s) q+32) 8,.write (row (ptr s) q+32+8) 8]
    | 36 => [.read (arg s+40) 8,.read (arg s+40+8) 8]
    | 37 => [.write (row (ptr s) q+48) 8,.write (row (ptr s) q+48+8) 8]
    | 38 => [.read (arg s+56) 8]
    | 39 => [.write (row (ptr s) q+72) 8]
    | 44 => [.read (arg s+64+word index) 1]
    | 45 => [.write (row (ptr s) q+80+word index) 1]
    | 47 => [.read (arg s+112) 8]
    | 50 => [.write (row (ptr s) q+8) 8]
    | 51 => [.read (arg s+120) 8]
    | 52 => [.write (row (ptr s) q+1672) 8]
    | 54 => [.read (row (ptr s) q) 8]
    | 57 => [.read (ptr s+1296) 8]
    | 67 => [.write (cursor (out s) q) 8,.write (cursor (out s) q+8) 8]
    | 68 => [.write (cursor (out s) q+16) 8]
    | 69 => [.read (arg s+24) 8,.read (arg s+24+8) 8]
    | 70 => [.write (cursor (out s) q+24) 8,.write (cursor (out s) q+24+8) 8]
    | 71 => [.read (arg s+40) 8,.read (arg s+40+8) 8]
    | 72 => [.write (cursor (out s) q+40) 8,.write (cursor (out s) q+40+8) 8]
    | 74 => [.write (out s+16) 8]
    | 79 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 81) := [0,1,2,3,4,5,6,7,8,9,10,11]
def resumePath : List (Fin 81) := [12,13,14,15,16,17,18,19,20,21]
def smallPath : List (Fin 81) := [22,23]
def failurePath : List (Fin 81) := [24,25,26,27,28,29,30,31]
def copyPath : List (Fin 81) := [32,33,34,35,36,37,38,39,40,41]
def loopPath : List (Fin 81) := [42,43,44,45,46]
def checkPath : List (Fin 81) := [47,48]
def quicPath : List (Fin 81) := [49,50,51,52,53]
def tcpPath : List (Fin 81) := [54,55,56]
def dialPath : List (Fin 81) := [57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75]
def undoPath : List (Fin 81) := [76,77]
def exitPath : List (Fin 81) := [78,79,80]

def AtIndex (index : Nat) (b : Word) (s : State) (q : Request) (is : List (Fin 81)) (u v : State) :=
  Segment b u (is.map (eventAt b s q index)) v

abbrev event (b : Word) (s : State) (q : Request) := eventAt b s q 0
abbrev Part := AtIndex 0

end Libp2p.OnDial.ARM64
