import Requirements.ConnNewARM64Equal
import Requirements.ConnFreeARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.OnAcceptedARM64
import Requirements.OnAccepted

namespace Libp2p.OnAccepted.ARM64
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
  | step {s t : State} {es : List Observation} (i : Fin 59)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 59) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8,.write (frame s+16+8) 8]
    | 3 => [.write (frame s+32) 8]
    | 4 => [.read (clock s) 8]
    | 5 => [.write (frame s+40) 8,.write (frame s+40+8) 8]
    | 9 => [.read (frame s+16) 8,.read (frame s+16+8) 8]
    | 10 => [.read (frame s+32) 8]
    | 11 => [.read (frame s+56) 8]
    | 12 => [.read (out s+16) 8]
    | 14 => [.read (out s) 8]
    | 17 => [.read (arg s+16) 8]
    | 23 => [.write (cursor (out s) q) 8,.write (cursor (out s) q+8) 8]
    | 24 => [.write (cursor (out s) q+16) 8]
    | 26 => [.write (out s+16) 8]
    | 29 => [.read (arg s+24) 8,.read (arg s+24+8) 8]
    | 30 => [.write (row (ptr s) q+32) 8,.write (row (ptr s) q+32+8) 8]
    | 31 => [.read (arg s+40) 8,.read (arg s+40+8) 8]
    | 32 => [.write (row (ptr s) q+48) 8,.write (row (ptr s) q+48+8) 8]
    | 33 => [.read (row (ptr s) q) 8]
    | 36 => [.write (row (ptr s) q) 8]
    | 39 => [.read (ptr s+1296) 8]
    | 49 => [.write (cursor (out s) q) 8,.write (cursor (out s) q+8) 8]
    | 50 => [.write (cursor (out s) q+16) 8,.write (cursor (out s) q+16+8) 8]
    | 52 => [.write (out s+16) 8]
    | 57 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 59) := [0,1,2,3,4,5,6,7,8]
def resumePath : List (Fin 59) := [9,10,11,12,13,14,15,16,17,18]
def smallPath : List (Fin 59) := [19,20]
def refusePath : List (Fin 59) := [21,22,23,24,25,26,27]
def copyPath : List (Fin 59) := [28,29,30,31,32,33,34,35,36,37,38]
def adoptPath : List (Fin 59) := [39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]
def undoPath : List (Fin 59) := [54,55]
def exitPath : List (Fin 59) := [56,57,58]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 59)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.OnAccepted.ARM64
