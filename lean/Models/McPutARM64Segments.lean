import Requirements.IdxAddARM64Equal
import Requirements.McDropTailARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.McPutARM64
import Requirements.McPut

namespace Libp2p.McPut.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def scratch (s : State) (a : Word) := localBytes s a
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.extent a ∨ Contains (frame s-32) 32 a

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
  | step {s t : State} {es : List Observation} (i : Fin 60)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 60) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8]
    | 3 => [.write (frame s+24) 8]
    | 4 => [.read (ptr s+1552) 8]
    | 5 => [.read (ptr s+1400) 8]
    | 10 => [.read (frame s+16) 8]
    | 11 => [.read (frame s+24) 8]
    | 12 => [.read (arg s) 8]
    | 16 => [.read (frame s+16) 8]
    | 17 => [.read (frame s+24) 8]
    | 18 => [.read (arg s+24) 8]
    | 19 => [.read (arg s+64) 8]
    | 21 => [.read (arg s+72) 8]
    | 22 => [.write (row (ptr s) q) 8]
    | 23 => [.read (arg s+80) 8]
    | 24 => [.write (row (ptr s) q+8) 8]
    | 25 => [.read (arg s+88) 8]
    | 26 => [.write (row (ptr s) q+16) 8]
    | 27 => [.read (arg s+96) 8]
    | 28 => [.write (row (ptr s) q+24) 8]
    | 29 => [.read (arg s+104) 8]
    | 30 => [.write (row (ptr s) q+32) 8]
    | 31 => [.read (arg s+112) 8]
    | 32 => [.write (row (ptr s) q+40) 8]
    | 33 => [.read (arg s+120) 8]
    | 34 => [.write (row (ptr s) q+48) 8]
    | 35 => [.read (arg s+128) 8]
    | 36 => [.write (row (ptr s) q+56) 8]
    | 37 => [.read (arg s+136) 8]
    | 38 => [.write (row (ptr s) q+64) 8]
    | 40 => [.write (row (ptr s) q+72) 8]
    | 41 => [.read (arg s+56) 8]
    | 44 => [.write (cursor (ptr s) q 0) 8]
    | 48 => [.read (ptr s+1400) 8]
    | 53 => [.write (ptr s+1544) 8]
    | 54 => [.read (ptr s+1552) 8]
    | 56 => [.write (ptr s+1552) 8]
    | 58 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 60) := [0,1,2,3,4,5,6,7]
def dropPath : List (Fin 60) := [8,9]
def indexPath : List (Fin 60) := [10,11,12,13,14,15]
def reloadPath : List (Fin 60) := [16,17,18,19,20]
def fillPath : List (Fin 60) := [21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43]
def loopPath : List (Fin 60) := [44,45,46,47]
def testPath : List (Fin 60) := [48,49,50,51]
def wrapPath : List (Fin 60) := [52]
def exitPath : List (Fin 60) := [53,54,55,56,57,58,59]

def loopTrace (b : Word) (s : State) (q : Request) (n : Nat) : List Observation :=
  (b+word 176,[.write (cursor (ptr s) q n) 8]) :: [45,46,47].map (event b s q)

def clearedTrace (b : Word) (s : State) (q : Request) (count : Nat) :=
  (List.range count).flatMap (loopTrace b s q)

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 60)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.McPut.ARM64
