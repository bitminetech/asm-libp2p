import Requirements.IdxAddARM64Equal
import Requirements.SeenDropTailARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.SeenAddARM64
import Requirements.SeenAdd

namespace Libp2p.SeenAdd.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 48
def localBytes (s : State) := Contains (frame s) 48
def scratch (s : State) (a : Word) := localBytes s a
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.extent a ∨ Contains (out s) 8 a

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
  | step {s t : State} {es : List Observation} (i : Fin 63)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 63) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8]
    | 3 => [.write (frame s+24) 8]
    | 4 => [.write (frame s+32) 8]
    | 5 => [.read (ptr s+1536) 8]
    | 6 => [.read (ptr s+1376) 8]
    | 10 => [.read (ptr s+1368) 8]
    | 12 => [.read (arg s) 8]
    | 16 => [.read (frame s+16) 8]
    | 17 => [.read (frame s+24) 8]
    | 18 => [.read (arg s) 8]
    | 22 => [.read (frame s+16) 8]
    | 23 => [.read (frame s+24) 8]
    | 24 => [.read (frame s+32) 8]
    | 25 => [.read (arg s+24) 8]
    | 26 => [.write (out s) 8]
    | 27 => [.read (ptr s+1368) 8]
    | 31 => [.read (arg s+56) 8]
    | 32 => [.write (row (ptr s) q) 8]
    | 33 => [.read (arg s+64) 8]
    | 34 => [.write (row (ptr s) q+8) 8]
    | 35 => [.read (arg s+72) 8]
    | 36 => [.write (row (ptr s) q+16) 8]
    | 37 => [.read (arg s+80) 8]
    | 38 => [.write (row (ptr s) q+24) 8]
    | 39 => [.read (arg s+88) 8]
    | 40 => [.write (row (ptr s) q+32) 8]
    | 41 => [.read (arg s+96) 8]
    | 42 => [.write (row (ptr s) q+40) 8]
    | 43 => [.read (arg s+104) 8]
    | 44 => [.write (row (ptr s) q+48) 8]
    | 45 => [.read (arg s+112) 8]
    | 46 => [.write (row (ptr s) q+64) 8]
    | 47 => [.write (row (ptr s) q+56) 8]
    | 48 => [.write (row (ptr s) q+72) 8]
    | 49 => [.write (row (ptr s) q+80) 8]
    | 50 => [.write (row (ptr s) q+88) 8]
    | 51 => [.read (ptr s+1376) 8]
    | 56 => [.write (ptr s+1528) 8]
    | 57 => [.read (ptr s+1536) 8]
    | 59 => [.write (ptr s+1536) 8]
    | 61 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 63) := [0,1,2,3,4,5,6,7,8]
def dropPath : List (Fin 63) := [9,10,11,12,13,14,15]
def indexPath : List (Fin 63) := [16,17,18,19,20,21]
def reloadPath : List (Fin 63) := [22,23,24,25,26,27,28,29,30]
def fillPath : List (Fin 63) := [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54]
def wrapPath : List (Fin 63) := [55]
def exitPath : List (Fin 63) := [56,57,58,59,60,61,62]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 63)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.SeenAdd.ARM64
