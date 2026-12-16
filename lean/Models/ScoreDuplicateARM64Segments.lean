import Requirements.ScoreDeliveryARM64Equal
import Requirements.ScoreInvalidARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.ScoreDuplicateARM64
import Requirements.ScoreDuplicate

namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 80
def localBytes (s : State) := Contains (frame s) 80
def scratch (s : State) (a : Word) := localBytes s a
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.extent a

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
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8,.write (frame s+24) 8]
    | 3 => [.read (arg s+24) 8]
    | 5 => [.read (seenAddr (ptr s) q+48) 8]
    | 6 => [.read (arg s) 8]
    | 7 => [.read (seenAddr (ptr s) q+64) 8]
    | 16 => [.read (ptr s+1344) 8]
    | 20 => [.read (topicAddr (ptr s) q+416) 8]
    | 21 => [.read (arg s+32) 8]
    | 22 => [.read (seenAddr (ptr s) q+56) 8]
    | 26 => [.write (frame s+40) 8]
    | 27 => [.write (frame s+48) 8]
    | 29 => [.write (frame s+56) 8]
    | 33 => [.write (frame s+40) 8]
    | 34 => [.write (frame s+48) 8]
    | 36 => [.write (frame s+56) 8]
    | 40 => [.read (arg s+16) 8]
    | 43 => [.read (arg s+8) 8]
    | 48 => [.write (slot (ptr s) q) 2]
    | 51 => [.write (seenAddr (ptr s) q+64) 8]
    | 53 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def beginPath : List (Fin 55) := [0,1,2,3,4]
def readPath : List (Fin 55) := [5,6,7,8,9]
def checkPath : List (Fin 55) := [10,11,12,13]
def statusPath : List (Fin 55) := [14,15]
def windowPath : List (Fin 55) := [16,17,18,19,20,21,22,23,24,25]
def preparePath : List (Fin 55) := [26,27,28,29,30]
def deliverPath : List (Fin 55) := [31]
def resumePath : List (Fin 55) := [32]
def penaltyPath : List (Fin 55) := [33,34,35,36,37]
def invalidPath : List (Fin 55) := [38]
def skipPath : List (Fin 55) := [39]
def pendingPath : List (Fin 55) := [40,41,42]
def capacityPath : List (Fin 55) := [43,44,45]
def appendPath : List (Fin 55) := [46,47,48,49,50,51]
def exitPath : List (Fin 55) := [52,53,54]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 55)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.ScoreDuplicate.ARM64
