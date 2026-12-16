import Requirements.StreamNewARM64Equal
import Requirements.MuxRstARM64Equal
import Requirements.MuxFindARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.YamuxStreamARM64
import Requirements.YamuxStream

namespace Libp2p.YamuxStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 80
def localBytes (s : State) := Contains (frame s) 80
def scratch (s : State) (a : Word) := localBytes s a ∨ Contains (frame s-80) 80 a
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.stream.extent a ∨ Contains (out s) 8 a

def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def inputs (s : State) := ((pair s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)
def saved (s : State) := (inputs s).write64 (frame s+32) (out s)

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
  | step {s t : State} {es : List Observation} (i : Fin 64)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 64) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8,.write (frame s+24) 8]
    | 3 => [.write (frame s+32) 8]
    | 4 => [.read (arg s) 8]
    | 6 => [.write (frame s+64) 8]
    | 7 => [.read (ptr s+conn q+1520) 8]
    | 8 => [.write (frame s+40) 8]
    | 9 => [.read (arg s+8) 8]
    | 10 => [.write (frame s+48) 8]
    | 11 => [.read (arg s+16) 8]
    | 12 => [.write (frame s+56) 8]
    | 15 => [.read (frame s+32) 8]
    | 16 => [.read (out s) 8]
    | 17 => [.read (frame s+56) 8]
    | 20 => [.write (frame s+56) 8]
    | 21 => [.read (frame s+16) 8]
    | 26 => [.read (frame s+64) 8]
    | 27 => [.read (ptr s+conn q+8) 8]
    | 28 => [.read (frame s+48) 8]
    | 32 => [.read (ptr s+conn q+1536) 8]
    | 36 => [.write (frame s+72) 8]
    | 37 => [.read (frame s+16) 8]
    | 38 => [.read (frame s+24) 8]
    | 39 => [.read (arg s) 8]
    | 40 => [.write (frame s+40) 8]
    | 43 => [.read (frame s+32) 8]
    | 44 => [.read (out s) 8]
    | 46 => [.read (frame s+16) 8]
    | 49 => [.write (ptr s+StreamNew.slot q.stream+24) 8]
    | 50 => [.read (frame s+64) 8]
    | 51 => [.read (frame s+72) 8]
    | 52 => [.write (ptr s+conn q+1536) 8]
    | 54 => [.read (frame s+64) 8]
    | 60 => [.write (out s) 8]
    | 62 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def firstPath : List (Fin 64) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def branchPath : List (Fin 64) := [15,16,17,18]
def checkPath : List (Fin 64) := [19]
def otherPath : List (Fin 64) := [20,21,22,23]
def resumeOtherPath : List (Fin 64) := [24]
def duplicatePath : List (Fin 64) := [25]
def parityPath : List (Fin 64) := [26,27,28,29,30,31]
def backlogPath : List (Fin 64) := [32,33,34]
def makePath : List (Fin 64) := [35,36,37,38,39,40,41,42]
def testNewPath : List (Fin 64) := [43,44,45]
def ackPath : List (Fin 64) := [46,47,48,49,50,51,52,53]
def resetPath : List (Fin 64) := [54,55,56,57]
def resumeResetPath : List (Fin 64) := [58]
def rejectPath : List (Fin 64) := [59,60]
def exitPath : List (Fin 64) := [61,62,63]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 64)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.YamuxStream.ARM64
