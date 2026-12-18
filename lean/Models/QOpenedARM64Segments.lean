import Requirements.StreamARM64Equal
import Requirements.StreamAbortARM64Equal
import Requirements.QConnOfARM64Equal
import Requirements.StreamNewARM64Equal
import Requirements.QResetARM64Equal
import Requirements.QStreamBindARM64Equal
import Models.QOpenedARM64
import Requirements.QOpened

namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.arg
abbrev arg := HeapFree.ARM64.ptr
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 128
def localBytes (s : State) := Contains (frame s) 128
def scratch (s : State) (a : Word) := localBytes s a
def nested (s : State) (x : Word) := Contains (frame s-1280) 1280 x
def edits (s : State) (q : Request) (x : Word) :=
  Contains (ptr s) q.extent x ∨ Contains (out s) q.capacity x ∨ nested s x
def owned (s : State) (q : Request) (x : Word) := scratch s x ∨ edits s q x
def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def inputs (s : State) := ((pair s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)

def spilled (s : State) := Memory.write64 (inputs s) (frame s+32) (out s)
def saved (s : State) (q : Request) := (spilled s).write64 (frame s+40) q.wire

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
  | step {s t : State} {es : List Observation} (i : Fin 80)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 80) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 5 => [.write (frame s+16) 8]
    | 6 => [.write (frame s+24) 8]
    | 7 => [.write (frame s+32) 8]
    | 8 => [.read (arg s+16) 8]
    | 9 => [.write (frame s+40) 8]
    | 10 => [.read (arg s+32) 8]
    | 12 => [.write (frame s+56) 8]
    | 16 => [.read (frame s+48) 8]
    | 18 => [.read (frame s+16) 8]
    | 20 => [.read (ptr s+localSlot q+16) 8]
    | 22 => [.read (ptr s+localSlot q+8) 8]
    | 25 => [.read (ptr s+1296) 8]
    | 28 => [.read (ptr s+ownerOffset q+8) 8]
    | 31 => [.read (ptr s+ownerOffset q+1664) 8]
    | 32 => [.read (frame s+24) 8]
    | 33 => [.read (arg s+24) 8]
    | 36 => [.read (frame s+40) 8]
    | 39 => [.write (frame s+64) 8]
    | 41 => [.read (frame s+32) 8]
    | 47 => [.read (frame s+72) 8]
    | 49 => [.read (frame s+16) 8]
    | 51 => [.read (ptr s+inbound q) 8]
    | 55 => [.read (frame s+40) 8]
    | 57 => [.write (frame s+80) 8]
    | 59 => [.write (frame s+88) 8]
    | 63 => [.read (frame s+48) 8]
    | 66 => [.read (frame s+40) 8]
    | 68 => [.read (frame s+16) 8]
    | 69 => [.read (ptr s+1504) 8]
    | 74 => [.read (frame s+16) 8]
    | 78 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def savePath : List (Fin 80) := [0,1,2,3,4,5,6,7,8,9,10,11]
def findPath : List (Fin 80) := [12,13,14,15]
def checkPath : List (Fin 80) := [16,17]
def waitingPath : List (Fin 80) := [18,19,20,21]
def transportPath : List (Fin 80) := [22,23,24,25,26,27,28,29,30]
def matchConnPath : List (Fin 80) := [31,32,33,34,35]
def kindPath : List (Fin 80) := [36,37]
def cancelPath : List (Fin 80) := [38,39,40,41,42]
def cancelledPath : List (Fin 80) := [43]
def resolvePath : List (Fin 80) := [44,45,46]
def foundPath : List (Fin 80) := [47,48]
def inspectPath : List (Fin 80) := [49,50,51,52,53,54]
def wirePath : List (Fin 80) := [55,56]
def createPath : List (Fin 80) := [57,58,59,60,61,62]
def madePath : List (Fin 80) := [63,64]
def acceptPath : List (Fin 80) := [65]
def unwantedPath : List (Fin 80) := [66,67]
def rejectPath : List (Fin 80) := [68,69,70,71,72]
def rejectedPath : List (Fin 80) := [73]
def bindPath : List (Fin 80) := [74,75,76]
def finishPath : List (Fin 80) := [77,78,79]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 80)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.QOpened.ARM64
