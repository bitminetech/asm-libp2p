import Requirements.TopicFindARM64Equal
import Requirements.GSSendPartialARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.OnPartialSendARM64
import Requirements.OnPartialSend

namespace Libp2p.OnPartialSend.ARM64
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
  scratch s a ∨ Contains (ptr s) q.key.extent a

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
  | step {s t : State} {es : List Observation} (i : Fin 61)
      (pc : s.pc = b + BitVec.ofNat 64 (4 * i.val))
      (live : s.status = .Running)
      (fetched : (program b).fetchMem s.mem s.pc = some instructions[i.val])
      (permitted : grant s instructions[i.val])
      (rest : Segment b ((program b).evalInst instructions[i.val] s) es t) :
      Segment b s ((s.pc, accesses s instructions[i.val]) :: es) t

def Preserved (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ ambient t = ambient s ∧
  ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)




def event (b : Word) (s : State) (q : Request) (i : Fin 61) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8,.write (frame s+24) 8]
    | 3 => [.write (frame s+32) 8]
    | 4 => [.read (ptr s+1216) 8]
    | 6 => [.read (arg s+272) 8]
    | 9 => [.read (ptr s+1336) 8]
    | 12 => [.read (ptr s+1328) 8]
    | 16 => [.read (peerAddr (ptr s) q) 8]
    | 22 => [.read (peerAddr (ptr s) q+72) 8]
    | 25 => [.write (frame s+40) 8]
    | 26 => [.write (frame s+56) 8]
    | 27 => [.read (arg s+280) 8]
    | 31 => [.read (frame s+48) 8]
    | 35 => [.read (frame s+16) 8]
    | 36 => [.read (frame s+40) 8]
    | 37 => [.read (ptr s+1352) 8]
    | 39 => [.read (ptr s+1360) 8]
    | 43 => [.read (topicAddr (ptr s) q) 8]
    | 46 => [.read (frame s+24) 8]
    | 49 => [.read (frame s+24) 8]
    | 50 => [.read (arg s+288) 8]
    | 53 => [.read (frame s+56) 8]
    | 54 => [.write (descriptor (arg s) q+40) 8]
    | 55 => [.read (frame s+16) 8]
    | 56 => [.read (frame s+32) 8]
    | 59 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 61) := [0,1,2,3,4,5]
def lookupPath : List (Fin 61) := [6,7,8,9,10,11]
def checkPath : List (Fin 61) := [12,13,14,15,16,17,18,19,20,21]
def flagsPath : List (Fin 61) := [22,23,24]
def cachePath : List (Fin 61) := [25,26,27,28]
def findPath : List (Fin 61) := [29,30]
def inspectPath : List (Fin 61) := [31,32,33,34]
def subscriptionPath : List (Fin 61) := [35,36,37,38,39,40,41,42,43,44,45]
def fullPath : List (Fin 61) := [46,47,48]
def metadataPath : List (Fin 61) := [49,50,51]
def shortPath : List (Fin 61) := [52]
def sendPath : List (Fin 61) := [53,54,55,56,57]
def exitPath : List (Fin 61) := [58,59,60]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 61)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.OnPartialSend.ARM64
