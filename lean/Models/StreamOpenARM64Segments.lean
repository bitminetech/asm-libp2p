import Requirements.StreamNewARM64Equal
import Requirements.StreamFreeARM64Equal
import Requirements.StreamMsOutARM64Equal
import Requirements.StreamProposeARM64Equal
import Requirements.HeapFreeARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.StreamOpenARM64
import Requirements.StreamOpen

namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 208
def localBytes (s : State) := Contains (frame s) 208
def scratch (s : State) (a : Word) := localBytes s a
def nested (s : State) (x : Word) := Contains (frame s-1024) 1024 x
def edits (s : State) (q : Request) (x : Word) :=
  Contains (ptr s) q.extent x ∨ Contains (out s) 8 x ∨ nested s x
def owned (s : State) (q : Request) (x : Word) := scratch s x ∨ edits s q x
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
  | step {s t : State} {es : List Observation} (i : Fin 111)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 111) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8]
    | 3 => [.write (frame s+24) 8]
    | 4 => [.write (frame s+32) 8]
    | 5 => [.read (arg s) 8]
    | 6 => [.write (frame s+48) 8]
    | 8 => [.read (ptr s+conn q+8) 8]
    | 12 => [.read (ptr s+conn q+1488) 8]
    | 18 => [.write (ptr s+conn q+1488) 8]
    | 19 => [.write (frame s+56) 8]
    | 21 => [.write (frame s+64) 8]
    | 25 => [.read (frame s+72) 8]
    | 27 => [.read (frame s+16) 8]
    | 28 => [.read (frame s+24) 8]
    | 29 => [.write (frame s+48) 8]
    | 32 => [.write (ptr s+slot q+24) 8]
    | 33 => [.read (arg s+8) 8]
    | 34 => [.write (ptr s+slot q+352) 8]
    | 35 => [.read (arg s+16) 8]
    | 36 => [.write (ptr s+slot q+48) 8]
    | 37 => [.read (arg s+24) 8]
    | 38 => [.write (ptr s+slot q+288) 8]
    | 39 => [.read (arg s+32) 8]
    | 40 => [.write (ptr s+slot q+296) 8]
    | 42 => [.write (frame s+56) 8]
    | 47 => [.read (frame s+16) 8]
    | 51 => [.read (frame s+48) 8]
    | 53 => [.read (frame s+16) 8]
    | 54 => [.read (frame s+48) 8]
    | 56 => [.read (frame s+24) 8]
    | 57 => [.read (arg s) 8]
    | 58 => [.write (frame s+80) 8]
    | 60 => [.write (frame s+56) 8]
    | 61 => [.write (frame s+104) 8]
    | 62 => [.read (ptr s+slot q+288) 8]
    | 63 => [.write (frame s+64) 8]
    | 65 => [.write (frame s+88) 8]
    | 67 => [.read (ptr s+conn q+1520) 8]
    | 68 => [.write (frame s+72) 8]
    | 69 => [.read (ptr s+conn q+1528) 8]
    | 70 => [.write (frame s+160) 8]
    | 71 => [.read (ptr s+conn q+1544) 8]
    | 72 => [.write (frame s+168) 8]
    | 73 => [.read (ptr s+conn q+1464) 8]
    | 74 => [.write (frame s+176) 8]
    | 75 => [.read (ptr s+slot q+24) 8]
    | 76 => [.write (frame s+112) 8]
    | 77 => [.read (ptr s+slot q+96) 8]
    | 78 => [.write (frame s+120) 8]
    | 79 => [.read (ptr s+slot q+104) 8]
    | 80 => [.write (frame s+128) 8]
    | 81 => [.read (ptr s+slot q) 8]
    | 84 => [.write (frame s+136) 8]
    | 85 => [.read (ptr s+slot q+112) 8]
    | 86 => [.write (frame s+144) 8]
    | 88 => [.write (frame s+152) 8]
    | 92 => [.read (ptr s+1312) 8]
    | 97 => [.write (frame s+96) 8]
    | 101 => [.read (frame s+16) 8]
    | 102 => [.read (frame s+24) 8]
    | 106 => [.read (frame s+32) 8]
    | 107 => [.write (out s) 8]
    | 109 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def savePath : List (Fin 111) := [0,1,2,3,4,5,6,7,8,9,10,11]
def muxPath : List (Fin 111) := [12,13,14,15]
def yamuxPath : List (Fin 111) := [16]
def bumpPath : List (Fin 111) := [17,18]
def allocatePath : List (Fin 111) := [19,20,21,22,23,24]
def inspectPath : List (Fin 111) := [25,26]
def configurePath : List (Fin 111) := [27,28,29,30,31,32]
def sendPath : List (Fin 111) := [33,34,35,36,37,38,39,40,41,42,43,44,45]
def checkHeaderPath : List (Fin 111) := [46]
def proposePath : List (Fin 111) := [47,48,49]
def checkProposalPath : List (Fin 111) := [50]
def successPath : List (Fin 111) := [51,52]
def cleanupPath : List (Fin 111) := [53,54,55,56,57,58,59,60,61,62,63,64,65]
def fieldsPath : List (Fin 111) := [66,67,68,69,70,71,72,73,74]
def linksPath : List (Fin 111) := [75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91]
def successorPath : List (Fin 111) := [92,93,94,95,96]
def retirePath : List (Fin 111) := [97,98,99]
def returnedPath : List (Fin 111) := [100]
def unusedPath : List (Fin 111) := [101,102,103,104]
def clearPath : List (Fin 111) := [105]
def finishPath : List (Fin 111) := [106,107,108,109,110]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 111)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.StreamOpen.ARM64
