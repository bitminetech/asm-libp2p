import Requirements.StreamOpenARM64Equal
import Requirements.DwRingARM64Equal
import Requirements.ZeroARM64Equal
import Requirements.StreamIndexARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.GossipPeerUpARM64
import Requirements.GossipPeerUp

namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 112
def localBytes (s : State) := Contains (frame s) 112
def scratch (s : State) (a : Word) := localBytes s a
def nested (s : State) (x : Word) := Contains (frame s-1280) 1280 x
def edits (s : State) (q : Request) (x : Word) :=
  Contains (ptr s) q.extent x ∨ nested s x
def owned (s : State) (q : Request) (x : Word) := scratch s x ∨ edits s q x
def pair (s : State) := (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)
def inputs (s : State) := ((pair s).write64 (frame s+16) (ptr s)).write64 (frame s+24) (arg s)

def saved (s : State) (q : Request) := (inputs s).write64 (frame s+32) (peer q)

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
  | step {s t : State} {es : List Observation} (i : Fin 65)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 65) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8]
    | 3 => [.write (frame s+24) 8]
    | 4 => [.read (arg s) 8]
    | 7 => [.read (ptr s+1328) 8]
    | 9 => [.write (frame s+32) 8]
    | 12 => [.write (ptr s+peer q+168) 8]
    | 13 => [.write (ptr s+peer q+176) 8]
    | 16 => [.read (frame s+16) 8]
    | 17 => [.read (ptr s+1176) 8]
    | 20 => [.write (frame s+56) 8]
    | 22 => [.write (frame s+64) 8]
    | 23 => [.write (frame s+72) 8]
    | 24 => [.read (frame s+48) 8]
    | 28 => [.read (frame s+16) 8]
    | 29 => [.read (frame s+32) 8]
    | 31 => [.read (ptr s+peer q+8) 8]
    | 34 => [.read (ptr s+1296) 8]
    | 36 => [.write (frame s+48) 8]
    | 38 => [.write (frame s+56) 8]
    | 40 => [.write (frame s+64) 8]
    | 41 => [.write (frame s+72) 8]
    | 42 => [.read (ptr s+1160) 8]
    | 43 => [.read (ptr s+1208) 8]
    | 47 => [.write (frame s+80) 8]
    | 51 => [.read (frame s+88) 8]
    | 53 => [.read (frame s+16) 8]
    | 57 => [.read (frame s+16) 8]
    | 58 => [.read (frame s+32) 8]
    | 60 => [.read (frame s+96) 8]
    | 61 => [.write (ptr s+peer q+80) 8]
    | 63 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def savePath : List (Fin 65) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
def preparePath : List (Fin 65) := [16,17,18,19,20,21,22,23,24,25,26,27]
def planPath : List (Fin 65) := [28,29,30,31,32,33,34,35,36]
def submitPath : List (Fin 65) := [37,38,39,40,41,42,43,44,45,46,47,48,49,50]
def inspectPath : List (Fin 65) := [51,52]
def resolvePath : List (Fin 65) := [53,54,55,56]
def publishPath : List (Fin 65) := [57,58,59,60,61]
def finishPath : List (Fin 65) := [62,63,64]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 65)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.GossipPeerUp.ARM64
