import Requirements.StreamOpenARM64Equal
import Requirements.ActionReserveARM64Equal
import Requirements.CopyARM64Equal
import Requirements.PeerARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.OnOpenStreamARM64
import Requirements.OnOpenStream

namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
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
def saved (s : State) := ((inputs s).write64 (frame s+32) (out s)).write64 (frame s+40) 6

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
  | step {s t : State} {es : List Observation} (i : Fin 90)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 90) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8]
    | 3 => [.write (frame s+24) 8]
    | 4 => [.write (frame s+32) 8]
    | 6 => [.write (frame s+40) 8]
    | 10 => [.read (frame s+72) 8]
    | 12 => [.read (frame s+16) 8]
    | 14 => [.read (ptr s+peer q+8) 8]
    | 17 => [.read (ptr s+1296) 8]
    | 19 => [.write (frame s+48) 8]
    | 21 => [.read (ptr s+conn q) 8]
    | 26 => [.write (frame s+40) 8]
    | 27 => [.read (frame s+24) 8]
    | 28 => [.read (arg s+32) 8]
    | 29 => [.write (frame s+64) 8]
    | 32 => [.write (frame s+80) 8]
    | 36 => [.read (frame s+56) 8]
    | 38 => [.read (frame s+16) 8]
    | 40 => [.read (frame s+24) 8]
    | 42 => [.read (frame s+80) 8]
    | 43 => [.write (frame s+88) 8]
    | 44 => [.write (frame s+112) 8]
    | 46 => [.write (frame s+72) 8]
    | 47 => [.write (frame s+96) 8]
    | 48 => [.write (frame s+104) 8]
    | 51 => [.read (frame s+48) 8]
    | 52 => [.write (frame s+72) 8]
    | 54 => [.write (frame s+80) 8]
    | 55 => [.read (frame s+24) 8]
    | 56 => [.read (arg s+24) 8]
    | 57 => [.write (frame s+88) 8]
    | 58 => [.read (frame s+56) 8]
    | 59 => [.write (frame s+96) 8]
    | 60 => [.read (frame s+64) 8]
    | 61 => [.write (frame s+104) 8]
    | 62 => [.read (frame s+16) 8]
    | 66 => [.read (frame s+112) 8]
    | 69 => [.write (frame s+72) 8]
    | 71 => [.write (frame s+80) 8]
    | 72 => [.read (frame s+32) 8]
    | 76 => [.read (frame s+32) 8]
    | 77 => [.read (out s+8) 8]
    | 78 => [.read (out s+16) 8]
    | 82 => [.read (frame s+24) 8]
    | 83 => [.read (arg s+24) 8]
    | 84 => [.write (ShellEvent.dest (out s) (action q)+16) 8]
    | 85 => [.read (frame s+40) 8]
    | 86 => [.write (ShellEvent.dest (out s) (action q)+24) 8]
    | 88 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def savePath : List (Fin 90) := [0,1,2,3,4,5,6,7,8,9]
def checkPath : List (Fin 90) := [10,11]
def inspectPath : List (Fin 90) := [12,13,14,15,16,17,18,19,20,21,22,23,24]
def preparePath : List (Fin 90) := [25,26,27,28,29,30,31,32,33,34,35]
def reservePath : List (Fin 90) := [36,37]
def prepareCopyPath : List (Fin 90) := [38,39,40,41,42,43,44,45,46,47,48,49,50]
def submitPath : List (Fin 90) := [51,52,53,54,55,56,57,58,59,60,61,62,63,64,65]
def inspectOpenPath : List (Fin 90) := [66,67]
def requestPath : List (Fin 90) := [68,69,70,71,72,73,74]
def checkRoomPath : List (Fin 90) := [75]
def reportPath : List (Fin 90) := [76,77,78,79,80,81,82,83,84,85,86]
def finishPath : List (Fin 90) := [87,88,89]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 90)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.OnOpenStream.ARM64
