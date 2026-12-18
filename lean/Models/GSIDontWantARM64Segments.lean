import Requirements.GSSendIdsARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.GSIDontWantARM64
import Requirements.GSIDontWant

namespace Libp2p.GSIDontWant.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev out (s : State) := s.readReg64 .x2
def frame (s : State) := s.sp - 80
def localBytes (s : State) := Contains (frame s) 80
def scratch (s : State) (a : Word) := localBytes s a
def nested (s : State) (x : Word) := Contains (frame s-48) 48 x ∨ Contains (frame s-48-32) 32 x
def edits (s : State) (q : Request) (x : Word) :=
  Contains (ptr s) q.size x ∨ Contains (arg s+48) 196712 x ∨ nested s x
def owned (s : State) (q : Request) (x : Word) := localBytes s x ∨ edits s q x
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
  | step {s t : State} {es : List Observation} (i : Fin 57)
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


def event (b : Word) (s : State) (a d : Word) (i : Fin 57) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8,.write (frame s+24) 8]
    | 3 => [.read (ptr s+1168) 8]
    | 5 => [.read (arg s) 8]
    | 8 => [.read (ptr s+1336) 8]
    | 9 => [.read (ptr s+1328) 8]
    | 10 => [.read (arg s+16) 8]
    | 12 => [.read (arg s+8) 8]
    | 16 => [.read (ptr s+a) 8]
    | 20 => [.read (ptr s+a+72) 8]
    | 25 => [.read (ptr s+a+80) 8]
    | 29 => [.read (ptr s+d) 8]
    | 35 => [.read (arg s+32) 8]
    | 38 => [.write (frame s+32) 8]
    | 39 => [.write (frame s+40) 8]
    | 40 => [.write (frame s+48) 8]
    | 42 => [.write (arg s+48+40) 8]
    | 44 => [.read (frame s+16) 8]
    | 45 => [.read (frame s+24) 8]
    | 46 => [.read (frame s+32) 8]
    | 47 => [.read (frame s+40) 8]
    | 48 => [.read (frame s+48) 8]
    | 49 => [.read (arg s+24) 8]
    | 55 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 57) := [0,1,2,3,4]
def thresholdPath : List (Fin 57) := [5,6,7]
def beginScanPath : List (Fin 57) := [8,9,10]
def testPath : List (Fin 57) := [11]
def senderPath : List (Fin 57) := [12,13,14]
def tagPath : List (Fin 57) := [15,16,17,18,19]
def flagsPath : List (Fin 57) := [20,21,22,23,24]
def streamPath : List (Fin 57) := [25,26,27]
def memberPath : List (Fin 57) := [28,29,30,31,32]
def partialPath : List (Fin 57) := [33,34,35,36,37]
def sendPath : List (Fin 57) := [38,39,40,41,42,43]
def restorePath : List (Fin 57) := [44,45,46,47,48]
def advancePath : List (Fin 57) := [49,50,51,52,53]
def exitPath : List (Fin 57) := [54,55,56]

def Part (b : Word) (s : State) (a d : Word) (is : List (Fin 57)) (u v : State) :=
  Segment b u (is.map (event b s a d)) v

end Libp2p.GSIDontWant.ARM64
