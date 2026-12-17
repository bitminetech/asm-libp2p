import Requirements.HeapFreeARM64Equal
import Requirements.StreamResetARM64Equal
import Requirements.HeapAllocARM64Equal
import Models.StreamFreeARM64
import Requirements.StreamFree

namespace Libp2p.StreamFree.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)

abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
def frame (s : State) := s.sp - 32
def localBytes (s : State) := Contains (frame s) 32
def scratch (s : State) (a : Word) := localBytes s a
def owned (s : State) (q : Request) (a : Word) :=
  scratch s a ∨ Contains (ptr s) q.extent a ∨ Contains (frame s-48) 48 a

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
  | step {s t : State} {es : List Observation} (i : Fin 68)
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


def event (b : Word) (s : State) (q : Request) (i : Fin 68) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.write (frame s) 8,.write (frame s+8) 8]
    | 2 => [.write (frame s+16) 8]
    | 3 => [.write (frame s+24) 8]
    | 5 => [.read (frame s+16) 8]
    | 6 => [.read (frame s+24) 8]
    | 9 => [.read (frame s+16) 8]
    | 10 => [.read (frame s+24) 8]
    | 13 => [.read (frame s+16) 8]
    | 14 => [.read (frame s+24) 8]
    | 15 => [.read (arg s) 8]
    | 17 => [.read (arg s+64) 8]
    | 18 => [.write (ptr s+slot q+24) 8]
    | 19 => [.read (arg s+72) 8]
    | 20 => [.write (ptr s+slot q+96) 8]
    | 21 => [.read (arg s+80) 8]
    | 22 => [.write (ptr s+slot q+104) 8]
    | 23 => [.read (arg s+88) 8]
    | 24 => [.write (ptr s+slot q) 8]
    | 25 => [.read (arg s+40) 8]
    | 27 => [.read (arg s+96) 8]
    | 28 => [.write (ptr s+word (left q)) 8]
    | 29 => [.read (arg s+48) 8]
    | 32 => [.read (arg s+104) 8]
    | 33 => [.write (ptr s+word (right q)) 8]
    | 34 => [.read (arg s+32) 8]
    | 36 => [.read (arg s+112) 8]
    | 38 => [.write (ptr s+word (conn q)+1528) 8]
    | 39 => [.read (arg s+24) 8]
    | 41 => [.read (arg s+120) 8]
    | 44 => [.write (ptr s+word (conn q)+1544) 8]
    | 45 => [.read (arg s+128) 8]
    | 48 => [.write (ptr s+word (conn q)+1464) 8]
    | 49 => [.read (arg s+56) 8]
    | 52 => [.read (arg s+136) 8]
    | 55 => [.write (ptr s+word (gossip q)+80) 8]
    | 56 => [.read (arg s+152) 8]
    | 60 => [.write (ptr s+word (gossip q)+72) 8]
    | 61 => [.read (arg s+144) 8]
    | 64 => [.write (ptr s+word (gossip q)+88) 8]
    | 66 => [.read (frame s) 8,.read (frame s+8) 8]
    | _ => []
  (b+word (4 * i.val),data)

def startPath : List (Fin 68) := [0,1,2,3,4]
def rpcPath : List (Fin 68) := [5,6,7,8]
def propsPath : List (Fin 68) := [9,10,11,12]
def restorePath : List (Fin 68) := [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30]
def nextPath : List (Fin 68) := [31,32,33]
def ownerPath : List (Fin 68) := [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
def gossipPath : List (Fin 68) := [51,52,53,54,55,56,57,58,59,60,61,62,63,64]
def exitPath : List (Fin 68) := [65,66,67]

def Part (b : Word) (s : State) (q : Request) (is : List (Fin 68)) (u v : State) :=
  Segment b u (is.map (event b s q)) v

end Libp2p.StreamFree.ARM64
