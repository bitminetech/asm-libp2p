import Models.PBBytesARM64
import Models.StreamResetARM64Contract
import Requirements.PBBytes
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.PBBytes.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
abbrev out (s : State) := s.readReg64 .x3
def owned (s : State) (q : Request) (a : Word) :=
  Contains (dest (input s) q) q.total a ∨ Contains (out s) 8 a

def result (s : State) (q : Request) :=
  resultLayout Memory.write8 Memory.write64 (input s) (out s) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 156 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Fields s.mem.read64 (ptr s) q
  bytes : Contents s.mem.read8 (source (arg s) q) q.bytes
  reqSpan : (ptr s).toNat + 32 ≤ 2^64
  srcSpan : (arg s).toNat + q.src + q.count ≤ 2^64
  dstSpan : (input s).toNat + q.dst + q.total ≤ 2^64
  outSpan : (out s).toNat + 8 ≤ 2^64
  aligned : (ptr s).toNat % 8 = 0 ∧ (arg s).toNat % 8 = 0 ∧
    (input s).toNat % 8 = 0 ∧ (out s).toNat % 8 = 0
  request : ∀ i < 32, ¬owned s q (address (ptr s) i)
  borrowed : ∀ i < q.count, ¬owned s q (address (source (arg s) q) i)
  outputs : ∀ i < 8, ¬Contains (dest (input s) q) q.total (address (out s) i)
  field : s.mem.canRead (ptr s) 8 = true
  size : s.mem.canRead (ptr s+8) 8 = true
  src : s.mem.canRead (ptr s+16) 8 = true
  dst : s.mem.canRead (ptr s+24) 8 = true
  frameR : ∀ i < q.count, s.mem.canRead (address (source (arg s) q) i) 1 = true
  frameW : ∀ i < q.total, s.mem.canWrite (address (dest (input s) q) i) 1 = true
  lengthW : s.mem.canWrite (out s) 8 = true
  separate : ∀ a, owned s q a → ¬Contains base 156 a ∧ ¬Contains (s.readReg64 .lr) 4 a
  returnOutside : ∀ i : Fin 39, s.readReg64 .lr ≠ base + word (4 * i.val)
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0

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
  | step {s t : State} {es : List Observation} (i : Fin 39)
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

def startTrace (b : Word) (s : State) : List Observation :=
  [(b,[.read (ptr s+16) 8]),
   (b+4,[]),
   (b+8,[.read (ptr s+24) 8]),
   (b+12,[]),
   (b+16,[]),
   (b+20,[.read (ptr s) 8]),
   (b+24,[]),
   (b+28,[])]
def more0 (b : Word) (d : Word) : List Observation :=
  [(b+32,[]),
   (b+36,[]),
   (b+40,[]),
   (b+44,[.write (d) 1]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[])]
def last0 (b : Word) (d : Word) : List Observation :=
  [(b+32,[]),
   (b+36,[]),
   (b+60,[.write (d) 1]),
   (b+64,[])]
def load0 (b : Word) (s : State) : List Observation :=
  [(b+68,[.read (ptr s+8) 8])]
def more1 (b : Word) (d : Word) : List Observation :=
  [(b+72,[]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[.write (d) 1]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[])]
def last1 (b : Word) (d : Word) : List Observation :=
  [(b+72,[]),
   (b+76,[]),
   (b+100,[.write (d) 1]),
   (b+104,[])]
def load1 (b : Word) (s : State) : List Observation :=
  [(b+108,[.read (ptr s+8) 8])]
def copyStep (b : Word) (a d : Word) : List Observation :=
  [(b+112,[]),
   (b+116,[.read (a) 1]),
   (b+120,[.write (d) 1]),
   (b+124,[]),
   (b+128,[]),
   (b+132,[]),
   (b+136,[])]
def finishTrace (b : Word) (s : State) : List Observation :=
  [(b+112,[]),
   (b+140,[]),
   (b+144,[.write (out s) 8]),
   (b+148,[]),
   (b+152,[])]

def keyEnd (s : State) (q : Request) := address (dest (input s) q) (wire q.key).length
def body (s : State) (q : Request) := address (keyEnd s q) (wire q.value).length
def events (b : Word) (s : State) (q : Request) :=
  startTrace b s ++ varTrace (more0 b) (last0 b) (dest (input s) q) ((wire q.key).length-1) ++
    load0 b s ++ varTrace (more1 b) (last1 b) (keyEnd s q) ((wire q.value).length-1) ++
    load1 b s ++ payloadTrace (copyStep b) (source (arg s) q) (body s q) q.count ++ finishTrace b s
def Run (b : Word) (s t : State) (q : Request) := Segment b s (events b s q) t

end Libp2p.PBBytes.ARM64
