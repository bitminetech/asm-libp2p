import Models.TopicGetScanARM64Contract
import Models.OnTopicParamsARM64
import Models.StreamResetARM64Contract
import Requirements.OnTopicParams
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.OnTopicParams.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := HeapFree.ARM64.ptr
abbrev arg := HeapFree.ARM64.arg
abbrev input (s : State) := s.readReg64 .x2
def writable (s : State) (q : Request) (x : Word) :=
  ∃ i < q.entries.length, let row := record (ptr s) q i
    x = row ∨ x = row+8 ∨ ∃ j < 55, x = row+16+displacement j

def owned (s : State) (q : Request) (a : Word) :=
  Contains (input s) 8 a ∨ ∃ x, writable s q x ∧ Contains x 8 a

def result (s : State) (q : Request) := reference Memory.write64 (ptr s) (input s) q s.mem

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  scan : TopicGet.Scan.ARM64.CallBoundary (base-120) s q.toRequest
  code : HasImage base s.mem
  extent : (base-120).toNat + 260 ≤ 2^64
  source : ∀ j < 55, s.mem.canRead (arg s + displacement j) 8 = true
  writes : ∀ x, writable s q x → s.mem.canWrite x 8 = true
  key : KeyAt s.mem.read64 (arg s) q
  separate : ∀ a, owned s q a → ¬Contains base 140 a ∧ ¬Contains (s.readReg64 .lr) 4 a ∧
    ¬Contains (base-120) 120 a
  outside : ∀ i : Fin 35, s.readReg64 .lr ≠ base + word (4*i.val)
  flags : FlagsAt s.mem.read64 (ptr s) q
  readFlags : ∀ i < q.entries.length, s.mem.canRead (record (ptr s) q i+8) 8 = true
  startTable : 2008 ≤ q.table
  keySpan : (arg s).toNat + 440 ≤ 2^64
  disjoint : ∀ x, Contains (ptr s) q.extent x → ¬Contains (arg s) 440 x
  borrowed : ∀ x, owned s q x → ¬Contains (arg s) 440 x
  keyApart : ∀ j < 55, ∀ x, Contains ((arg s)+displacement j) 8 x → ¬owned s q x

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
  | step {s t : State} {es : List Observation} (i : Fin 35)
      (pc : s.pc = b + BitVec.ofNat 64 (4*i.val))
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

def testTrace (b : Word) : List Observation :=
  [(b,[]), (b+4,[])]

def missTrace (b : Word) : List Observation :=
  [(b+8,[]), (b+12,[]), (b+16,[]), (b+20,[])]

def limitTrace (b : Word) : List Observation :=
  [(b+24,[]), (b+28,[])]

def probeTrace (b p : Word) : List Observation :=
  [(b+32,[.read (p) 8]), (b+36,[])]

def advanceTrace (b : Word) : List Observation :=
  [(b+40,[]), (b+44,[]), (b+48,[])]

def fullTrace (b : Word) : List Observation :=
  [(b+52,[]), (b+56,[])]

def markTrace (b p : Word) : List Observation :=
  [(b+60,[]), (b+64,[.write (p) 8]), (b+68,[]), (b+72,[.write (p+8) 8]), (b+76,[]), (b+80,[])]

def copyTrace (b src p : Word) (i : Nat) : List Observation :=
  [(b+84,[.read (src+displacement i) 8]), (b+88,[.write (p+16+displacement i) 8]), (b+92,[]), (b+96,[]), (b+100,[])]

def finishTrace (b out : Word) : List Observation :=
  [(b+104,[.write (out) 8]), (b+108,[]), (b+112,[])]

def updateTrace (b p : Word) : List Observation :=
  [(b+116,[.read (p+8) 8]),(b+120,[]),(b+124,[.write (p+8) 8]),
    (b+128,[]),(b+132,[]),(b+136,[])]

def copies (b src p : Word) (i : Nat) : Nat → List Observation
  | 0 => []
  | n+1 => copyTrace b src p i ++ copies b src p (i+1) n

def walk (b src p : Word) : List Entry → List Observation
  | [] => limitTrace b ++ fullTrace b
  | e :: es => limitTrace b ++ probeTrace b p ++
      if e.used then advanceTrace b ++ walk b src (p+456) es
      else markTrace b p ++ copies b src p 0 55

def events (b : Word) (s : State) (q : Request) : List Observation :=
  testTrace b ++ (if search q = sentinel then
    missTrace b ++ walk b (arg s) (record (ptr s) q 0) q.entries else
    updateTrace b (record (ptr s) q (search q).toNat) ++
      copies b (arg s) (record (ptr s) q (search q).toNat) 38 17) ++
    finishTrace b (input s)

def searchEvents (b : Word) (s : State) (q : Request) :=
  TopicGet.Scan.ARM64.headerTrace (b-120) (ptr s) (arg s) ++
    TopicGet.Scan.ARM64.loopTrace (b-120) (TopicFind.proposal (arg s) q.toRequest) (record (ptr s) q 0)
      (TopicFind.name q.toRequest) q.entries

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ m, TopicGet.Scan.ARM64.ObservedRun (b-120) s (searchEvents b s q) m ∧
    Segment b m (events b s q) t

end Libp2p.OnTopicParams.ARM64
