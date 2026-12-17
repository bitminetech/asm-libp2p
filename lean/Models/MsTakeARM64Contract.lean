import Models.MsTakeARM64
import Requirements.MsTake
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.MsTake.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := fun (s : State) => s.readReg64 .x0
abbrev arg := fun (s : State) => s.readReg64 .x1
abbrev actions (s : State) := s.readReg64 .x2
abbrev put := Memory.write8
abbrev write := Memory.write64

def data (s : State) (q : Request) := fill put write s.mem (ptr s) q
def result (s : State) (q : Request) := layout put write s.mem (ptr s) (actions s) q (reference q)
def owned (s : State) (q : Request) (a : Word) :=
  Contains (ptr s) (24+q.capacity) a ∨ Contains (actions s) 40 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 236 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read8 s.mem.read64 (ptr s) (arg s) (actions s) q
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 59, s.readReg64 .lr ≠ base+word (4*i.val)
  stateSpan : (ptr s).toNat + (24+q.capacity) ≤ 2^64
  stateAlign : (ptr s).toNat % 8 = 0
  requestSpan : (arg s).toNat + (q.offset+q.incoming.length) ≤ 2^64
  requestAlign : (arg s).toNat % 8 = 0
  actionSpan : (actions s).toNat + 40 ≤ 2^64
  actionAlign : (actions s).toNat % 8 = 0
  buffers : ∀ a, Contains (ptr s) (24+q.capacity) a → ¬Contains (actions s) 40 a
  separate : ∀ a, owned s q a → ¬Contains base 236 a ∧
    ¬Contains (arg s) (q.offset+q.incoming.length) a ∧ ¬Contains (s.readReg64 .lr) 4 a
  length : s.mem.canRead (ptr s+8) 8 = true
  capacity : s.mem.canRead (actions s) 8 = true
  offset : s.mem.canRead (actions s+8) 8 = true
  count : s.mem.canRead (actions s+16) 8 = true
  body : ∀ i, i < q.incoming.length → s.mem.canRead (source q (arg s)+word i) 1 = true
  saved : ∀ i, i < q.capacity → s.mem.canRead (buffer (ptr s)+word i) 1 = true
  copy : ∀ i, i < q.capacity → s.mem.canWrite (buffer (ptr s)+word i) 1 = true
  publish : s.mem.canWrite (ptr s+8) 8 = true
  width : s.mem.canWrite (ptr s+16) 8 = true
  taken : s.mem.canWrite (actions s+24) 8 = true
  outcome : s.mem.canWrite (actions s+32) 8 = true

abbrev grant := PeerRelease.ARM64.permitted
abbrev accesses := PeerRelease.ARM64.accesses

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 59)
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

def startPath : List (Fin 59) := [0,1,2,3,4,5,6]
def endPath : List (Fin 59) := [55,56,57,58]
def path : Block → List (Fin 59)
  | .empty => [7,8,52,53]
  | .full => [7,8,9,10,54]
  | .push => [7,8,9,10,11,12,13,14,15,16,17,18]
  | .short => [19,20]
  | .advance => [19,20,21,22,23,24,25,26,27,28,29]
  | .terminal => [19,20,21,22,23,24,25,26,27,28,29,30]
  | .tenth => [19,20,21,22,23,24,31]
  | .incomplete => [19,20,21,22,23,24,31,32,33,34,35,36]
  | .badTenth => [19,20,21,22,23,24,31,32,33,34,54]
  | .overflow => [19,20,21,22,23,24,31,32,33,34,35,36,37,54]
  | .zero => [38,54]
  | .tooLong => [38,39,40,41,54]
  | .waitMore => [38,39,40,41,42,43,44]
  | .newline => [38,39,40,41,42,43,44,45,46,47,48,49,50,51]
  | .wrongEnd => [38,39,40,41,42,43,44,45,46,47,48,49,54]

def event (b : Word) (s : State) (q : Request) (n index : Nat) (i : Fin 59) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.read (actions s+8) 8]
    | 2 => [.read (actions s+16) 8]
    | 3 => [.read (actions s) 8]
    | 4 => [.read (ptr s+8) 8]
    | 11 => [.read (source q (arg s)+word n) 1]
    | 12 => [.write (buffer (ptr s)+word (size q n)) 1]
    | 15 => [.write (ptr s+8) 8]
    | 21 => [.read (buffer (ptr s)+word index) 1]
    | 45 => [.write (ptr s+16) 8]
    | 47 => [.read (buffer (ptr s)+word (size q n-1)) 1]
    | 55 => [.write (actions s+24) 8]
    | 56 => [.write (actions s+32) 8]
    | _ => []
  (b+word (4*i.val),data)

def blockTrace (b : Word) (s : State) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.taken l.index)
def events (b : Word) (s : State) (q : Request) (xs : List Label) :=
  startPath.map (event b s q 0 0) ++ xs.flatMap (blockTrace b s q) ++ endPath.map (event b s q 0 0)

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ xs, Schedule q xs ∧ Segment b s (events b s q xs) t ∧ t.pc = s.readReg64 .lr

end Libp2p.MsTake.ARM64
