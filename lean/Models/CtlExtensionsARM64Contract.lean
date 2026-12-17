import Requirements.BehaviourPenaltyARM64Equal
import Models.CtlExtensionsARM64
import Requirements.CtlExtensions
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.CtlExtensions.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := fun (s : State) => s.readReg64 .x0
abbrev arg := fun (s : State) => s.readReg64 .x1
abbrev write := Memory.write64

def result (s : State) (q : Request) := reference .arm64 write (arg s) q s.mem
def owned (s : State) (_q : Request) (a : Word) := Contains (arg s) 40 a

def Ready (base : Word) (s t : State) (_q : Request) :=
  t.mem = s.mem ∧ t.pc = base+412 ∧ t.status = .Running ∧ t.sp = s.sp ∧
  ptr t = arg s + 32 ∧ arg t = arg s + 24 ∧ t.fpsr = s.fpsr ∧
  ambient t = ambient s ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 412 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read8 s.mem.read64 (ptr s) (arg s) q
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 103, s.readReg64 .lr ≠ base+word (4*i.val)
  requestSpan : (ptr s).toNat + (q.offset+q.input.length) ≤ 2^64
  requestAlign : (ptr s).toNat % 8 = 0
  recordSpan : (arg s).toNat + 40 ≤ 2^64
  recordAlign : (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains base 412 a ∧
    ¬Contains (ptr s) (q.offset+q.input.length) a ∧ ¬Contains (s.readReg64 .lr) 4 a
  bodyImage : BehaviourPenalty.ARM64.HasImage (base+412) s.mem
  update : repeated q → ∀ t, Ready base s t q → BehaviourPenalty.ARM64.Entry (base+412) t
  unit : s.mem.read64 (arg s+24) = 1
  counter : s.mem.read64 (arg s+32) = q.counter
  flags : s.mem.read64 (arg s+16) = q.flags
  selector : s.mem.canRead (arg s+16) 8 = true
  offset : s.mem.canRead (arg s) 8 = true
  count : s.mem.canRead (arg s+8) 8 = true
  body : ∀ i, i < q.input.length → s.mem.canRead (source q (ptr s)+word i) 1 = true
  writeFlags : s.mem.canWrite (arg s+16) 8 = true

abbrev grant := PeerRelease.ARM64.permitted
abbrev accesses := PeerRelease.ARM64.accesses

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 103)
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

def startPath : List (Fin 103) := [0,1,2,3,4,5,6,7,8,9]
def penaltyPath : List (Fin 103) := [0,1,2,3,101,102]
def endPath (v : Word) : List (Fin 103) :=
  [93,94,95] ++ (if v = 0 then [] else [96]) ++ [97,98,99,100]
def path : Block → List (Fin 103)
  | .noInput => [10,11,80,81,82,83,84]
  | .enter => [10,11,12,13]
  | .short => [14,15,78,79,81,82,83,84]
  | .advance => [14,15,16,17,18,19,20,21,22,23,24,25,26,27]
  | .terminal => [14,15,16,17,18,19,20,21,22,23,24,25]
  | .tenth => [14,15,16,17,18,19,28,29]
  | .overflow => [14,15,16,17,18,19,28,29,78,79,81,82,83,84]
  | .zero => [30,31,32,33,78,79,81,82,83,84]
  | .wireZero => [30,31,32,33,34,35,36,37,38,12,13]
  | .wireBytes => [30,31,32,33,34,35,36,37,38,39,40,12,13]
  | .wideShort => [30,31,32,33,34,35,36,37,38,39,40,41,42,50,51,52,78,79,81,82,83,84]
  | .wide => [30,31,32,33,34,35,36,37,38,39,40,41,42,50,51,52,53,54,55]
  | .narrowShort => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,78,79,81,82,83,84]
  | .narrow => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,54,55]
  | .unknown => [30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,78,79,81,82,83,84]
  | .fixedMore => [56,57,58,59,60,61,62]
  | .fixedLast => [56,57,58,59,60,61,62,63,74,75,76,77]
  | .integer => [30,31,64,65,66,67,74,75,76,77]
  | .oversize => [30,31,64,65,66,67,68,69,70,78,79,81,82,83,84]
  | .slice => [30,31,64,65,66,67,68,69,70,71,72,73,76,77]

def decidePath : Decision → List (Fin 103)
  | .absent => [85,86]
  | .skip => [85,86,87,88,90,91,92,12,13]
  | .remember => [85,86,87,88,89,90,91,92,12,13]

def event (b : Word) (s : State) (q : Request) (n : Nat) (i : Fin 103) : Observation :=
  let data : List Access := match i.val with
    | 0 | 93 => [.read (arg s+16) 8]
    | 5 => [.read (arg s) 8]
    | 7 | 90 => [.read (arg s+8) 8]
    | 16 | 56 => [.read (source q (ptr s)+word n) 1]
    | 98 => [.write (arg s+16) 8]
    | _ => []
  (b+word (4*i.val),data)

def blockTrace (b : Word) (s : State) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.pos)
def roundTrace (b : Word) (s : State) (q : Request) (r : Round) :=
  r.labels.flatMap (blockTrace b s q) ++ (decidePath r.decision).map (event b s q 0)
def events (b : Word) (s : State) (q : Request) (xs : List Round) :=
  startPath.map (event b s q 0) ++ xs.flatMap (roundTrace b s q) ++ (endPath (lastValue q)).map (event b s q 0)

def ScanRun (b : Word) (s t : State) (q : Request) :=
  ∃ xs, Schedule q xs ∧ Segment b s (events b s q xs) t ∧ t.pc = s.readReg64 .lr

end Libp2p.CtlExtensions.ARM64
