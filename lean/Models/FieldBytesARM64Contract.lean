import Models.FieldBytesARM64
import Requirements.FieldBytes
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.FieldBytes.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := fun (s : State) => s.readReg64 .x0
abbrev arg := fun (s : State) => s.readReg64 .x1
abbrev write := Memory.write64

def result (s : State) (q : Request) := layout write s.mem (arg s) (reference q)
def owned (s : State) (_q : Request) (a : Word) := Contains (arg s) 16 a

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  codeExtent : base.toNat + 396 ≤ 2^64
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  stackAlignment : s.sp.toNat % 16 = 0
  fields : Inputs s.mem.read8 s.mem.read64 (ptr s) (arg s) q
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 99, s.readReg64 .lr ≠ base+word (4*i.val)
  requestSpan : (ptr s).toNat + (q.offset+q.input.length) ≤ 2^64
  requestAlign : (ptr s).toNat % 8 = 0
  recordSpan : (arg s).toNat + 24 ≤ 2^64
  recordAlign : (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains base 396 a ∧
    ¬Contains (ptr s) (q.offset+q.input.length) a ∧ ¬Contains (s.readReg64 .lr) 4 a
  wanted : s.mem.read64 (arg s+16) = q.wanted
  selector : s.mem.canRead (arg s+16) 8 = true
  offset : s.mem.canRead (arg s) 8 = true
  count : s.mem.canRead (arg s+8) 8 = true
  body : ∀ i, i < q.input.length → s.mem.canRead (source q (ptr s)+word i) 1 = true
  write0 : s.mem.canWrite (arg s) 8 = true
  write1 : s.mem.canWrite (arg s+8) 8 = true

abbrev grant := PeerRelease.ARM64.permitted
abbrev accesses := PeerRelease.ARM64.accesses

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 99)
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

def startPath : List (Fin 99) := [0,1,2,3,4]
def endPath : List (Fin 99) := [95,96,97,98]
def path : Block → List (Fin 99)
  | .noInput => [5,6,75,76,77,78,79]
  | .enter => [5,6,7,8]
  | .short => [9,10,73,74,76,77,78,79]
  | .advance => [9,10,11,12,13,14,15,16,17,18,19,20,21,22]
  | .terminal => [9,10,11,12,13,14,15,16,17,18,19,20]
  | .tenth => [9,10,11,12,13,14,23,24]
  | .overflow => [9,10,11,12,13,14,23,24,73,74,76,77,78,79]
  | .zero => [25,26,27,28,73,74,76,77,78,79]
  | .wireZero => [25,26,27,28,29,30,31,32,33,7,8]
  | .wireBytes => [25,26,27,28,29,30,31,32,33,34,35,7,8]
  | .wideShort => [25,26,27,28,29,30,31,32,33,34,35,36,37,45,46,47,73,74,76,77,78,79]
  | .wide => [25,26,27,28,29,30,31,32,33,34,35,36,37,45,46,47,48,49,50]
  | .narrowShort => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,73,74,76,77,78,79]
  | .narrow => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,49,50]
  | .unknown => [25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,73,74,76,77,78,79]
  | .fixedMore => [51,52,53,54,55,56,57]
  | .fixedLast => [51,52,53,54,55,56,57,58,69,70,71,72]
  | .integer => [25,26,59,60,61,62,69,70,71,72]
  | .oversize => [25,26,59,60,61,62,63,64,65,73,74,76,77,78,79]
  | .slice => [25,26,59,60,61,62,63,64,65,66,67,68,71,72]


def decidePath : Decision → List (Fin 99)
  | .absent => [80,81,93,94]
  | .skipScalar => [80,81,82,83,84,85,90,91,92,7,8]
  | .skipBytes => [80,81,82,83,84,85,86,87,88,89,90,91,92,7,8]
  | .hit => [80,81,82,83,84,85,86,87,88,89]

def event (b : Word) (s : State) (q : Request) (n : Nat) (i : Fin 99) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.read (arg s) 8]
    | 2 => [.read (arg s+8) 8]
    | 11 | 51 => [.read (source q (ptr s)+word n) 1]
    | 87 => [.read (arg s+16) 8]
    | 90 => [.read (arg s+8) 8]
    | 95 => [.write (arg s) 8]
    | 96 => [.write (arg s+8) 8]
    | _ => []
  (b+word (4*i.val),data)

def blockTrace (b : Word) (s : State) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.pos)
def roundTrace (b : Word) (s : State) (q : Request) (r : Round) :=
  r.labels.flatMap (blockTrace b s q) ++ (decidePath r.decision).map (event b s q 0)
def events (b : Word) (s : State) (q : Request) (xs : List Round) :=
  startPath.map (event b s q 0) ++ xs.flatMap (roundTrace b s q) ++ endPath.map (event b s q 0)

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ xs, Schedule q xs ∧ Segment b s (events b s q xs) t ∧ t.pc = s.readReg64 .lr

end Libp2p.FieldBytes.ARM64
