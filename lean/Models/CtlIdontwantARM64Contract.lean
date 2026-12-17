import Models.CtlIdontwantARM64
import Requirements.CtlIdontwant
import Requirements.PeerReleaseARM64Equal

set_option maxRecDepth 40000
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev ptr := fun (s : State) => s.readReg64 .x0
abbrev arg := fun (s : State) => s.readReg64 .x1
abbrev write := Memory.write64

abbrev ring (s : State) := s.readReg64 .x2
abbrev putByte := Memory.write8

def result (s : State) (q : Request) := reference write putByte (arg s) (ring s) q s.mem
def owned (s : State) (q : Request) (a : Word) :=
  Contains (arg s) 64 a ∨ Contains (ring s) (48*q.slots.toNat) a

structure Reader (base : Word) (s : State) (q : Request) : Prop where
  code : HasImage base s.mem
  start : s.pc = base
  running : s.status = .Running
  valid : Valid q
  fields : Inputs s.mem.read8 s.mem.read64 (ptr s) (arg s) q
  count : s.mem.canRead (arg s+8) 8 = true
  body : ∀ i, i < q.input.length → s.mem.canRead (source q (ptr s)+word i) 1 = true

structure CallBoundary (base : Word) (s : State) (q : Request) : Prop extends Reader base s q where
  codeExtent : base.toNat + 520 ≤ 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnAlignment : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ∀ i : Fin 130, s.readReg64 .lr ≠ base+word (4*i.val)
  requestSpan : (ptr s).toNat + (q.offset+q.input.length) ≤ 2^64
  requestAlign : (ptr s).toNat % 8 = 0
  recordSpan : (arg s).toNat + 64 ≤ 2^64
  recordAlign : (arg s).toNat % 8 = 0
  separate : ∀ a, owned s q a → ¬Contains base 520 a ∧
    ¬Contains (ptr s) (q.offset+q.input.length) a ∧ ¬Contains (s.readReg64 .lr) 4 a
  ringSpan : (ring s).toNat + 48*q.slots.toNat ≤ 2^64
  ringAlign : (ring s).toNat % 8 = 0
  distinct : ∀ a, Contains (arg s) 64 a → ¬Contains (ring s) (48*q.slots.toNat) a
  headBound : q.slots ≠ 0 → q.head < q.slots
  slotsIn : s.mem.read64 (arg s+16) = q.slots
  maxMessagesIn : s.mem.read64 (arg s+24) = q.maxMessages
  budgetIn : s.mem.read64 (arg s+32) = q.budget
  heartbeatIn : s.mem.read64 (arg s+40) = q.heartbeat
  headIn : s.mem.read64 (arg s+48) = q.head
  countIn : s.mem.read64 (arg s+56) = q.count
  headerR : ∀ k : Nat, k < 8 → s.mem.canRead (arg s + word (8*k)) 8 = true
  headerW : ∀ k : Nat, k = 4 ∨ k = 6 ∨ k = 7 → s.mem.canWrite (arg s + word (8*k)) 8 = true
  slotTime : ∀ h, h < q.slots → s.mem.canWrite (CtlIdontwant.entry (ring s) h) 8 = true
  slotSize : ∀ h, h < q.slots → s.mem.canWrite (CtlIdontwant.entry (ring s) h+8) 8 = true
  slotData : ∀ h, h < q.slots → ∀ j : Nat, j < 32 → s.mem.canWrite (CtlIdontwant.entry (ring s) h+16+word j) 1 = true

abbrev grant := PeerRelease.ARM64.permitted
abbrev accesses := PeerRelease.ARM64.accesses

inductive Segment (b : Word) : State → List Observation → State → Prop
  | stop (s) : Segment b s [] s
  | step {s t : State} {es : List Observation} (i : Fin 130)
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

def path : Block → List (Fin 130)
  | .noInput => [17,18,87,88,89,90,91]
  | .enter => [17,18,19,20]
  | .short => [21,22,85,86,88,89,90,91]
  | .advance => [21,22,23,24,25,26,27,28,29,30,31,32,33,34]
  | .terminal => [21,22,23,24,25,26,27,28,29,30,31,32]
  | .tenth => [21,22,23,24,25,26,35,36]
  | .overflow => [21,22,23,24,25,26,35,36,85,86,88,89,90,91]
  | .zero => [37,38,39,40,85,86,88,89,90,91]
  | .wireZero => [37,38,39,40,41,42,43,44,45,19,20]
  | .wireBytes => [37,38,39,40,41,42,43,44,45,46,47,19,20]
  | .wideShort => [37,38,39,40,41,42,43,44,45,46,47,48,49,57,58,59,85,86,88,89,90,91]
  | .wide => [37,38,39,40,41,42,43,44,45,46,47,48,49,57,58,59,60,61,62]
  | .narrowShort => [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,85,86,88,89,90,91]
  | .narrow => [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,61,62]
  | .unknown => [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,85,86,88,89,90,91]
  | .fixedMore => [63,64,65,66,67,68,69]
  | .fixedLast => [63,64,65,66,67,68,69,70,81,82,83,84]
  | .integer => [37,38,71,72,73,74,81,82,83,84]
  | .oversize => [37,38,71,72,73,74,75,76,77,85,86,88,89,90,91]
  | .slice => [37,38,71,72,73,74,75,76,77,78,79,80,83,84]

def event (b : Word) (s : State) (q : Request) (n : Nat) (i : Fin 130) : Observation :=
  let data : List Access := match i.val with
    | 23 | 63 => [.read (source q (ptr s)+word n) 1]
    | _ => []
  (b+word (4*i.val),data)

def blockTrace (b : Word) (s : State) (q : Request) (l : Label) :=
  (path l.block).map (event b s q l.pos)

end Libp2p.CtlIdontwant.ARM64
