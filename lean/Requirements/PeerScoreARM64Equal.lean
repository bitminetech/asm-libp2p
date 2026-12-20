import Requirements.PeerScoreARM64Access

namespace Libp2p.PeerScore.ARM64
open Arm64

structure Entry (c : Call) (s : State) : Prop where
  env : Boundary c s
  linked : Linked c s

def Execution (c : Call) (s : State) (es : List Event) (t : State) :=
  Path c s es t ∧ t.pc = c.caller

def Results (post : Call → State → List Event → State → Prop) :=
  ∀ c s, Entry c s → ∀ es t, Execution c s es t → post c s es t

def Value (c : Call) (t : State) :=
  t.readReg64 .x0 = (reference .arm64 c.a.q).1 ∧
  t.mem.read64 c.a.output = (reference .arm64 c.a.q).2

def ReferenceClaim := Results (fun c _ _ u => Value c u)
def ABIClaim := Results (fun c s _ u => Restored c s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PeerIdx.ARM64.requirements ∧
  Discv5.Baseline.Equal Params.ARM64.requirements ∧
  Discv5.Baseline.Equal PeerTopicAt.ARM64.requirements ∧
  Discv5.Baseline.Equal IpCount.ARM64.requirements ∧
  Results (fun c s es u => Safe c es ∧ Same c s u.mem)

def TerminationClaim : Prop :=
  PeerIdx.ARM64.requirements.termination ∧
  Params.ARM64.requirements.termination ∧
  PeerTopicAt.ARM64.requirements.termination ∧
  IpCount.ARM64.requirements.termination ∧
  ∀ c s, Entry c s → ∃ es u, Execution c s es u ∧
    es.length ≤ instructionBound c.a.q ∧
    ∀ xs v, Execution c s xs v → v = u ∧ xs = es

def ConcurrencyClaim := Results (fun c s es t =>
  Safe c es ∧ ∀ other : Word → Prop, (∀ p, other p → ¬c.owned p) →
    ∀ p, other p → t.mem.cells p = s.mem.cells p)

def PublicTraceClaim : Prop :=
  ∀ c, ∃ es, ∀ s, Entry c s → ∀ xs u, Execution c s xs u → xs = es

def DisclosureClaim := PublicTraceClaim ∧ Results (fun c s _ u => Value c u ∧ Same c s u.mem)
def EffectsClaim := Results (fun c s _ u =>
  Value c u ∧ Restored c s u ∧ Same c s u.mem ∧ u.trace = s.trace)

/-- Architectural timing counts retired instructions with public operands.
    Physical latency of the floating-point and division units is out of scope. -/
def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .W64 _ (.Offset _ _)
  | .ldrSimd .D64 _ (.Offset _ _) | .strSimd .D64 _ (.Offset _ _)
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _
  | .b _ | .bl _ | .cbz .W64 false _ _ | .bCond _ _ | .ret .lr
  | .addSubImm .W64 _ _ _ _ _ | .addSubShift .W64 _ _ _ _ .LSL 0
  | .logicalImm .W64 .ANDS _ _ _ | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .moveWide .W64 .MOVZ _ _ _ | .condSelect .W64 .CSINC _ _ _ _
  | .dataProc2 .W64 .UDIV _ _ _ | .fmovGprVec true 1 0 3 _ _ | .fmovGprVec true 1 0 7 _ _
  | .fpCompare 1 _ 0 _ _ | .fpDataProc2 1 _ 0 _ _ | .fpDataProc2 1 _ 2 _ _
  | .fpDataProc2 1 _ 3 _ _ | .fpDataProc2 1 _ 5 _ _ => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    PeerIdx.ARM64.requirements.timing ∧
    Params.ARM64.requirements.timing ∧
    PeerTopicAt.ARM64.requirements.timing ∧
    IpCount.ARM64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.PeerScore.ARM64
