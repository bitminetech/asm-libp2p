import Requirements.ConnCloseARM64Pairs

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def localSteps (c : Call) :=
  (beginEvents c).length + (restoreEvents c).length +
  if active c.a.q then
    (teardownCallEvents c).length + (markEventsAll c).length + (notifyEvents c).length
  else 0

def Bounded (c : Call) (tr : Report) :=
  localSteps c ≤ 38 ∧ ∀ log, tr = some log →
    ConnTeardown.ARM64.Bounded (c.inner c.a.q.close) log.teardown.2.1 ∧
    (ConnHandle.ARM64.fullTrace c.makeHandle log.handle.1 c.a.q.pick).length ≤ 30 ∧ (ConnSendClose.ARM64.events c.send log.send.1 c.a.q.send).length ≤ 24

def Results (post : Call → State → State → Prop) : Prop :=
  ∀ c s, Entry c s → ∃ tr u, Execution c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal ConnHandle.ARM64.requirements ∧
  Discv5.Baseline.Equal ConnTeardown.ARM64.requirements ∧
  Discv5.Baseline.Equal ConnSendClose.ARM64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  ConnHandle.ARM64.requirements.termination ∧
  ConnTeardown.ARM64.requirements.termination ∧
  ConnSendClose.ARM64.requirements.termination ∧
  ∀ c s, Entry c s → ∃ tr u, Execution c s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution c s other v → v = u
def DisclosureClaim : Prop := Results (fun c s u => Value c s u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .bitfield .W64 .UBFM _ _ _ _
  | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 _ _ _ | .b _
  | .ldr .W32 .B8 false _ _ | .addSubImm .W64 .SUBS _ _ _ false
  | .bCond .EQ _ | .bCond .NE _ | .bCond .CC _ | .bCond .CS _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
  | .addSubImm .W64 .ADDS _ _ _ false | .moveWide .W64 .MOVK _ _ _
  | .logicalImm .W64 .ORR _ _ _
  | .bl _ | .ret .lr => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    ConnHandle.ARM64.requirements.timing ∧
    ConnTeardown.ARM64.requirements.timing ∧
    ConnSendClose.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnClose.ARM64
