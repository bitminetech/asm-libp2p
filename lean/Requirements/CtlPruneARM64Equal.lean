import Requirements.CtlPruneARM64Execution

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def Results (post : Call → State → State → Prop) : Prop :=
  ∀ c s, Boundary c s → ∃ es ys u, Execution c s es ys u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c _ u => Value c u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PbNext.ARM64.requirements ∧
  Discv5.Baseline.Equal MeshRemove.ARM64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  ∀ c s, Boundary c s → ∃ es ys u, Execution c s es ys u ∧ Bounded c es ys ∧
    ∀ fs zs v, Execution c s fs zs v → v = u
def PublicTraceClaim : Prop :=
  ∀ c s t, Boundary c s → Boundary c t →
    ∃ es ys u v, Execution c s es ys u ∧ Execution c t es ys v
def DisclosureClaim : Prop := Results (fun c s u => Value c u ∧ Same c s u.mem) ∧ PublicTraceClaim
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
    PbNext.ARM64.requirements.timing ∧ MeshRemove.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.CtlPrune.ARM64
