import Requirements.CtlPruneX86_64Execution

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Boundary rights c s → ∃ es ys u, Execution rights c s es ys u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c _ u => Value c u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PbNext.X86_64.requirements ∧
  Discv5.Baseline.Equal MeshRemove.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  ∀ rights c s, Boundary rights c s → ∃ es ys u, Execution rights c s es ys u ∧ Bounded c es ys ∧
    ∀ fs zs v, Execution rights c s fs zs v → v = u
def PublicTraceClaim : Prop :=
  ∀ rights c s t, Boundary rights c s → Boundary rights c t →
    ∃ es ys u v, Execution rights c s es ys u ∧ Execution rights c t es ys v
def DisclosureClaim : Prop := Results (fun c s u => Value c u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .lea .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
  | .movx .zero .d .b _ _ | .jcc .b _ | .imulr .q _ _ _ | .jcc .ae _ | .bin .cmp .q _ _
  | .call (.rel _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    PbNext.X86_64.requirements.timing ∧ MeshRemove.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.CtlPrune.X86_64
