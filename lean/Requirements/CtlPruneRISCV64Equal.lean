import Requirements.CtlPruneRISCV64Execution
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ es ys u, Execution c p s es ys u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p _ u => Value c p u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PbNext.RISCV64.requirements ∧
  Discv5.Baseline.Equal MeshRemove.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  ∀ c p s, Boundary c p s → ∃ es ys u, Execution c p s es ys u ∧ Bounded c es ys ∧
    ∀ fs zs v, Execution c p s fs zs v → v = u
def PublicTraceClaim : Prop :=
  ∀ c p q s t, Boundary c p s → Boundary c q t →
    ∃ es ys u v, Execution c p s es ys u ∧ Execution c q t es ys v
def DisclosureClaim : Prop := Results (fun c p s u => Value c p u ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
  | .MUL (_,_,_,⟨.Low,.Signed,.Signed⟩) | .LOAD (_,_,_,true,1)
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    PbNext.RISCV64.requirements.timing ∧ MeshRemove.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.CtlPrune.RISCV64
