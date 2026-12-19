import Requirements.ConnCloseRISCV64Pairs
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def localSteps (c : Call) :=
  (beginEvents c).length + (restoreEvents c).length +
  if active c.a.q then
    (teardownCallEvents c).length + (markEventsAll c).length + (notifyEvents c).length
  else 0

def Bounded (c : Call) (tr : Report) :=
  localSteps c ≤ 39 ∧ ∀ log, tr = some log →
    ConnTeardown.RISCV64.Bounded (c.inner c.a.q.close) log.teardown.2.1 ∧
    (ConnHandle.RISCV64.trace c.lookup).length ≤ 30 ∧ (ConnSendClose.RISCV64.events (c.notify c.a.q.send)).length ≤ 24

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p s u => Value c p s u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal ConnHandle.RISCV64.requirements ∧
  Discv5.Baseline.Equal ConnTeardown.RISCV64.requirements ∧
  Discv5.Baseline.Equal ConnSendClose.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  ConnHandle.RISCV64.requirements.termination ∧
  ConnTeardown.RISCV64.requirements.termination ∧
  ConnSendClose.RISCV64.requirements.termination ∧
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution c p s other v → v = u
def DisclosureClaim : Prop := Results (fun c p s u => Value c p s u ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (i : instruction) : Bool :=
  match i with
  | .UTYPE (_,_,.LUI) | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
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
    ConnHandle.RISCV64.requirements.timing ∧
    ConnTeardown.RISCV64.requirements.timing ∧
    ConnSendClose.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnClose.RISCV64
