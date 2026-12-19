import Requirements.QDialFailedRISCV64Pairs
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def localSteps (c : Call) :=
  (beginEvents c).length + (testEvents c).length + (restoreEvents c).length +
  if offset c.a.q = 0 ∨ masked c.a.q = 0 then 0 else
    (phaseEvents c).length + if phase c.a.q ≠ 1 then 0 else
      (translateEvents c).length + (prepareEvents c).length + (freeEvents c).length

def Bounded (c : Call) (p : Mapping) (tr : Report) :=
  localSteps c ≤ 35 ∧ (Conn.RISCV64.trace c.lookup p tr.search.1).length ≤ 37 ∧
  (∀ d t log u, tr.teardown = some (d,t,log,u) →
    ConnTeardown.RISCV64.Bounded (c.inner c.a.q.close) log)

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p s u => Value c p s u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal Conn.RISCV64.requirements ∧
  Discv5.Baseline.Equal QReason.RISCV64.requirements ∧
  Discv5.Baseline.Equal ConnTeardown.RISCV64.requirements ∧
  Discv5.Baseline.Equal ConnFree.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  Conn.RISCV64.requirements.termination ∧
  QReason.RISCV64.requirements.termination ∧
  ConnTeardown.RISCV64.requirements.termination ∧
  ConnFree.RISCV64.requirements.termination ∧
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ Bounded c p tr ∧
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
    Conn.RISCV64.requirements.timing ∧
    QReason.RISCV64.requirements.timing ∧
    ConnTeardown.RISCV64.requirements.timing ∧
    ConnFree.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QDialFailed.RISCV64
