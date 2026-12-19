import Requirements.CheckEventRISCV64Execution

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


def Results (post : Call → Mapping → Machine → Machine → Prop) :=
  ∀ c p s, Entry c p s → ∃ xs u, Execution c p s xs u ∧ post c p s u

def ReferenceClaim := Results (fun c _ _ u => u.regs.get? .x10 = some ((status c.a.q)))
def ABIClaim := Results ABI
def MemoryClaim := Discv5.Baseline.Equal CheckAddr.RISCV64.requirements ∧
  Results (fun c p s u => Same c p s u)
def TerminationClaim :=
  ∀ c p s, Entry c p s → ∃ xs u, Execution c p s xs u ∧ Bounded c xs ∧
    ∀ ys v, Execution c p s ys v → v = u

/-- The same public control fields and pointers determine all observations.
    Unread event bytes, private node fields, and the old stack contents may vary. -/
def PublicTraceClaim :=
  ∀ c p p' s t, Entry c p s → Entry c p' t →
    ∃ xs u v, Execution c p s xs u ∧ Execution c p' t xs v
def DisclosureClaim := Results (fun c p s u => u.regs.get? .x10 = some ((status c.a.q)) ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim := Results Good

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
  | .LOAD (_,_,_,true,1)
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
    CheckAddr.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.CheckEvent.RISCV64
