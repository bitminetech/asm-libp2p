import Models.ScoreDecayRISCV64Contract

noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD)
  | .JALR _ | .ITYPE (_,_,_,.ANDI) | .JAL (_, .Regidx 0) | .JAL (_, .Regidx 1) | .BTYPE (_,_,_,.BEQ)
  | .SHIFTIOP (_,_,_,.SRLI) | .SHIFTIOP (_,_,_,.SLLI) => true
  | _ => false


def Safe (c : Call) (e : Edge) :=
  ∀ o ∈ traceAt c.base c.state c.frame c.q e, ∀ a n, o.data = some (a,n) →
    n = 8 ∧ (c.localWord a ∨ ∃ k x, Meta c.q k x ∧ a = c.state+word k)

def Bounded (c : Call) (p : Mapping) (e : Edge) :=
  (traceAt c.base c.state c.frame c.q e).length ≤ 16 ∧ (e.work c.q).length ≤ 1 ∧
  ∀ j ∈ e.work c.q, Slot c.q j ∧ ∀ w t u, Child c p e j w t u →
    (Decay.RISCV64.callTrace (c.invoke e j) p t).length ≤ 130

def PublicTraceClaim : Prop := ∀ c p p' s t,
  Boundary c p s → Boundary c p' t →
  ∃ x y, Run c p s x ∧ Run c p' t y ∧
    ∀ e ∈ route c.q, ∀ j ∈ e.work c.q, ∀ w u m f g,
      Child c p e j w u m → Child c p' e j w f g →
        Decay.RISCV64.callTrace (c.invoke e j) p u = Decay.RISCV64.callTrace (c.invoke e j) p' f

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim := Results (fun c p s t =>
  t.regs.get? .x10 = some 0 ∧ Snapshot c.q
    (reference (fun (w : Store) n => w n) ScoreDecay.write decay c.q c.v)
    (view c p t) ∧ Delta p c.edits s t)
def ABIClaim := Results Preserved
def MemoryClaim := Results (fun c p s t => Delta p c.edits s t ∧
  (∀ e ∈ route c.q, Safe c e) ∧ Discv5.Baseline.Equal Decay.RISCV64.requirements)
def TerminationClaim := Results (fun c p s t =>
  (route c.q).length ≤ budget c.q ∧ (∀ e ∈ route c.q, Bounded c p e) ∧
  ∀ u, Run c p s u → u = t)
def EffectsClaim := Results (fun c p s t => Preserved c p s t ∧ Delta p c.edits s t)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  disclosure := ReferenceClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧ Decay.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreDecay.RISCV64
