import Models.SortScoreRISCV64Trace

noncomputable section
namespace Libp2p.SortScore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.readable a n
def timingSafe (i : instruction) : Bool :=
  match i with
  | .BTYPE (_,_,_,.BGEU) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.SUB)
  | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BLTU) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) | .RTYPE (_,_,_,.SLL)
  | .LOAD (_,_,_,false,8) | .LOAD (_,_,_,true,1) | .STORE (_,_,_,8) | .STORE (_,_,_,1)
  | .JAL (_, .Regidx 0) | .JALR (0,.Regidx 1,.Regidx 0) => true
  | .SHIFTIOP (_,_,_,.SLLI) | .LOAD (_,_,_,true,4) | .STORE (_,_,_,4) => true
  | .MUL (_,_,_,⟨.Low,.Signed,.Signed⟩) => true
  | _ => false

def Run (c : Call) (_p : Mapping) (s t : Machine) :=
  ∃ xs, Schedule c.q xs ∧ Segment c.base c.caller s (events c c.q xs) t ∧ t.regs.get? .PC = some c.caller

def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ a b xs, Run c p s a ∧ Run c q t b ∧ Schedule c.q xs ∧
    Segment c.base c.caller s (events c c.q xs) a ∧ Segment c.base c.caller t (events c c.q xs) b

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def Output (c : Call) (p : Mapping) (s t : Machine) :=
  Spec c.q (sort c.q.score c.q.input) ∧
  Contents (loadPeer p t) c.list (sort c.q.score c.q.input) ∧ Footprint c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Output c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧
    ∃ xs, Schedule c.q xs ∧ Segment c.base c.caller s (events c c.q xs) t ∧ Permitted c (events c c.q xs))
def TerminationClaim : Prop :=
  Results (fun c p s t => (∀ u, Run c p s u → u = t) ∧
    ∃ xs, Schedule c.q xs ∧ Segment c.base c.caller s (events c c.q xs) t ∧
      (events c c.q xs).length ≤ 8 + 32 * (c.q.input.length * (c.q.input.length+3)))
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Output c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ Output c p s t)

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
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.SortScore.RISCV64
