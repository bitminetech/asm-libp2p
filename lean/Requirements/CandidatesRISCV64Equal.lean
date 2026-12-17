import Models.CandidatesRISCV64Route

noncomputable section
namespace Libp2p.Candidates.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.readable a n ∨ (n = 4 ∧ c.writable a)
def timingSafe (i : instruction) : Bool :=
  match i with
  | .BTYPE (_,_,_,.BGEU) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.SUB)
  | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BLTU) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) | .RTYPE (_,_,_,.AND) | .ITYPE (_,_,_,.ORI)
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8)
  | .JAL (_, .Regidx 0) | .JALR (0,.Regidx 1,.Regidx 0) => true
  | .SHIFTIOP (_,_,_,.SLLI) | .LOAD (_,_,_,true,4) | .STORE (_,_,_,4) => true
  | _ => false

def Run (c : Call) (_p : Mapping) (s t : Machine) :=
  ∃ trace, Segment c.base c.caller s trace t ∧ t.regs.get? .PC = some c.caller

def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ a b, Run c p s a ∧ Run c q t b ∧
    Segment c.base c.caller s (events c) a ∧ Segment c.base c.caller t (events c) b

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def Output (c : Call) (p : Mapping) (s t : Machine) :=
  loadWord p t c.count = word (reference c.q).length ∧
  Contents (loadPeer p t) c.list (reference c.q) ∧ Footprint c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Output c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧
    Segment c.base c.caller s (events c) t ∧ Permitted c (events c))
def TerminationClaim : Prop :=
  Results (fun c p s t => (∀ u, Run c p s u → u = t) ∧
    Segment c.base c.caller s (events c) t ∧
      (events c).length ≤ 10 + 96 * c.q.count)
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

end Libp2p.Candidates.RISCV64
