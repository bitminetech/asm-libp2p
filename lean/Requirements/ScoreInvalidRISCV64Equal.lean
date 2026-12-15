import Models.ScoreInvalidRISCV64Contract
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.ScoreInvalid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Safe (c : Call) : Prop :=
  ∀ o ∈ visits c, ∀ a n, o.data = some (a,n) → c.readable a n

def timingSafe (instruction : instruction) : Bool :=
  match instruction with
  | .MUL _ | .RTYPE (_,_,_,.OR) | .SHIFTIOP (_,_,_,.SLLI) | .SHIFTIOP (_,_,_,.SRLI)
  | .LOAD (_,_,_,true,4) | .LOAD (_,_,_,true,1) | .STORE (_,_,_,1) | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ORI) | .ITYPE (_,_,_,.ANDI)
  | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) | .RTYPE (_,_,_,.SUB) | .BTYPE (_,_,_,.BNE)
  | .BTYPE (_,_,_,.BLTU) | .BTYPE (_,_,_,.BGEU) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

abbrev Trace := List BehaviourPenalty.RISCV64.TraceEvent

def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ xs u v, Run c p s xs u ∧ Run c q t xs v ∧
    ∀ ys zs a b, Run c p s ys a → Run c q t zs b → ys = zs ∧ a.regs.get? .x10 = b.regs.get? .x10

def Results (post : Call → Mapping → Machine → Trace → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ xs t, Run c p s xs t ∧ post c p s xs t

def ABI (c : Call) (s t : Machine) :=
  BehaviourPenalty.RISCV64.Kept s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller

def Value (c : Call) (p : Mapping) (s t : Machine) :=
  t.mem = (result c p s).mem ∧ t.regs.get? .x10 = some 0 ∧
  if active c.q then
    BehaviourPenalty.RISCV64.TailResult c.add p s t (increment .riscv64 c.q).1
      (BehaviourPenalty.RISCV64.raisedFlags (increment .riscv64 c.q).2) ∧
    BehaviourPenalty.RISCV64.counterBytes c.add p t (increment .riscv64 c.q).1
  else BehaviourPenalty.RISCV64.KeepsControl s t

def ReferenceClaim : Prop := Results (fun c p s _ t => Value c p s t ∧ Outcome c.q)
def ABIClaim : Prop := Results (fun c _ s _ t => ABI c s t)
def MemoryClaim : Prop := Results (fun c p s xs t => Footprint c p s t ∧ Safe c ∧
  BehaviourPenalty.RISCV64.byteTraffic xs =
    if active c.q then BehaviourPenalty.RISCV64.bufferTraffic c.add else [])
def TerminationClaim : Prop :=
  Results (fun c p s xs t => (visits c).length + xs.length ≤ 641 ∧
    t.regs.get? .PC = some c.caller ∧ ∀ ys u, Run c p s ys u → ys = xs ∧ u = t)
def DisclosureClaim : Prop := Results (fun c p s _ t => Value c p s t ∧ Footprint c p s t)
def EffectsClaim : Prop := Results (fun c p s _ t => ABI c s t ∧ Value c p s t)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec ++ BehaviourPenalty.RISCV64.requirements.image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    BehaviourPenalty.RISCV64.TimingClaim ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreInvalid.RISCV64
