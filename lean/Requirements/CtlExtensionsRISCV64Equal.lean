import Models.CtlExtensionsRISCV64Contract

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def timingSafe (i : instruction) : Bool :=
  match i with
  | .BTYPE (_,_,_,.BGEU) | .BTYPE (_,_,_,.BEQ) | .RTYPE (_,_,_,.SUB)
  | .BTYPE (_,_,_,.BNE) | .BTYPE (_,_,_,.BLTU) | .RTYPE (_,_,_,.ADD)
  | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) | .RTYPE (_,_,_,.SLL)
  | .LOAD (_,_,_,false,8) | .LOAD (_,_,_,true,1) | .STORE (_,_,_,8) | .STORE (_,_,_,1)
  | .JAL (_, .Regidx 0) | .JALR (0,.Regidx 1,.Regidx 0) => true
  | .ITYPE (_,_,_,.ORI) | .SHIFTIOP (3,_,_,.SRLI) => true
  | _ => false

abbrev Trace := List BehaviourPenalty.RISCV64.TraceEvent

def visits (c : Call) (rs : List Round) :=
  if repeated c.q then penaltyPath c else events c rs

def Run (c : Call) (p : Mapping) (s : Machine) (rs : List Round) (xs : Trace) (t : Machine) :=
  Schedule c.q rs ∧ ∃ v, Segment c.base c.caller s (visits c rs) v ∧
    if repeated c.q then BehaviourPenalty.RISCV64.Run c.add p v xs t
    else t = v ∧ xs = [] ∧ v.regs.get? .PC = some c.caller

def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ rs xs u v, Run c p s rs xs u ∧ Run c q t rs xs v ∧
    u.regs.get? .x10 = v.regs.get? .x10

def Results (post : Call → Mapping → Machine → List Round → Trace → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ rs xs t, Run c p s rs xs t ∧ post c p s rs xs t

def ABI (c : Call) (s t : Machine) :=
  BehaviourPenalty.RISCV64.Kept s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller

def Value (c : Call) (p : Mapping) (s t : Machine) :=
  t.mem = (result c p s).mem ∧ t.regs.get? .x10 = some 0 ∧
  if repeated c.q then
    BehaviourPenalty.RISCV64.TailResult c.add p s t (increment .riscv64 c.q).1
      (BehaviourPenalty.RISCV64.raisedFlags (increment .riscv64 c.q).2) ∧
    BehaviourPenalty.RISCV64.counterBytes c.add p t (increment .riscv64 c.q).1
  else BehaviourPenalty.RISCV64.KeepsControl s t

def ReferenceClaim : Prop := Results (fun c p s _ _ t => Value c p s t)
def ABIClaim : Prop := Results (fun c _ s _ _ t => ABI c s t)
def MemoryClaim : Prop := Results (fun c p s rs xs t => Footprint c p s t ∧ Permitted c (visits c rs) ∧
  BehaviourPenalty.RISCV64.byteTraffic xs =
    if repeated c.q then BehaviourPenalty.RISCV64.bufferTraffic c.add else [])
def TerminationClaim : Prop :=
  Results (fun c p s rs xs t => (visits c rs).length + xs.length ≤ 641 + 580 * (c.q.input.length+1) ∧
    t.regs.get? .PC = some c.caller ∧ ∀ ss ys u, Run c p s ss ys u → ys = xs ∧ u = t)
def DisclosureClaim : Prop := Results (fun c p s _ _ t => Value c p s t ∧ Footprint c p s t)
def EffectsClaim : Prop := Results (fun c p s _ _ t => ABI c s t ∧ Value c p s t)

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

end Libp2p.CtlExtensions.RISCV64
