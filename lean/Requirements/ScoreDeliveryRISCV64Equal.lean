import Models.ScoreDeliveryRISCV64Path
import Requirements.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?


def Safe (c : Call) : Prop :=
  ∀ o ∈ events c, ∀ a n, o.data = some (a,n) → c.readable a n

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL (_, .Regidx 1) | .UTYPE (_,_,.LUI) | .RTYPE (_,_,_,.XOR) | .SHIFTIOP (_,_,_,.SRAI)
  | .BTYPE (_,_,_,.BLT) | .BTYPE (_,_,_,.BGE) | .CSRReg (1,.Regidx 12,.Regidx 0,.CSRRS) => true
  | _ => ScoreInvalid.RISCV64.timingSafe i

def finalFlags (c : Call) (s : Machine) :=
  if active c.q then
    let initial := if c.q.first = 0 then controls s else stepFlags (controls s) c.q.firstCount c.q.firstCap
    if inMesh c.q then stepFlags initial c.q.meshCount c.q.meshCap else initial
  else controls s

def PublicTraceClaim : Prop := ∀ c p q s t, Boundary c p s → Boundary c q t →
  ∃ xs ys u v, Run c p s xs ys u ∧ Run c q t xs ys v ∧
    ∀ l r k j a b, Run c p s l r a → Run c q t k j b →
      l = k ∧ r = j ∧ a.regs.get? .x10 = b.regs.get? .x10

def Results (post : Call → Mapping → Machine → Trace → Trace → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s → ∃ xs ys t, Run c p s xs ys t ∧ post c p s xs ys t

def ABI (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller

def Value (c : Call) (p : Mapping) (s t : Machine) :=
  (∀ a : Address, (∀ x, c.localMem.Contains x → a ≠ p.physical x) →
    t.mem[a.toNat]? = (result c p s).mem[a.toNat]?) ∧
  t.regs.get? .x10 = some 0 ∧ controls t = finalFlags c s

def Traffic (c : Call) (xs ys : Trace) :=
  (BehaviourPenalty.RISCV64.byteTraffic xs =
    if active c.q ∧ c.q.first ≠ 0 then BehaviourPenalty.RISCV64.bufferTraffic (c.child c.firstPtr) else []) ∧
  (BehaviourPenalty.RISCV64.byteTraffic ys =
    if active c.q ∧ inMesh c.q then BehaviourPenalty.RISCV64.bufferTraffic (c.child c.meshPtr) else [])

def ReferenceClaim : Prop := Results (fun c p s _ _ t => Value c p s t ∧ Outcome c.q)
def ABIClaim : Prop := Results (fun c p s _ _ t => ABI c p s t)
def MemoryClaim : Prop := Results (fun c p s xs ys t => Footprint c p s t ∧ Safe c ∧ Traffic c xs ys)
def TerminationClaim : Prop :=
  Results (fun c p s xs ys t => (events c).length + xs.length + ys.length ≤ 1328 ∧
    t.regs.get? .PC = some c.caller ∧ ∀ l r u, Run c p s l r u → l = xs ∧ r = ys ∧ u = t)
def DisclosureClaim : Prop := Results (fun c p s _ _ t => Value c p s t ∧ Footprint c p s t)
def EffectsClaim : Prop := Results (fun c p s _ _ t => ABI c p s t ∧ Value c p s t)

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
    BehaviourPenalty.RISCV64.TimingClaim ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreDelivery.RISCV64
